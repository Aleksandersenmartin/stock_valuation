# stock_valuation

```r
# =========================
# Libraries
# =========================
library(tidyverse)
library(quantmod)
library(lubridate)
library(scales)
library(TTR)
library(stringr)
library(janitor)
library(eurostat)
library(ecb)
library(patchwork)

# =========================
# Load Financial Data
# =========================
load_financial_data <- function(file) {
  read_csv2(file) %>%
    rename(category = 1) %>%
    mutate(across(-category, as.character)) %>%
    set_names(~ str_replace_all(.x, "-01-01", "") %>% str_trim()) %>%
    pivot_longer(-category, names_to = "Year", values_to = "Value") %>%
    mutate(
      Year = as.integer(Year),
      Value = as.numeric(gsub(" ", "", Value)) * 1e6  # convert MM → EUR
    )
}

# =========================
# Helper Functions
# =========================
fetch_stock_data <- function(symbol, start_date, end_date) {
  tryCatch({
    getSymbols(symbol, src = "yahoo", from = start_date, to = end_date, auto.assign = TRUE)
    prices_xts <- Cl(get(symbol))
    data.frame(
      date = index(prices_xts),
      price = as.numeric(prices_xts)
    )
  }, error = function(e) {
    warning("Error fetching stock data: ", e$message)
    return(data.frame(date = as.Date(character()), price = numeric()))
  })
}

build_fcf_projection <- function(fcf_base, growth, years = 0:5) {
  fcf_forecast <- fcf_base * (1 + growth)^(1:5)
  data.frame(
    Year = years,
    FCF = c(fcf_base, fcf_forecast)
  )
}

calc_dcf <- function(fcf, wacc, g, ebitda, mult, excess_cap, debt, shares) {
  years <- fcf$Year
  df <- 1 / ((1 + wacc)^years)
  pv_fcf <- fcf$FCF * df
  tv_gordon <- fcf$FCF[nrow(fcf)] * (1 + g) / (wacc - g)
  tv_mult <- ebitda * mult
  tv <- mean(c(tv_gordon, tv_mult))
  pv_tv <- tv / ((1 + wacc)^max(years))
  EV <- sum(pv_fcf[-1]) + pv_tv
  Eq <- EV + excess_cap - debt
  price <- Eq / shares
  list(EV = EV, Equity = Eq, Price = price)
}

calc_rim <- function(book_value_0, net_income_0, growth, payout, ke, g_long, horizon, shares) {
  net_income <- dividends <- res_income <- numeric(horizon)
  book_value <- numeric(horizon + 1)
  book_value[1] <- book_value_0
  
  for (t in 1:horizon) {
    net_income[t] <- net_income_0 * (1 + growth)^t
    dividends[t] <- payout * net_income[t]
    res_income[t] <- net_income[t] - ke * book_value[t]
    book_value[t + 1] <- book_value[t] + net_income[t] - dividends[t]
  }
  
  years <- 1:horizon
  pv_res_income <- sum(res_income / (1 + ke)^years)
  terminal_value <- (res_income[horizon] * (1 + g_long)) / (ke - g_long) / (1 + ke)^horizon
  equity_value <- book_value_0 + pv_res_income + terminal_value
  stock_price <- equity_value / shares
  list(Price = stock_price, Equity = equity_value)
}

monte_carlo_dcf <- function(n_sim = 10000, fcf_base, wacc_mean, wacc_sd, g_mean, g_sd, mult_mean, mult_sd, fcf_growth_mean, fcf_growth_sd,
                            terminal_ebitda, solvency_excess, net_debt, shares) {
  set.seed(123)
  prices <- replicate(n_sim, {
    sim_wacc <- rnorm(1, wacc_mean, wacc_sd)
    sim_g <- max(rnorm(1, g_mean, g_sd), 0)
    sim_mult <- max(rnorm(1, mult_mean, mult_sd), 1)
    sim_growth <- rnorm(1, fcf_growth_mean, fcf_growth_sd)
    sim_fcf_proj <- build_fcf_projection(fcf_base, sim_growth)
    calc_dcf(sim_fcf_proj, sim_wacc, sim_g, terminal_ebitda, sim_mult, solvency_excess, net_debt, shares)$Price
  })
  
  list(
    raw = prices,
    summary = data.frame(
      Mean = mean(prices), Median = median(prices),
      P5 = quantile(prices, 0.05), P95 = quantile(prices, 0.95)
    )
  )
}

# =========================
# Master Valuation Function
# =========================
run_full_valuation <- function(params, income_file, balance_file, cashflow_file) {
  
  # Load data
  income   <- load_financial_data(income_file)
  balance  <- load_financial_data(balance_file)
  cashflow <- load_financial_data(cashflow_file)
  stock_prices <- fetch_stock_data(params$symbol, params$start_date, Sys.Date())
  
  # WACC
  cost_of_equity <- params$rf_rate + params$beta * params$mkt_risk_premium
  wacc <- cost_of_equity * (1 - params$debt_ratio) + params$cost_of_debt * (1 - 0.25) * params$debt_ratio
  
  # Scenario DCF
  scenarios_dcf <- data.frame(
    Scenario = c("Bear", "Base", "Bull"),
    wacc = c(wacc + 0.005, wacc, wacc - 0.005),
    growth = c(params$terminal_growth - 0.005, params$terminal_growth, params$terminal_growth + 0.005),
    mult = c(params$ev_ebitda - 1, params$ev_ebitda, params$ev_ebitda + 1),
    fcf_growth = c(params$premium_growth - 0.01, params$premium_growth, params$premium_growth + 0.01)
  )
  
  dcf_results <- scenarios_dcf %>%
    rowwise() %>%
    mutate(
      fcf_proj = list(build_fcf_projection(params$fcf_2024, fcf_growth)),
      dcf = list(calc_dcf(fcf_proj, wacc, growth, params$terminal_ebitda, mult, params$solvency_excess, params$net_debt, params$shares))
    ) %>%
    unnest_wider(dcf, names_sep = "_") %>%
    select(Scenario, Price = dcf_Price)
  
  # Scenario RIM
  scenarios_rim <- data.frame(
    Scenario = c("Bear", "Base", "Bull"),
    ni_growth = c(0.01, params$ni_growth, 0.06),
    payout_ratio = c(0.7, params$payout_ratio, 0.4),
    cost_of_equity = c(cost_of_equity + 0.02, cost_of_equity, cost_of_equity - 0.015)
  )
  
  rim_results <- scenarios_rim %>%
    rowwise() %>%
    mutate(
      rim = list(calc_rim(params$book_value_0, params$net_income_0, ni_growth, payout_ratio, cost_of_equity, params$terminal_growth, params$horizon, params$shares))
    ) %>%
    unnest_wider(rim, names_sep = "_") %>%
    select(Scenario, Price = rim_Price)
  
  # Monte Carlo
  mc_results <- monte_carlo_dcf(
    n_sim = 10000,
    fcf_base = params$fcf_2024,
    wacc_mean = wacc, wacc_sd = 0.01,
    g_mean = params$terminal_growth, g_sd = 0.005,
    mult_mean = params$ev_ebitda, mult_sd = 0.5,
    fcf_growth_mean = params$premium_growth, fcf_growth_sd = 0.01,
    terminal_ebitda = params$terminal_ebitda,
    solvency_excess = params$solvency_excess,
    net_debt = params$net_debt,
    shares = params$shares
  )
  
  list(
    dcf = dcf_results,
    rim = rim_results,
    mc = mc_results,
    stock_prices = stock_prices
  )
}

# =========================
# Example Run for ASR Nederland
# =========================
params <- list(
  symbol = "ASRNL.AS",
  start_date = as.Date("2019-01-01"),
  shares = 208e6,
  net_debt = 12469e6,
  solvency_excess = 4500e6,
  fcf_2024 = 724e6,
  terminal_growth = 0.02,
  premium_growth = 0.04,
  ev_ebitda = 8,
  terminal_ebitda = 5081e6,
  payout_ratio = 0.6,
  cost_of_debt = 0.03,
  beta = 1.2,
  rf_rate = 0.0284,
  mkt_risk_premium = 0.055,
  debt_ratio = 0.35,
  book_value_0 = 9833e6,
  net_income_0 = 6510e6,
  ni_growth = 0.03,
  horizon = 5
)

results <- run_full_valuation(params, "income_asr_nederland.csv", "Balance_asr_nederland.csv", "cashflow_asr_nederland.csv")
print(results$dcf)
print(results$rim)
print(results$mc$summary)
```
