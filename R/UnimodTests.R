#' Mean-Based Trend (MBT) Test for Unimodal (Umbrella) Alternatives
#'
#' Implements the Mean-Based Trend (MBT) test for detecting unimodal
#' (umbrella-shaped) patterns in group means under a heteroscedastic
#' one-way ANOVA model. The MBT test aggregates all order-consistent
#' standardized mean differences from the increasing and decreasing
#' segments around a prespecified or data-estimated peak.
#'
#' @export
#'
#' @param sample_data A list of numeric vectors, where each vector contains
#'   observations from one group.
#' @param significance_level A numeric value in \eqn{(0,1)} specifying the
#'   significance level of the test (e.g., \code{0.05}).
#' @param h Integer specifying the known peak location. If \code{NULL},
#'   the peak is estimated from the data using likelihood maximization under
#'   unimodal constraints.
#' @param seed Optional integer seed for reproducibility.
#'
#' @return A list with:
#' \itemize{
#'   \item \code{peak_type}: Whether the peak is \code{"Known"} or \code{"Estimated"}.
#'   \item \code{peak_location}: The supplied or estimated peak.
#'   \item \code{MBT_test_statistic}: Observed MBT test statistic.
#'   \item \code{critical_value}: Bootstrap critical value.
#'   \item \code{decision}: Test decision at the chosen alfa level.
#' }
#'
#' @details
#' Let \eqn{\bar{X}_i}, \eqn{S_i^2}, and \eqn{n_i} denote the sample mean,
#' sample variance, and sample size of group \eqn{i}, respectively.
#'
#' For any pair of groups \eqn{(i_1,i_2)}, define the standardized mean difference
#' \deqn{
#' T_{i_1 i_2}
#' =
#' \frac{\bar{X}_{i_1}-\bar{X}_{i_2}}
#' {\sqrt{S_{i_1}^2/n_{i_1} + S_{i_2}^2/n_{i_2}}}.
#' }
#'
#' Under an umbrella alternative with peak at \eqn{h}, the increasing segment
#' is \eqn{(1,\ldots,h)} and the decreasing segment is \eqn{(h,\ldots,k)}.
#'
#' The set of all pairwise standardized mean differences from the increasing
#' segment is
#' \deqn{
#' \mathbf{T}_1 = \{T_{i_1 i_2}: 1 \le i_2 < i_1 \le h\},
#' }
#' with
#' \deqn{
#' |\mathbf{T}_1| = \binom{h}{2}.
#' }
#'
#' For the decreasing segment define
#' \deqn{
#' \mathbf{T}_2 = \{T_{i_1 i_2}: h \le i_1 < i_2 \le k\},
#' }
#' with
#' \deqn{
#' |\mathbf{T}_2| = \binom{k-h+1}{2}.
#' }
#'
#' The MBT (umbrella trend) test statistic is then the average of all
#' order-consistent pairwise standardized contrasts:
#' \deqn{
#' T_{\mathrm{Umb}}
#' =
#' \frac{2}{h(h-1) + (k-h+1)(k-h)}
#' \left(
#' \sum_{1 \le i_2 < i_1 \le h} T_{i_1 i_2}
#' +
#' \sum_{h \le i_1 < i_2 \le k} T_{i_1 i_2}
#' \right).
#' }
#'
#'
#' When \code{h} is unknown, it is estimated as the peak that maximizes the
#' umbrella log-likelihood. Critical values are obtained via a parametric
#' bootstrap under the null hypothesis (mean zero, observed variances).
#'
#' @importFrom stats rnorm var quantile
#' @importFrom Iso pava
#' @author Subha Halder
#'
#' @examples
#' set.seed(123)
#' x1 <- rnorm(15, 0,   1)
#' x2 <- rnorm(18, 1.0, 1.3)
#' x3 <- rnorm(20, 2.2, 1.4)
#' x4 <- rnorm(17, 1.1, 1.6)
#'
#' MBT(
#'   sample_data = list(x1, x2, x3, x4),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#' MBT(
#'   sample_data = list(x1, x2, x3, x4),
#'   significance_level = 0.05,
#'   h = NULL,
#'   seed = 123
#' )
#'
#' \donttest{
#' MBT(
#'   sample_data = list(x1, x2, x3, x4),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#' MBT(
#'   sample_data = list(x1, x2, x3, x4),
#'   significance_level = 0.05,
#'   h = NULL,
#'   seed = 123
#' )
#' }

MBT <- function(sample_data, significance_level, h = NULL, seed = NULL) {
  R_MLE <- function(X, n) {
    X1 <- X[-1]
    n1 <- n[-1]
    sorted_indices <- order(X1)
    X1_sorted <- X1[sorted_indices]
    n1_sorted <- n1[sorted_indices]
    A <- numeric(length(X1_sorted))
    for (j in 2:length(X)) {
      A[j-1] <- (n[1] * X[1] + sum(n1_sorted[1:(j - 1)] * X1_sorted[1:(j - 1)])) /
        (n[1] + sum(n1_sorted[1:(j - 1)]))
    }
    if (all(X1 >= X[1])) {
      new_X <- X
    } else if (A[length(X)-2] >= X1_sorted[length(X)-1]) {
      X <- rep(A[length(X)-1], length(X))
      new_X <- X
    } else {
      comparisons <- logical(length(X1_sorted) - 1)
      comparisons1 <- logical(length(X1_sorted) - 1)
      stored_values <- numeric(0)
      for (k in 1:(length(X1_sorted) - 1)) {
        comparisons[k] <- A[k] < X1_sorted[k + 1]
        if(comparisons1[k] <- A[k] < X1_sorted[k + 1]) {
          for (s in 1:k) {
            stored_values[s] <- X1_sorted[s]
          }
          break
        }
      }
      selected_A_values <- A[comparisons]
      X[1] <- selected_A_values[1]
      for (l in 2:length(X)) {
        if (X[l] %in% stored_values) {
          X[l] <- selected_A_values[1]
        }
      }
      new_X <- X
    }
    return(new_X)
  }
  unimodal <- function(X, w, lmode) {
    if(lmode==length(X)){
      new_X <- Iso::pava(X,w)
    } else if (lmode==1){
      new_X <- -(Iso::pava(-X,w))
    } else{
      X1 <- X[1:(lmode-1)]
      X2 <- X[(lmode+1):length(X)]
      w1 <- w[1:(lmode-1)]
      w2 <- w[(lmode+1):length(X)]
      newX1 <- Iso::pava(X1,w1)
      newX2 <- -(Iso::pava(-X2,w2))
      Y <- c(X[lmode],newX1,newX2)
      w_new<- c(w[lmode],w1,w2)
      v <- -(R_MLE(-Y,w_new))
      max_v <- v[-1]
      new_X1 <- max_v[1:length(X1)]
      new_X2 <- max_v[(length(X1)+1):length(max_v)]
      new_X <- c(new_X1,v[1],new_X2)
    }
    return(new_X)
  }
  loglik_umbrella_vec <- function(sample_data_list, mu, sigma2) {

    n <- sapply(sample_data_list, length)

    rss <- sapply(seq_along(sample_data_list), function(i)
      sum((sample_data_list[[i]] - mu[i])^2)
    )

    sum(-0.5 * n * log(sigma2) - 0.5 * rss / sigma2)
  }
  LRT_H1_new <- function(sample_data_list, h) {
    n <- sapply(sample_data_list, length)
    mu0 <- sapply(sample_data_list, mean)
    var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - mu0[i])^2) / n[i])
    w0 <- n / var0

    repeat {
      new_mu0 <- unimodal(X = sapply(sample_data_list, mean), w = w0, lmode = h)
      new_var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - new_mu0[i])^2) / n[i])
      new_w0 <- n / new_var0

      if (max(abs(new_mu0 - mu0)) <= 0.00001) {
        break  # Exit the loop if the difference is less than epsilon
      }

      w0 <- new_w0
      mu0 <- new_mu0
      var0 <- new_var0
    }

    return(list(new_mu0, new_var0))
  }
  find_peak_set <- function(sample_data, tol = 1e-8) {

    k <- length(sample_data)

    log_lik <- rep(NA, k)

    for (l in 2:(k - 1)) {
      Param <- LRT_H1_new(sample_data, l)
      mu_hat <- Param[[1]]
      var_hat <- Param[[2]]

      log_lik[l] <- loglik_umbrella_vec(sample_data, mu_hat, var_hat)
    }

    max_ll <- max(log_lik, na.rm = TRUE)

    # Return all h with equal (up to tolerance) likelihood
    peak_set <- which(abs(log_lik - max_ll) < tol)

    list(
      peak_set = peak_set,
      loglik = log_lik,
      max_loglik = max_ll
    )
  }
  Tstat_vec <- function(sample_data_list) {

    M <- sapply(sample_data_list, mean)
    V <- sapply(sample_data_list, var)
    n <- sapply(sample_data_list, length)

    len <- length(sample_data_list)

    Tvec <- numeric(len * (len - 1) / 2)
    idx <- 1

    for (i in 2:len) {
      for (j in 1:(i - 1)) {
        Tvec[idx] <- (M[i] - M[j]) /
          sqrt(V[i] / n[i] + V[j] / n[j])
        idx <- idx + 1
      }
    }
    return(Tvec)
  }
  Trend_umb_order_stat <- function(sample_data, h) {
    k <- length(sample_data)
    stopifnot(h >= 1, h <= k)
    n <- sapply(sample_data, length)
    stopifnot(all(n >= 2))
    sample_data1 <- sample_data[1:h]
    sample_data2 <- sample_data[h:k]
    u1 <- length(sample_data1)
    u2 <- length(sample_data2)
    Test1 <- (Tstat_vec(sample_data1))
    Test2 <- (Tstat_vec(rev(sample_data2)))
    T <- mean(c(Test1, Test2))
    return(T)
  }
  if (!is.null(seed)) set.seed(seed)
  sample_data <- lapply(sample_data, function(x) x[!is.na(x)])
  num_samples = 10000
  num_groups <- length(sample_data)
  if (num_groups < 3)
    stop("At least 3 groups required")
  len_vec <- sapply(sample_data, length)
  if (any(len_vec < 2)) stop("Each group must have at least 2 observations (n_i >= 2).")
  eps <- 1e-8  # small value for numerical stability

  var_data <- sapply(1:num_groups, function(j) var(sample_data[[j]]))

  if (any(var_data < 0)) stop("Negative variance found - test is undefined.")

  if (any(var_data == 0)) {
    warning("Zero group variance(s) detected. Replacing with small epsilon for stability.")
    var_data <- pmax(var_data, eps)
  }

  peak_supplied <- !is.null(h)

  if (!peak_supplied) {
    h <- find_peak_set(sample_data)$peak_set[1]
  }
  if (h == 1 || h == num_groups) {
    stop(paste0(
      "Estimated h = ", h,
      " is outside valid range. Valid range is 2 <= h <= ",
      num_groups - 1
    ))
  }
  D_star_mean <- numeric(num_samples)
  for (i in 1:num_samples) {

    bootstrap_samples <- lapply(sample_data, function(x)
      rnorm(length(x), mean = 0, sd = sqrt(var(x))))

    if (!peak_supplied) {
      h_boot <- find_peak_set(bootstrap_samples)$peak_set[1]
    } else {
      h_boot <- h
    }

    D_star_mean[i] <- Trend_umb_order_stat(bootstrap_samples, h_boot)
  }


  quantile_value <- quantile(D_star_mean, probs = 1 - significance_level)
  T1 <- Trend_umb_order_stat(sample_data, h)

  decision <- ifelse(T1 > quantile_value,
                     "Reject null hypothesis",
                     "Do not reject null hypothesis")

  return(list(
    peak_type     = ifelse(peak_supplied, "Known", "Estimated"),
    peak_location = h,
    MBT_test_statistic = T1,
    critical_value = quantile_value,
    decision = decision
  ))

}

#' UniLRT Test for Unimodal (Umbrella) Alternatives
#'
#' Implements the UniLRT (Likelihood-Ratio based) test for detecting unimodal
#' (umbrella-shaped) patterns in group means under a heteroscedastic
#' one-way ANOVA model. The test computes a likelihood-ratio type statistic
#' using order-constrained (umbrella) maximum likelihood estimates, with
#' the peak either supplied or estimated from the data.
#'
#' @export
#'
#' @param sample_data A list of numeric vectors, where each vector contains
#'   observations from one group.
#' @param significance_level A numeric value in \eqn{(0,1)} specifying the
#'   significance level of the test (e.g., \code{0.05}).
#' @param h Integer specifying the known peak location. If \code{NULL},
#'   the peak is estimated from the data using likelihood maximization under
#'   unimodal constraints.
#' @param seed Optional integer seed for reproducibility.
#'
#' @return A list with:
#' \itemize{
#'   \item \code{peak_type}: Whether the peak is \code{"Known"} or \code{"Estimated"}.
#'   \item \code{peak_location}: The supplied or estimated peak.
#'   \item \code{UniLRT_test_statistic}: Observed UniLRT test statistic (λ).
#'   \item \code{critical_value}: Bootstrap critical value at the given significance level.
#'   \item \code{decision}: Test decision (\code{"Reject null hypothesis"} or \code{"Do not reject null hypothesis"}).
#' }
#'
#' @details
#' Let \eqn{\bar{X}_i}, \eqn{S_i^2}, and \eqn{n_i} denote the sample mean,
#' sample variance, and sample size of group \eqn{i}, respectively.
#'
#' The likelihood under the umbrella alternative with peak at \eqn{h} is computed
#' using constrained MLEs for the increasing (1,...,h) and decreasing (h,...,k)
#' segments. The test statistic λ is the product of weighted likelihood ratios
#' across all groups:
#' \deqn{
#' \lambda = \prod_{i=1}^k \left( \frac{\text{Var}_{H_1,i}}{\text{Var}_{H_0,i}} \right)^{n_i/2}.
#' }
#'
#' When \code{h} is unknown, it is estimated as the peak that maximizes the
#' umbrella log-likelihood. Critical values are obtained via a parametric
#' bootstrap under the null hypothesis (mean zero, observed variances).
#'
#' Small values of \eqn{\lambda} provide evidence against the null hypothesis.
#' @importFrom Iso pava
#' @importFrom stats rnorm var quantile
#'
#' @author Subha Halder
#'
#' @examples
#' set.seed(123)
#' x1 <- rnorm(15, 0, 1)
#' x2 <- rnorm(18, 1.0, 1.3)
#' x3 <- rnorm(20, 2.2, 1.4)
#' x4 <- rnorm(17, 1.1, 1.6)
#'
#' UniLRT(
#'   sample_data = list(x1, x2, x3, x4),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#'
#' UniLRT(
#'   sample_data = list(x1, x2, x3, x4),
#'   significance_level = 0.05,
#'   h = NULL,
#'   seed = 123
#' )
#'
#' \donttest{
#' UniLRT(
#'   sample_data = list(x1, x2, x3, x4),
#'   significance_level = 0.05,
#'   h = 3,
#'   seed = 123
#' )
#' UniLRT(
#'   sample_data = list(x1, x2, x3, x4),
#'   significance_level = 0.05,
#'   h = NULL,
#'   seed = 123
#' )
#' }


UniLRT <- function(sample_data, significance_level, h = NULL, seed = NULL) {
  R_MLE <- function(X, n) {
    X1 <- X[-1]
    n1 <- n[-1]
    sorted_indices <- order(X1)
    X1_sorted <- X1[sorted_indices]
    n1_sorted <- n1[sorted_indices]
    A <- numeric(length(X1_sorted))
    for (j in 2:length(X)) {
      A[j-1] <- (n[1] * X[1] + sum(n1_sorted[1:(j - 1)] * X1_sorted[1:(j - 1)])) /
        (n[1] + sum(n1_sorted[1:(j - 1)]))
    }
    if (all(X1 >= X[1])) {
      new_X <- X
    } else if (A[length(X)-2] >= X1_sorted[length(X)-1]) {
      X <- rep(A[length(X)-1], length(X))
      new_X <- X
    } else {
      comparisons <- logical(length(X1_sorted) - 1)
      comparisons1 <- logical(length(X1_sorted) - 1)
      stored_values <- numeric(0)
      for (k in 1:(length(X1_sorted) - 1)) {
        comparisons[k] <- A[k] < X1_sorted[k + 1]
        if(comparisons1[k] <- A[k] < X1_sorted[k + 1]) {
          for (s in 1:k) {
            stored_values[s] <- X1_sorted[s]
          }
          break
        }
      }
      selected_A_values <- A[comparisons]
      X[1] <- selected_A_values[1]
      for (l in 2:length(X)) {
        if (X[l] %in% stored_values) {
          X[l] <- selected_A_values[1]
        }
      }
      new_X <- X
    }
    return(new_X)
  }
  unimodal <- function(X, w, lmode) {
    if(lmode==length(X)){
      new_X <- Iso::pava(X,w)
    } else if (lmode==1){
      new_X <- -(Iso::pava(-X,w))
    } else{
      X1 <- X[1:(lmode-1)]
      X2 <- X[(lmode+1):length(X)]
      w1 <- w[1:(lmode-1)]
      w2 <- w[(lmode+1):length(X)]
      newX1 <- Iso::pava(X1,w1)
      newX2 <- -(Iso::pava(-X2,w2))
      Y <- c(X[lmode],newX1,newX2)
      w_new<- c(w[lmode],w1,w2)
      v <- -(R_MLE(-Y,w_new))
      max_v <- v[-1]
      new_X1 <- max_v[1:length(X1)]
      new_X2 <- max_v[(length(X1)+1):length(max_v)]
      new_X <- c(new_X1,v[1],new_X2)
    }
    return(new_X)
  }
  LRT_H1_new <- function(sample_data_list, h) {
    n <- sapply(sample_data_list, length)
    mu0 <- sapply(sample_data_list, mean)
    var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - mu0[i])^2) / n[i])
    w0 <- n / var0

    repeat {
      new_mu0 <- unimodal(X = sapply(sample_data_list, mean), w = w0, lmode = h)
      new_var0 <- sapply(1:length(sample_data_list), function(i) sum((sample_data_list[[i]] - new_mu0[i])^2) / n[i])
      new_w0 <- n / new_var0

      if (max(abs(new_mu0 - mu0)) <= 0.00001) {
        break  # Exit the loop if the difference is less than epsilon
      }

      w0 <- new_w0
      mu0 <- new_mu0
      var0 <- new_var0
    }

    return(list(new_mu0, new_var0))
  }
  loglik_umbrella_vec <- function(sample_data_list, mu, sigma2) {

    n <- sapply(sample_data_list, length)

    rss <- sapply(seq_along(sample_data_list), function(i)
      sum((sample_data_list[[i]] - mu[i])^2)
    )

    sum(-0.5 * n * log(sigma2) - 0.5 * rss / sigma2)
  }
  find_peak_set <- function(sample_data, tol = 1e-8) {

    k <- length(sample_data)

    log_lik <- rep(NA, k)

    for (l in 2:(k - 1)) {
      Param <- LRT_H1_new(sample_data, l)
      mu_hat <- Param[[1]]
      var_hat <- Param[[2]]

      log_lik[l] <- loglik_umbrella_vec(sample_data, mu_hat, var_hat)
    }

    max_ll <- max(log_lik, na.rm = TRUE)

    # Return all h with equal (up to tolerance) likelihood
    peak_set <- which(abs(log_lik - max_ll) < tol)

    list(
      peak_set = peak_set,
      loglik = log_lik,
      max_loglik = max_ll
    )
  }
  LRT_H0_new <- function(sample_data_list) {
    means <- sapply(sample_data_list, mean)
    sample_sizes <- sapply(sample_data_list, length)
    S <- unlist(sample_data_list)
    mu1 <- mean(S)
    var1 <- sapply(1:length(sample_data_list), function(i) (sum((sample_data_list[[i]] - means[i])^2)) / sample_sizes[i])
    u1 <- sample_sizes / var1

    repeat {
      new_mu1 <- (sum(u1 * means)) / sum(u1)
      new_var1 <- sapply(1:length(sample_data_list), function(i) (sum((sample_data_list[[i]] - new_mu1)^2)) / sample_sizes[i])
      new_u1 <- sample_sizes / new_var1

      if (max(abs(new_mu1 - mu1)) <= 0.0000001) {
        break  # Exit the loop if the difference is less than epsilon
      }

      u1 <- new_u1
      mu1 <- new_mu1
      var1 <- new_var1
    }

    return(var1)
  }
  if (!is.null(seed)) set.seed(seed)

  sample_data <- lapply(sample_data, function(x) x[!is.na(x)])
  num_samples <- 10000
  num_groups  <- length(sample_data)

  if (num_groups < 3)
    stop("At least 3 groups required")
  len_vec <- sapply(sample_data, length)
  if (any(len_vec < 2)) stop("Each group must have at least 2 observations (n_i >= 2).")
  group_vars <- sapply(sample_data, var)
  eps <- 1e-8
  if (any(group_vars < 0)) stop("Negative variance found - test is undefined.")
  if (any(group_vars == 0)) {
    warning("Zero group variance(s) detected. Replacing by small epsilon for numerical stability.")
    group_vars <- pmax(group_vars, eps)
  }
  peak_supplied <- !is.null(h)

  if (!peak_supplied) {
    h <- find_peak_set(sample_data)$peak_set[1]
  }

  if (h == 1 || h == num_groups) {
    stop(paste0(
      "Peak h = ", h, " is invalid. Must satisfy 2 <= h <= ", num_groups - 1
    ))
  }

  # Observed test statistic
  T_obs <- LRT_H1_new(sample_data, h)[[2]] / LRT_H0_new(sample_data)
  weights <- sapply(1:num_groups, function(i) T_obs[i]^(length(sample_data[[i]]) / 2))
  lambda <- prod(weights)

  lambda_values_star <- numeric(num_samples)

  for (i in 1:num_samples) {

    # Null bootstrap
    boot_data <- lapply(1:num_groups, function(j) {
      rnorm(length(sample_data[[j]]), mean = 0, sd = sqrt(group_vars[j]))
    })

    # Peak location
    if (!peak_supplied) {
      h_boot <- find_peak_set(boot_data)$peak_set[1]
    } else {
      h_boot <- h
    }

    # Likelihood ratio
    T_star <- LRT_H1_new(boot_data, h_boot)[[2]] / LRT_H0_new(boot_data)
    weights <- sapply(1:num_groups, function(i) T_star[i]^(length(boot_data[[i]]) / 2))
    lambda_values_star[i] <- prod(weights)
  }

  # Left-tail rejection (small values reject)
  critical_value <- quantile(lambda_values_star, significance_level)

  decision <- ifelse(lambda < critical_value,
                     "Reject null hypothesis",
                     "Do not reject null hypothesis")

  return(list(
    peak_type            = ifelse(peak_supplied, "Known", "Estimated"),
    peak_location        = h,
    UniLRT_test_statistic = lambda,
    critical_value       = critical_value,
    decision             = decision
  ))
}


