# oeis-a083567

Lean 4 formalization establishing a uniform shifted Gaussian local limit theorem for `B(k^2) - 2 B(k)`, where `B(k)` is the binary digit sum of `k`, resolving Giuseppe Melfi's 2004 Conjecture 3 at `k = 2` ([arXiv:math/0404555](https://arxiv.org/abs/math/0404555), Section 5, p. 6) in the affirmative and disproving the 2003 asymptotic conjecture on [OEIS sequence A083567](https://oeis.org/A083567).

## Main results

- **Uniform prefix exponential-sum decay and joint Gaussian moments** (`prefixExpSum_uniform_bound`, `joint_gaussian_moments_tendsto`): proves `|S_{m,P}(theta_1, theta_2)| <= C_0 / (1 + m theta_2^2)^2` for all `m >= 1`, `P < 2^(m / 100)`, `theta_1 in R`, and `theta_2 in [-1/2, 1/2]`, and establishes convergence of all empirical normalized joint moments of `(B(k), B(k^2))` over `1 <= k <= n` to independent standard Gaussian moments.
- **Uniform local limit theorem, Melfi's asymptotic, and disproof of the A083567 conjecture** (`shiftedCountFunc_uniform_local_limit`, `countFunc_asymptotic`, `countFunc_initial_and_global_bounds`, `countFunc_div_n_div_log_tendsto_atTop_and_disproof`): proves `sup_{t in Z} |(sqrt(log n) / n) p_t(n) - G_2 exp(-(log 2) t^2 / (3 log n))| -> 0` with `G_2 = sqrt(log 2 / (3 pi))`, deduces `p(n) ~ G_2 n / sqrt(log n)`, exact initial values (`p(n) = 0` for `n <= 20`, `p(21) = 1`), and global two-sided bounds of order `n / sqrt(log n)` for all `n >= 21`, and shows `p(n) / (n / log n) -> +infinity` so no real limit `c` exists.
- **Linear Hamming-weight phase transition and modular equidistribution** (`linearCountFunc_phase_transition`, `modCountFunc_equidistribution`): classifies `N_{p,q,t}(n) = |{1 <= k <= n : p B(k) = q B(k^2) + t}|` for all `(p, q) != (0, 0)` (asymptotic `G_2 n / sqrt(log n)` when `p = 2 q` and `q | t`, identically zero when `p = 2 q` and `q` does not divide `t`, and `o(n / (log n)^R)` for every `R >= 0` when `p != 2 q`), and proves `|M_{d,a}(n) / n - 1/d| <= C / (log n)^2` for all `d >= 1`, `a in Z`, and `n >= 2`.

## Repository layout

- `OeisA083567.lean` -- self-contained definitions and complete proofs of all 8 exported theorems, importing only `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`.
- `Challenge.lean` and `Solution.lean` -- statement and solution entrypoints checked by `comparator.json`.
- `paper/oeis_a083567.tex` and `paper/oeis_a083567.pdf` -- companion exposition with numerical tables and line-anchored declaration summary.
- `formalization.yaml` -- [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata record.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).
