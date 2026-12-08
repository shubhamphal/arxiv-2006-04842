# arxiv-2006-04842

Lean 4 and Mathlib formalization of **Non-Unimodality of Schubert Mather Polynomials on the
Freudenthal Variety and Log-Concavity Dichotomy on Smooth Quadrics**, answering Conjecture 9.9(a)
(Section 9.3, p. 26 of [arXiv:2006.04842](https://arxiv.org/abs/2006.04842), published as
Conjecture 8.9(a), Section 8.3, p. 570 in [*Algebr. Geom.* **10** (2023), no. 5,
554--575](https://doi.org/10.14231/ag-2023-019)) of Leonardo C. Mihalcea and Rahul Singh in the
negative, and simultaneously refuting Conjecture 8.1(a) ([*Contemp. Math.* **804** (2024),
1--52](https://doi.org/10.1090/conm/804/16110)) of Paolo Aluffi, Leonardo C. Mihalcea, Jorg
Schurmann, and Changjian Su on Chern--Schwartz--MacPherson polynomials of cominuscule Schubert
varieties.

- **Authors:** Shubham Milind Phal, Gemini (Google DeepMind)
- **License:** Apache-2.0
- **Toolchain:** `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`, `0` custom axioms)
- **Classification:** arXiv `math.AG`, `math.CO`, `math.RT`; MSC2020 `14M15`, `14C17`, `05E14`, `17B25`, `20F55`, `32S60`

## Mathematical Summary

For a complex cominuscule flag variety `G/P` with minimal parabolic coset set `W^P` and a Schubert
variety `X_w` (`w in W^P`) of dimension `l(w)`, the Chern--Mather class expands in the Schubert
basis as `c_Ma(X_w) = sum_{v in W^P} a_{w, v} [X_v]` via the conormal-bundle pushforward formula
`pi_*(prod_{a in I(w)} (1 + c_1(L_{-a})) cap [X_w^B])`, yielding the Mather polynomial
`M_w(x) = sum_{v in W^P} a_{w, v} x^{l(v)} in Z[x]`.

1. **Counterexample on the 27-dimensional minuscule Freudenthal variety `E_7/P_7` (Theorem 1.2 and
   Corollary 1.3):** On the `E_7` root system (`126` roots, minuscule node `alpha_7`,
   `|W(E_7)^{P_7}| = 56`), the unique length-`24` singular Schubert variety `X_{w_{52}}`
   (`w_{52} = s_5 s_6 s_7 w_0^{P_7}`) has degree-`24` Mather polynomial with all `25` coefficients
   strictly positive (`M_{w_{52}}(0) = 140`, `M_{w_{52}}(1) = 105721800`,
   `M_{w_{52}}(-1) = -4269740`), strict interior valley
   `a_9 = 16264930 > a_{10} = 15872865 < a_{11} = 16960704` (disproving unimodality), and internal
   log-concavity failure set `{6, 10, 19}`. The smooth ambient variety `E_7/P_7 = X_{w_0^{P_7}}`
   has degree-`27` Mather polynomial with all `28` coefficients strictly positive
   (`M_{w_0}(0) = 56`, `M_{w_0}(1) = 395484416`, `M_{w_0}(-1) = -13587208`), unique peak
   `b_{11} = 63010890` (strictly unimodal), and internal log-concavity failure set
   `{6, 10, 17, 19, 23}`. Because `c_SM(X_w) = c_Ma(X_w)` on simply laced minuscule spaces, the
   same variety `X_{w_{52}}` has non-unimodal Chern--Schwartz--MacPherson polynomial.
2. **Projective spaces and smooth odd and even quadrics (Theorems 1.4 and 1.5):** Every Schubert
   variety in `P^n = A_n/P_1` (`n >= 1`) has binomial, positive, log-concave, unimodal Mather
   polynomial `sum_{j=0}^{l(w)} C(l(w) + 1, j + 1) x^j`. Writing
   `q(N, k) = [h^k] (1 + h)^N / (1 + 2 h)`, the top Mather polynomial of every smooth odd quadric
   `Q^{2n-1} = B_n/P_1` (`n >= 2`, including `OG(1, 7) = B_3/P_1` with
   `6 + 18 x + 26 x^2 + 11 x^3 + 5 x^4 + x^5`) and every smooth even quadric `Q^{2n-2} = D_n/P_1`
   (`n >= 3`) is strictly positive and unimodal, is log-concave only for `B_2/P_1` and `D_3/P_1`,
   and fails internal log-concavity at the unique index `j = n` for all `n >= 3` in type `B_n` and
   all `n >= 4` in type `D_n`, while all Schubert varieties of length `< n` have binomial
   log-concave Mather polynomials.

## Public Declarations in `Arxiv200604842.lean`

All 18 public definitions and 12 exported theorems reside in namespace `Arxiv200604842` in strictly
ascending source-line order within each table:

### Definitions

| Declaration | Source | Paper | Description |
| --- | --- | --- | --- |
| `Arxiv200604842.IsCominuscule` | [`Arxiv200604842.lean#L16`](Arxiv200604842.lean#L16) | Section 2.1, Eq. (13) | Cominuscule simple root predicate requiring p-coordinate in {0, 1} on Phi^+. |
| `Arxiv200604842.inversionSet` | [`Arxiv200604842.lean#L22`](Arxiv200604842.lean#L22) | Section 2.1, Eq. (14) | Positive inversion set I(w) = {i in Phi^+ : w(i) notin Phi^+}. |
| `Arxiv200604842.weylLength` | [`Arxiv200604842.lean#L27`](Arxiv200604842.lean#L27) | Section 2.1, Eq. (14) | Coxeter length l(w) = card (inversionSet b w). |
| `Arxiv200604842.IsMinCosetRep` | [`Arxiv200604842.lean#L33`](Arxiv200604842.lean#L33) | Section 2.1, Eq. (15) | Minimal parabolic coset predicate w in W^P for maximal parabolic omitting p. |
| `Arxiv200604842.chevalleyCap` | [`Arxiv200604842.lean#L39`](Arxiv200604842.lean#L39) | Section 2.1, Eq. (16) | Integral Chevalley first-Chern-class operator on P.weylGroup ->_0 Z. |
| `Arxiv200604842.chernListCap` | [`Arxiv200604842.lean#L50`](Arxiv200604842.lean#L50) | Eq. (2), Proposition 2.1 | Fold product of (1 + chevalleyCap b a) over a root list L. |
| `Arxiv200604842.parabolicPush` | [`Arxiv200604842.lean#L56`](Arxiv200604842.lean#L56) | Eq. (2), Section 2.2 | Proper pushforward pi_* : Z[W] -> Z[W] onto minimal coset classes W^P. |
| `Arxiv200604842.matherClass` | [`Arxiv200604842.lean#L66`](Arxiv200604842.lean#L66) | Section 1.1, Eq. (2) | Cominuscule Schubert Mather class c_Ma(X_w) in Z[W]. |
| `Arxiv200604842.schubertPolynomial` | [`Arxiv200604842.lean#L72`](Arxiv200604842.lean#L72) | Section 1.1, Eq. (3) | Degree-generating polynomial sum_v c_v x^{l(v)} in Z[x] of a Schubert cycle. |
| `Arxiv200604842.matherPolynomial` | [`Arxiv200604842.lean#L77`](Arxiv200604842.lean#L77) | Section 1.1, Eq. (3) | Schubert Mather polynomial M_w(x) in Z[x]. |
| `Arxiv200604842.HasPositiveCoeffs` | [`Arxiv200604842.lean#L82`](Arxiv200604842.lean#L82) | Section 1.1 | Strict coefficient positivity 0 < f.coeff k for all k <= d. |
| `Arxiv200604842.IsUnimodal` | [`Arxiv200604842.lean#L87`](Arxiv200604842.lean#L87) | Section 1.1 | Unimodality of f.coeff on {0, ..., d}. |
| `Arxiv200604842.IsLogConcave` | [`Arxiv200604842.lean#L94`](Arxiv200604842.lean#L94) | Section 1.1 | Internal log-concavity of f.coeff on {0, ..., d}. |
| `Arxiv200604842.MihalceaSinghUnimodalityConjecture` | [`Arxiv200604842.lean#L100`](Arxiv200604842.lean#L100) | Conjecture 1.1 | Universal Mihalcea--Singh positivity and unimodality conjecture for cominuscule Mather polynomials. |
| `Arxiv200604842.e7CartanMatrix` | [`Arxiv200604842.lean#L7450`](Arxiv200604842.lean#L7450) | Section 1.2, Eq. (4) | Bourbaki 7 x 7 Cartan matrix of type E_7 (minuscule node at index 6). |
| `Arxiv200604842.e7W52MatherCoeff` | [`Arxiv200604842.lean#L7462`](Arxiv200604842.lean#L7462) | Theorem 1.2(1), Table 3 | Exact 25 coefficients a_0, ..., a_{24} of M_{w_{52}}(x) on E_7/P_7. |
| `Arxiv200604842.e7W0MatherCoeff` | [`Arxiv200604842.lean#L7494`](Arxiv200604842.lean#L7494) | Theorem 1.2(2), Table 4 | Exact 28 coefficients b_0, ..., b_{27} of M_{w_0}(x) on E_7/P_7 (peak b_{11} = 63010890). |
| `Arxiv200604842.quadricChernCoeff` | [`Arxiv200604842.lean#L7642`](Arxiv200604842.lean#L7642) | Section 1.2, Eq. (6) | Smooth quadric tangent Chern coefficient q(N, k) = [h^k] (1 + h)^N / (1 + 2 h). |

### Exported Theorems

| Theorem | Source | Paper | Statement |
| --- | --- | --- | --- |
| `Arxiv200604842.chevalleyCap_comm` | [`Arxiv200604842.lean#L601`](Arxiv200604842.lean#L601) | Proposition 2.1 | Any two Chevalley operators chevalleyCap b a and chevalleyCap b c commute. |
| `Arxiv200604842.matherClass_eq_of_perm` | [`Arxiv200604842.lean#L609`](Arxiv200604842.lean#L609) | Proposition 2.1, Eq. (17) | Permutation invariance of parabolicPush (chernListCap b L [X_w^B]) for L ~ I(w). |
| `Arxiv200604842.exists_e7_freudenthal_counterexample` | [`Arxiv200604842.lean#L7537`](Arxiv200604842.lean#L7537) | Theorem 1.2 | Full E_7/P_7 theorem: exact positive non-unimodal M_{w_{52}} (LC failures {6, 10, 19}) and positive unimodal M_{w_0} (LC failures {6, 10, 17, 19, 23}). |
| `Arxiv200604842.not_mihalceaSinghUnimodalityConjecture` | [`Arxiv200604842.lean#L7633`](Arxiv200604842.lean#L7633) | Corollary 1.3 | Disproof of MihalceaSinghUnimodalityConjecture (Conjecture 8.9(a) / preprint Conjecture 9.9(a)). |
| `Arxiv200604842.quadricChernCoeff_eq_alternating_sum` | [`Arxiv200604842.lean#L7647`](Arxiv200604842.lean#L7647) | Proposition 5.1(1) | Closed sum q(N, k) = sum_{i=0}^k (-2)^i C(N, k - i). |
| `Arxiv200604842.quadricChernCoeff_pascal` | [`Arxiv200604842.lean#L7655`](Arxiv200604842.lean#L7655) | Proposition 5.1(1) | Pascal recurrence q(N + 1, k + 1) = q(N, k + 1) + q(N, k). |
| `Arxiv200604842.quadricChernCoeff_pos_and_logConcave` | [`Arxiv200604842.lean#L7666`](Arxiv200604842.lean#L7666) | Proposition 5.1(2) | Boundary values, positivity, internal log-concavity, and mode bounds for q(N, k). |
| `Arxiv200604842.quadricChernCoeff_logConcave_failure` | [`Arxiv200604842.lean#L7738`](Arxiv200604842.lean#L7738) | Proposition 5.1(3) | Strict factor-2 log-concavity failure at middle degree for odd (n >= 3) and even (n >= 4) quadrics. |
| `Arxiv200604842.typeA_projective_mather_classification` | [`Arxiv200604842.lean#L8142`](Arxiv200604842.lean#L8142) | Theorem 1.4 | Complete binomial log-concave unimodal Mather polynomial classification for P^n = A_n/P_1 (n >= 1). |
| `Arxiv200604842.typeB_odd_quadric_mather_classification` | [`Arxiv200604842.lean#L9386`](Arxiv200604842.lean#L9386) | Theorem 1.5(1) | Top and sub-middle Mather polynomials and unique j = n log-concavity failure for Q^{2n-1} = B_n/P_1 (n >= 2). |
| `Arxiv200604842.typeB3_og17_top_matherPolynomial` | [`Arxiv200604842.lean#L9419`](Arxiv200604842.lean#L9419) | Theorem 1.5(1), Table 5 | Explicit top Mather polynomial 6 + 18 x + 26 x^2 + 11 x^3 + 5 x^4 + x^5 of OG(1, 7) = B_3/P_1. |
| `Arxiv200604842.typeD_even_quadric_mather_classification` | [`Arxiv200604842.lean#L9442`](Arxiv200604842.lean#L9442) | Theorem 1.5(2) | Top and sub-middle Mather polynomials and unique j = n log-concavity failure for Q^{2n-2} = D_n/P_1 (n >= 3). |

## Repository Layout

- `Arxiv200604842.lean` -- self-contained Lean 4 development (18 public definitions and 12 exported
  theorems, 9,477 lines over a single Mathlib import `Mathlib.LinearAlgebra.RootSystem.Base`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 12 exported theorems.
- `paper/arxiv_2006_04842.tex`, `paper/arxiv_2006_04842.pdf` -- self-contained 27-page AMS paper
  aligned 1-to-1 with all 30 public declarations of `Arxiv200604842.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
./scripts/verify-comparator.sh
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
