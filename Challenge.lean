module

public import Mathlib.LinearAlgebra.RootSystem.Base

@[expose] public section

namespace Arxiv200604842

section Definitions

variable {ι R M N : Type} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- A simple root `p` of a base `b` of a root pairing `P` is cominuscule if every positive root
has `p`-coordinate equal to `0` or `1` in the integral simple-root basis attached to `b`. -/
def IsCominuscule (b : P.Base) (p : b.support) : Prop :=
  ∀ i : ι, b.IsPos i →
    b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) p = 0 ∨
    b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) p = 1

/-- The positive inversion set `{a in Phi^+ | w(a) notin Phi^+}` of a Weyl group element `w`. -/
noncomputable def inversionSet [Fintype ι] (b : P.Base) (w : P.weylGroup) : Finset ι :=
  let _ : DecidablePred b.IsPos := Classical.decPred b.IsPos
  Finset.univ.filter fun i : ι => b.IsPos i ∧ ¬ b.IsPos (w.1.indexEquiv i)

/-- The Coxeter length `l(w) = |{a in Phi^+ | w(a) notin Phi^+}|` of a Weyl group element `w`. -/
noncomputable def weylLength [Fintype ι] (b : P.Base) (w : P.weylGroup) : ℕ :=
  (inversionSet b w).card

/-- Membership in the minimal parabolic coset set `W^P` attached to the maximal parabolic subgroup
omitting a single simple root `p` of `b`: `w(a_j) in Phi^+` for all `j in b.support` with
`j != p`. -/
def IsMinCosetRep (b : P.Base) (p : b.support) (w : P.weylGroup) : Prop :=
  ∀ j : b.support, j ≠ p → b.IsPos (w.1.indexEquiv j.1)

/-- The Chevalley first-Chern-class cap product `c_1(L_{-a}) cap -` on the Schubert homology
free `Z`-module `P.weylGroup ->_0 Z` of `G/B`, mapping `[X_u^B]` to the sum of
`<a, beta^v> [X_{u s_beta}^B]` over all positive roots `beta` with `l(u s_beta) + 1 = l(u)`. -/
noncomputable def chevalleyCap [Fintype ι] [P.IsCrystallographic] (b : P.Base) (a : ι) :
    (P.weylGroup →₀ ℤ) →ₗ[ℤ] (P.weylGroup →₀ ℤ) :=
  let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
  let _ : DecidablePred b.IsPos := Classical.decPred b.IsPos
  Finsupp.linearCombination ℤ fun u : P.weylGroup =>
    (Finset.univ.filter fun β : ι =>
      b.IsPos β ∧ weylLength b (u * RootPairing.weylGroup.ofIdx P β) + 1 = weylLength b u).sum
      fun β : ι =>
        P.pairingIn ℤ a β • Finsupp.single (u * RootPairing.weylGroup.ofIdx P β) (1 : ℤ)

/-- Sequential application of `prod_{a in L} (1 + c_1(L_{-a}))` to a Schubert cycle in `G/B`. -/
noncomputable def chernListCap [Fintype ι] [P.IsCrystallographic] (b : P.Base) (L : List ι)
    (z : P.weylGroup →₀ ℤ) : P.weylGroup →₀ ℤ :=
  L.foldr (fun a acc => acc + chevalleyCap b a acc) z

/-- The proper pushforward `pi_* : A_*(G/B) -> A_*(G/P)` along `G/B -> G/P`, preserving `[X_u^B]`
for minimal coset representatives `u in W^P` and annihilating all other Schubert classes. -/
noncomputable def parabolicPush (b : P.Base) (p : b.support) :
    (P.weylGroup →₀ ℤ) →ₗ[ℤ] (P.weylGroup →₀ ℤ) :=
  let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
  let _ : DecidablePred (IsMinCosetRep b p) := Classical.decPred (IsMinCosetRep b p)
  Finsupp.linearCombination ℤ fun u : P.weylGroup =>
    if IsMinCosetRep b p u then Finsupp.single u (1 : ℤ) else 0

/-- The Mather class `c_Ma(X_w^P) = pi_*(prod_{a in I(w)} (1 + c_1(L_{-a})) cap [X_w^B])` of a
cominuscule Schubert variety `X_w^P` (`w in W^P`), expressed in the Schubert basis of `A_*(G/P)`
by the cominuscule conormal-bundle formula of Mihalcea and Singh. -/
noncomputable def matherClass [Fintype ι] [P.IsCrystallographic] (b : P.Base) (p : b.support)
    (w : P.weylGroup) : P.weylGroup →₀ ℤ :=
  let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
  parabolicPush b p (chernListCap b (inversionSet b w).toList (Finsupp.single w (1 : ℤ)))

/-- The degree-generating polynomial `sum_v c_v x^{l(v)} in Z[x]` of a Schubert cycle `c`. -/
noncomputable def schubertPolynomial [Fintype ι] (b : P.Base)
    (c : P.weylGroup →₀ ℤ) : Polynomial ℤ :=
  c.sum fun v a => Polynomial.C a * Polynomial.X ^ weylLength b v

/-- The Mather polynomial `M_w(x) = sum_{v in W^P} a_{w,v} x^{l(v)} in Z[x]` of `X_w^P`. -/
noncomputable def matherPolynomial [Fintype ι] [P.IsCrystallographic] (b : P.Base)
    (p : b.support) (w : P.weylGroup) : Polynomial ℤ :=
  schubertPolynomial b (matherClass b p w)

/-- Strict coefficient positivity of `f in Z[x]` on degrees `0, 1, ..., d`. -/
def HasPositiveCoeffs (d : ℕ) (f : Polynomial ℤ) : Prop :=
  ∀ k : ℕ, k ≤ d → 0 < f.coeff k

/-- Unimodality of `f in Z[x]` on degrees `0, 1, ..., d`: `a_0 <= ... <= a_m >= ... >= a_d` for
some `m <= d`. -/
def IsUnimodal (d : ℕ) (f : Polynomial ℤ) : Prop :=
  ∃ m : ℕ, m ≤ d ∧
    (∀ i j : ℕ, i ≤ j → j ≤ m → f.coeff i ≤ f.coeff j) ∧
    (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ d → f.coeff j ≤ f.coeff i)

/-- Log-concavity of `f in Z[x]` on degrees `0, 1, ..., d`: `a_i^2 >= a_{i-1} a_{i+1}` for all
`1 <= i <= d - 1`. -/
def IsLogConcave (d : ℕ) (f : Polynomial ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d → f.coeff (i - 1) * f.coeff (i + 1) ≤ f.coeff i ^ 2

/-- Conjecture 9.9(a) (published Conjecture 8.9(a)) of Leonardo C. Mihalcea and Rahul Singh: for
every cominuscule space `G/P` and every `w in W^P`, the Mather polynomial `M_w` has strictly
positive coefficients and is unimodal. -/
def MihalceaSinghUnimodalityConjecture : Prop :=
  ∀ (ι M N : Type) [Fintype ι] [Nonempty ι]
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (P : RootPairing ι ℚ M N) [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible]
    (b : P.Base) (p : b.support),
    IsCominuscule b p →
    ∀ w : P.weylGroup, IsMinCosetRep b p w →
      HasPositiveCoeffs (weylLength b w) (matherPolynomial b p w) ∧
      IsUnimodal (weylLength b w) (matherPolynomial b p w)

end Definitions

section GeneralTheory

variable {ι M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N}

/-- Any two Chevalley first-Chern-class operators `c_1(L_{-alpha_a})` and `c_1(L_{-alpha_c})` on
the Schubert homology `P.weylGroup ->_0 Z` commute. -/
theorem chevalleyCap_comm [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (a c : ι) :
    Commute (chevalleyCap b a) (chevalleyCap b c) := by sorry

/-- Order independence of the cominuscule Mather class `matherClass b p w` under arbitrary
permutations of the positive inversion set `I(w)`. -/
theorem matherClass_eq_of_perm [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (p : b.support) (w : P.weylGroup) (L : List ι)
    (hL : L.Perm (inversionSet b w).toList) :
    let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
    parabolicPush b p (chernListCap b L (Finsupp.single w (1 : ℤ))) = matherClass b p w := by sorry

end GeneralTheory

/-- The `7 x 7` Cartan matrix of Bourbaki type `E_7`, with simple roots numbered `0..6`
corresponding to Bourbaki `a_1, ..., a_7` (`a_2` at index `1` branching from `a_4` at index `3`,
and the minuscule node `a_7` at index `6`). -/
def e7CartanMatrix : Fin 7 → Fin 7 → ℤ
  | 0, c => match c with | 0 => 2 | 1 => 0 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0
  | 1, c => match c with | 0 => 0 | 1 => 2 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => 0 | 6 => 0
  | 2, c => match c with | 0 => -1 | 1 => 0 | 2 => 2 | 3 => -1 | 4 => 0 | 5 => 0 | 6 => 0
  | 3, c => match c with | 0 => 0 | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => 0 | 6 => 0
  | 4, c => match c with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => 2 | 5 => -1 | 6 => 0
  | 5, c => match c with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => -1 | 5 => 2 | 6 => -1
  | 6, c => match c with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => -1 | 6 => 2

/-- The exact `25` coefficients `a_0, ..., a_{24}` of the Mather polynomial
`M_{w_{52}}(x) = sum_{j=0}^{24} a_j x^j` of the unique length-`24` singular Schubert variety
in the `27`-dimensional minuscule Freudenthal variety `E_7/P_7`, exhibiting the strict interior
valley `a_9 = 16264930 > a_{10} = 15872865 < a_{11} = 16960704`. -/
def e7W52MatherCoeff (j : Fin 25) : ℕ :=
  match j.1 with
  | 0 => 140
  | 1 => 1440
  | 2 => 11430
  | 3 => 71550
  | 4 => 361800
  | 5 => 1508520
  | 6 => 3025665
  | 7 => 6659340
  | 8 => 11039295
  | 9 => 16264930
  | 10 => 15872865
  | 11 => 16960704
  | 12 => 13506906
  | 13 => 10325800
  | 14 => 5517741
  | 15 => 2735912
  | 16 => 1233200
  | 17 => 431799
  | 18 => 147677
  | 19 => 34188
  | 20 => 9090
  | 21 => 1572
  | 22 => 220
  | 23 => 15
  | 24 => 1
  | _ => 0

/-- The exact `28` coefficients `a_0, ..., a_{27}` of the Mather polynomial
`M_{w_0}(x) = sum_{j=0}^{27} a_j x^j` of the smooth `27`-dimensional minuscule Freudenthal
variety `E_7/P_7`, unimodal with unique peak `a_{11} = 63010890` and non-log-concave at the exact
five internal degrees `{6, 10, 17, 19, 23}`. -/
def e7W0MatherCoeff (j : Fin 28) : ℕ :=
  match j.1 with
  | 0 => 56
  | 1 => 756
  | 2 => 7812
  | 3 => 62370
  | 4 => 393120
  | 5 => 2003400
  | 6 => 4838796
  | 7 => 12677670
  | 8 => 24867708
  | 9 => 43233108
  | 10 => 49802916
  | 11 => 63010890
  | 12 => 59795196
  | 13 => 54984384
  | 14 => 35785890
  | 15 => 21947811
  | 16 => 12492548
  | 17 => 5672574
  | 18 => 2605012
  | 19 => 845343
  | 20 => 334596
  | 21 => 93612
  | 22 => 24036
  | 23 => 3735
  | 24 => 900
  | 25 => 158
  | 26 => 18
  | 27 => 1
  | _ => 0

/-- Complete exact Mather-polynomial theorem on the `27`-dimensional minuscule Freudenthal variety
`E_7/P_7`: there exists a finite crystallographic reduced irreducible `E_7` root system over `Q`
with base `b`, minuscule node `p` (Bourbaki `a_7`), and `|W(E_7)^{P_7}| = 56` minimal coset
representatives such that:
1. the unique `w_{52} in W(E_7)^{P_7}` of Coxeter length `24` has Mather polynomial with exact
   coefficients `e7W52MatherCoeff` (all `25` strictly positive), strict interior valley
   `a_9 = 16264930 > a_{10} = 15872865 < a_{11} = 16960704`, fails unimodality, and fails
   log-concavity at the exact three internal degrees `{6, 10, 19}`;
2. the unique `w_0 in W(E_7)^{P_7}` of Coxeter length `27` (the smooth ambient `E_7/P_7`) has
   Mather polynomial with exact coefficients `e7W0MatherCoeff` (all `28` strictly positive), is
   unimodal with peak at degree `11` (`a_{11} = 63010890`), and fails log-concavity at the exact
   five internal degrees `{6, 10, 17, 19, 23}`. -/
theorem exists_e7_freudenthal_counterexample :
    ∃ (P : RootPairing (Fin 126) ℚ (Fin 7 → ℚ) (Fin 7 → ℚ))
      (_ : P.IsRootSystem) (_ : P.IsCrystallographic) (_ : P.IsReduced) (_ : P.IsIrreducible)
      (b : P.Base) (e : Fin 7 ≃ b.support) (w52 w0 : P.weylGroup),
      (∀ a c : Fin 7, P.pairing (e a).1 (e c).1 = (e7CartanMatrix a c : ℚ)) ∧
      IsCominuscule b (e 6) ∧
      Nat.card { u : P.weylGroup // IsMinCosetRep b (e 6) u } = 56 ∧
      IsMinCosetRep b (e 6) w52 ∧ weylLength b w52 = 24 ∧
      (∀ u : P.weylGroup, IsMinCosetRep b (e 6) u → weylLength b u = 24 → u = w52) ∧
      (∀ j : Fin 25, (matherPolynomial b (e 6) w52).coeff j.1 = (e7W52MatherCoeff j : ℤ)) ∧
      (matherPolynomial b (e 6) w52).natDegree = 24 ∧
      HasPositiveCoeffs 24 (matherPolynomial b (e 6) w52) ∧
      ¬ IsUnimodal 24 (matherPolynomial b (e 6) w52) ∧
      (∀ j : ℕ, 1 ≤ j → j + 1 ≤ 24 →
        ((matherPolynomial b (e 6) w52).coeff j ^ 2 <
          (matherPolynomial b (e 6) w52).coeff (j - 1) *
            (matherPolynomial b (e 6) w52).coeff (j + 1) ↔
          j = 6 ∨ j = 10 ∨ j = 19)) ∧
      ¬ IsLogConcave 24 (matherPolynomial b (e 6) w52) ∧
      IsMinCosetRep b (e 6) w0 ∧ weylLength b w0 = 27 ∧
      (∀ u : P.weylGroup, IsMinCosetRep b (e 6) u → weylLength b u = 27 → u = w0) ∧
      (∀ j : Fin 28, (matherPolynomial b (e 6) w0).coeff j.1 = (e7W0MatherCoeff j : ℤ)) ∧
      (matherPolynomial b (e 6) w0).natDegree = 27 ∧
      HasPositiveCoeffs 27 (matherPolynomial b (e 6) w0) ∧
      IsUnimodal 27 (matherPolynomial b (e 6) w0) ∧
      (∀ j : ℕ, 1 ≤ j → j + 1 ≤ 27 →
        ((matherPolynomial b (e 6) w0).coeff j ^ 2 <
          (matherPolynomial b (e 6) w0).coeff (j - 1) *
            (matherPolynomial b (e 6) w0).coeff (j + 1) ↔
          j = 6 ∨ j = 10 ∨ j = 17 ∨ j = 19 ∨ j = 23)) ∧
      ¬ IsLogConcave 27 (matherPolynomial b (e 6) w0) := by sorry

/-- Negative resolution of Conjecture 9.9(a) (published Conjecture 8.9(a)) of Leonardo C. Mihalcea
and Rahul Singh (`arXiv:2006.04842`): it is not the case that for every finite crystallographic
reduced irreducible root system, cominuscule simple root `p`, and minimal parabolic coset
representative `w in W^{P}`, the Schubert Mather polynomial `M_w(x)` is unimodal. -/
theorem not_mihalceaSinghUnimodalityConjecture :
    ¬ MihalceaSinghUnimodalityConjecture := by sorry

/-- The smooth quadric tangent Chern coefficient `q(N, k) = [h^k] (1 + h)^N / (1 + 2 h)`,
defined recursively by `q(N, 0) = 1` and `q(N, k + 1) = C(N, k + 1) - 2 q(N, k)`. -/
def quadricChernCoeff : ℕ → ℕ → ℤ
  | _, 0 => 1
  | N, k + 1 => (N.choose (k + 1) : ℤ) - 2 * quadricChernCoeff N k

/-- Closed alternating binomial sum `q(N, k) = sum_{i = 0}^k (-2)^i C(N, k - i)` for the
quadric tangent Chern coefficients. -/
theorem quadricChernCoeff_eq_alternating_sum (N k : ℕ) : quadricChernCoeff N k =
    ∑ i ∈ Finset.range (k + 1), (-2 : ℤ) ^ i * (N.choose (k - i) : ℤ) := by sorry

/-- Pascal recurrence `q(N + 1, k + 1) = q(N, k + 1) + q(N, k)` for the quadric tangent Chern
coefficients. -/
theorem quadricChernCoeff_pascal (N k : ℕ) :
    quadricChernCoeff (N + 1) (k + 1) = quadricChernCoeff N (k + 1) + quadricChernCoeff N k := by
  sorry

/-- Boundary evaluations `q(N, N - 2) = floor(N / 2)` and `q(N, N - 1) = N mod 2`, strict
positivity on `0 <= k <= N - 2`, internal log-concavity, and strict increase up to the mode
followed by weak decrease for `quadricChernCoeff`. -/
theorem quadricChernCoeff_pos_and_logConcave :
    (∀ N : ℕ, 3 ≤ N → quadricChernCoeff N (N - 2) = ((N / 2 : ℕ) : ℤ) ∧
      quadricChernCoeff N (N - 1) = ((N % 2 : ℕ) : ℤ)) ∧
    (∀ N k : ℕ, 3 ≤ N → k ≤ N - 2 → 0 < quadricChernCoeff N k) ∧
    (∀ N k : ℕ, 3 ≤ N → 1 ≤ k → k + 1 ≤ N - 2 →
      quadricChernCoeff N (k - 1) * quadricChernCoeff N (k + 1) ≤ quadricChernCoeff N k ^ 2) ∧
    (∀ N k : ℕ, 4 ≤ N → 2 * k + 3 ≤ N → quadricChernCoeff N k < quadricChernCoeff N (k + 1)) ∧
    (∀ N k : ℕ, 3 ≤ N → N ≤ 2 * k + 2 → k + 3 ≤ N →
      quadricChernCoeff N (k + 1) ≤ quadricChernCoeff N k) := by sorry

/-- Strict failure of factor-`2` log-concavity at the middle degree of odd quadrics
(`q(2 n + 1, n - 1)^2 < 2 q(2 n + 1, n) q(2 n + 1, n - 2)` for `n >= 3`) and even quadrics
(`q(2 n, n - 2)^2 < 2 q(2 n, n - 1) q(2 n, n - 3)` for `n >= 4`). -/
theorem quadricChernCoeff_logConcave_failure :
    (∀ n : ℕ, 3 ≤ n → quadricChernCoeff (2 * n + 1) (n - 1) ^ 2 <
      2 * (quadricChernCoeff (2 * n + 1) n * quadricChernCoeff (2 * n + 1) (n - 2))) ∧
    (∀ n : ℕ, 4 ≤ n → quadricChernCoeff (2 * n) (n - 2) ^ 2 <
      2 * (quadricChernCoeff (2 * n) (n - 1) * quadricChernCoeff (2 * n) (n - 3))) := by sorry

/-- Complete Mather polynomial classification for projective space `P^n = A_n / P_1` (`n >= 1`):
every Schubert variety `X_w` (`w in W^P`, `0 <= l(w) <= n`) has binomial Mather polynomial
`sum_{j = 0}^{l(w)} C(l(w) + 1, j + 1) x^j`, strictly positive, log-concave, and unimodal. -/
theorem typeA_projective_mather_classification (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ι M N : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (_ : AddCommGroup M) (_ : Module ℚ M) (_ : AddCommGroup N) (_ : Module ℚ N)
      (P : RootPairing ι ℚ M N) (_ : P.IsRootSystem) (_ : P.IsCrystallographic)
      (_ : P.IsReduced) (_ : P.IsIrreducible) (b : P.Base) (p : b.support),
      Fintype.card b.support = n ∧ Fintype.card ι = n * (n + 1) ∧ IsCominuscule b p ∧
      Nat.card {w : P.weylGroup // IsMinCosetRep b p w} = n + 1 ∧
      (∀ d : ℕ, d ≤ n → ∃! w : P.weylGroup, IsMinCosetRep b p w ∧ weylLength b w = d) ∧
      (∀ w : P.weylGroup, IsMinCosetRep b p w →
        matherPolynomial b p w = ∑ j ∈ Finset.range (weylLength b w + 1),
          Polynomial.C (((weylLength b w + 1).choose (j + 1) : ℕ) : ℤ) * Polynomial.X ^ j ∧
        HasPositiveCoeffs (weylLength b w) (matherPolynomial b p w) ∧
        IsLogConcave (weylLength b w) (matherPolynomial b p w) ∧
        IsUnimodal (weylLength b w) (matherPolynomial b p w)) := by sorry

/-- Mather polynomials for the non-simply-laced cominuscule odd quadric `Q^{2 n - 1} = B_n / P_1`
(`n >= 2`): the top Schubert variety is strictly positive and unimodal, is log-concave if and
only if `n = 2`, and fails internal log-concavity at the unique index `j = n` for all `n >= 3`;
every sub-middle Schubert variety (`l(w) < n`) has binomial log-concave Mather polynomial. -/
theorem typeB_odd_quadric_mather_classification (n : ℕ) (hn : 2 ≤ n) :
 ∃ (ι M N : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : AddCommGroup M) (_ : Module ℚ M)
  (_ : AddCommGroup N) (_ : Module ℚ N) (P : RootPairing ι ℚ M N) (_ : P.IsRootSystem)
  (_ : P.IsCrystallographic) (_ : P.IsReduced) (_ : P.IsIrreducible) (b : P.Base) (p : b.support),
  Fintype.card b.support = n ∧ Fintype.card ι = 2 * n ^ 2 ∧
  (∃ i j : b.support, P.pairingIn ℤ i.1 j.1 = -2) ∧ IsCominuscule b p ∧
  Nat.card {w : P.weylGroup // IsMinCosetRep b p w} = 2 * n ∧ (∃ wTop : P.weylGroup,
   IsMinCosetRep b p wTop ∧ weylLength b wTop = 2 * n - 1 ∧ (∀ j : ℕ, j ≤ 2 * n - 1 →
    (matherPolynomial b p wTop).coeff j = (if j < n then 2 else 1) *
     quadricChernCoeff (2 * n + 1) (2 * n - 1 - j)) ∧ HasPositiveCoeffs (2 * n - 1)
    (matherPolynomial b p wTop) ∧ IsUnimodal (2 * n - 1) (matherPolynomial b p wTop) ∧
   (IsLogConcave (2 * n - 1) (matherPolynomial b p wTop) ↔ n = 2) ∧ (3 ≤ n → ∀ j : ℕ, 1 ≤ j →
    j + 1 ≤ 2 * n - 1 → ((matherPolynomial b p wTop).coeff j ^ 2 <
     (matherPolynomial b p wTop).coeff (j - 1) * (matherPolynomial b p wTop).coeff (j + 1) ↔
     j = n))) ∧ (∀ w : P.weylGroup, IsMinCosetRep b p w → weylLength b w < n →
   matherPolynomial b p w = ∑ j ∈ Finset.range (weylLength b w + 1), Polynomial.C
    (((weylLength b w + 1).choose (j + 1) : ℕ) : ℤ) * Polynomial.X ^ j ∧ HasPositiveCoeffs
    (weylLength b w) (matherPolynomial b p w) ∧ IsLogConcave (weylLength b w)
    (matherPolynomial b p w) ∧ IsUnimodal (weylLength b w) (matherPolynomial b p w)) := by sorry

/-- Explicit top Mather polynomial `6 + 18 x + 26 x^2 + 11 x^3 + 5 x^4 + x^5` of the smooth
five-dimensional odd quadric `OG(1, 7) = B_3 / P_1`, which is strictly positive and unimodal
but fails log-concavity at `j = 3` (`11^2 = 121 < 130 = 26 * 5`). -/
theorem typeB3_og17_top_matherPolynomial :
 ∃ (ι M N : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : AddCommGroup M) (_ : Module ℚ M)
  (_ : AddCommGroup N) (_ : Module ℚ N) (P : RootPairing ι ℚ M N) (_ : P.IsRootSystem)
  (_ : P.IsCrystallographic) (_ : P.IsReduced) (_ : P.IsIrreducible) (b : P.Base) (p : b.support)
  (wTop : P.weylGroup), Fintype.card b.support = 3 ∧ IsCominuscule b p ∧ IsMinCosetRep b p wTop ∧
  weylLength b wTop = 5 ∧ matherPolynomial b p wTop = 6 + 18 * Polynomial.X +
   26 * Polynomial.X ^ 2 + 11 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 4 + Polynomial.X ^ 5 ∧
  HasPositiveCoeffs 5 (matherPolynomial b p wTop) ∧ IsUnimodal 5 (matherPolynomial b p wTop) ∧
  ¬ IsLogConcave 5 (matherPolynomial b p wTop) := by sorry

/-- Mather polynomials for the minuscule even quadric `Q^{2 n - 2} = D_n / P_1` (`n >= 3`): there
are two distinct middle-dimensional Schubert classes of length `n - 1`; the top Schubert variety
is strictly positive and unimodal, is log-concave if and only if `n = 3`, and fails internal
log-concavity at the unique index `j = n` for all `n >= 4`; every Schubert variety of length
`l(w) < n` has binomial log-concave Mather polynomial. -/
theorem typeD_even_quadric_mather_classification (n : ℕ) (hn : 3 ≤ n) :
 ∃ (ι M N : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : AddCommGroup M) (_ : Module ℚ M)
  (_ : AddCommGroup N) (_ : Module ℚ N) (P : RootPairing ι ℚ M N) (_ : P.IsRootSystem)
  (_ : P.IsCrystallographic) (_ : P.IsReduced) (_ : P.IsIrreducible) (b : P.Base) (p : b.support),
  Fintype.card b.support = n ∧ Fintype.card ι = 2 * n * (n - 1) ∧ IsCominuscule b p ∧
  Nat.card {w : P.weylGroup // IsMinCosetRep b p w} = 2 * n ∧ (∃ wPos wNeg : P.weylGroup,
   wPos ≠ wNeg ∧ IsMinCosetRep b p wPos ∧ IsMinCosetRep b p wNeg ∧ weylLength b wPos = n - 1 ∧
   weylLength b wNeg = n - 1) ∧ (∃ wTop : P.weylGroup, IsMinCosetRep b p wTop ∧
   weylLength b wTop = 2 * n - 2 ∧ (∀ j : ℕ, j ≤ 2 * n - 2 → (matherPolynomial b p wTop).coeff j =
    (if j < n then 2 else 1) * quadricChernCoeff (2 * n) (2 * n - 2 - j)) ∧
   HasPositiveCoeffs (2 * n - 2) (matherPolynomial b p wTop) ∧ IsUnimodal (2 * n - 2)
    (matherPolynomial b p wTop) ∧ (IsLogConcave (2 * n - 2) (matherPolynomial b p wTop) ↔ n = 3) ∧
   (4 ≤ n → ∀ j : ℕ, 1 ≤ j → j + 1 ≤ 2 * n - 2 → ((matherPolynomial b p wTop).coeff j ^ 2 <
    (matherPolynomial b p wTop).coeff (j - 1) * (matherPolynomial b p wTop).coeff (j + 1) ↔
     j = n))) ∧ (∀ w : P.weylGroup, IsMinCosetRep b p w → weylLength b w < n →
   matherPolynomial b p w = ∑ j ∈ Finset.range (weylLength b w + 1), Polynomial.C
    (((weylLength b w + 1).choose (j + 1) : ℕ) : ℤ) * Polynomial.X ^ j ∧ HasPositiveCoeffs
    (weylLength b w) (matherPolynomial b p w) ∧ IsLogConcave (weylLength b w)
    (matherPolynomial b p w) ∧ IsUnimodal (weylLength b w) (matherPolynomial b p w)) := by sorry

end Arxiv200604842

end
