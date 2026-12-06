module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Uniform Gaussian Local Limit Theorem and Exact Asymptotic for OEIS A083567

Let `B(k)` denote the binary digit sum of `k : ℕ`. OEIS sequence `A083567` (Giuseppe Melfi, June
13, 2003) records the positive integers `k` with `2 B(k) = B(k ^ 2)` and counting function
`p(n) = #{1 ≤ k ≤ n : 2 B(k) = B(k ^ 2)}`. The entry conjectures `p(n) = (c + o(1)) n / log n`
with `c > 0`, while Melfi (2004, Section 5, Conjecture 3, p. 6) conjectured
`p(n) = (√(log 2 / (3 π)) + o(1)) n / √(log n)`. We refute the former and prove the latter:

1. Uniform exponential-sum decay `‖prefixExpSum m P θ₁ θ₂‖ ≤ C₀ / (1 + m θ₂ ^ 2) ^ 2` for
   `P < 2 ^ (m / 100)` and `θ₂ ∈ [-1 / 2, 1 / 2]` (`prefixExpSum_uniform_bound`).
2. Joint Gaussian moment convergence for `(B(k), B(k ^ 2))` (`joint_gaussian_moments_tendsto`).
3. Uniform Gaussian local limit theorem for `B(k ^ 2) - 2 B(k) = t` across all `t ∈ ℤ`
   (`shiftedCountFunc_uniform_local_limit`), Melfi's exact asymptotic (`countFunc_asymptotic`),
   initial values and global two-sided bounds for `n ≥ 21` (`countFunc_initial_and_global_bounds`),
   and `p(n) / (n / log n) → +∞` (`countFunc_div_n_div_log_tendsto_atTop_and_disproof`).
4. Linear-ratio phase dichotomy for `p B(k) = q B(k ^ 2) + t` (`linearCountFunc_phase_transition`)
   and `O(1 / (log n) ^ 2)` modular equidistribution (`modCountFunc_equidistribution`).
-/

@[expose] public section

namespace OeisA083567

/-! ## Public definitions -/

/-- Binary digit sum (Hamming weight) `B(k)` of a natural number `k`, defined as the sum of its
base-`2` digits. -/
def popcount (k : ℕ) : ℕ :=
  (Nat.digits 2 k).sum

/-- Counting function `p(n) = #{1 ≤ k ≤ n : 2 B(k) = B(k ^ 2)}` of OEIS sequence `A083567`. -/
def countFunc (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => 2 * popcount k = popcount (k ^ 2))).card

/-- Shifted counting function `p_t(n) = #{1 ≤ k ≤ n : B(k ^ 2) - 2 B(k) = t}` for `t ∈ ℤ`. -/
def shiftedCountFunc (t : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => (popcount (k ^ 2) : ℤ) - 2 * (popcount k : ℤ) = t)).card

/-- General linear counting function `#{1 ≤ k ≤ n : p B(k) = q B(k ^ 2) + t}` for integers
`p, q, t ∈ ℤ`. -/
def linearCountFunc (p q t : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter
    (fun k => p * (popcount k : ℤ) = q * (popcount (k ^ 2) : ℤ) + t)).card

/-- Residue-class counting function `#{1 ≤ k ≤ n : B(k ^ 2) - 2 B(k) ≡ a (mod d)}`. -/
def modCountFunc (d : ℕ) (a : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter
    (fun k => (popcount (k ^ 2) : ℤ) - 2 * (popcount k : ℤ) ≡ a [ZMOD (d : ℤ)])).card

/-- The asymptotic constant `G₂ = √(log 2 / (3 π))` governing the counting function of
`2 B(k) = B(k ^ 2)`. -/
noncomputable def melfiConst : ℝ :=
  Real.sqrt (Real.log 2 / (3 * Real.pi))

/-- Standard additive character `e(x) = exp(2 π i x)` on `ℝ`. -/
noncomputable def unitChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * x * Complex.I)

/-- Joint binary digital exponential sum
`2 ^ (-m) ∑_{k < 2 ^ m} e(θ₁ B(P 2 ^ m + k) + θ₂ B((P 2 ^ m + k) ^ 2))` over the binary prefix
block `[P 2 ^ m, (P + 1) 2 ^ m)`. -/
noncomputable def prefixExpSum (m P : ℕ) (θ₁ θ₂ : ℝ) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m),
    unitChar (θ₁ * (popcount (P * 2 ^ m + k) : ℝ) +
      θ₂ * (popcount ((P * 2 ^ m + k) ^ 2) : ℝ))

/-- Moments `μ_r` of the standard Gaussian law `N(0, 1)`, equal to `(r - 1)!!` for even `r` and `0`
for odd `r`. -/
def stdGaussianMoment : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | r + 2 => (r + 1) * stdGaussianMoment r

/-- Empirical normalized joint `(r, s)`-moment of `(B(k), B(k ^ 2))` over `k ∈ {1, ..., n}`,
centered by `((log₂ n) / 2, log₂ n)` and scaled by `(√(log₂ n) / 2, √(log₂ n) / √2)`. -/
noncomputable def normJointMoment (r s n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
    (((popcount k : ℝ) - Real.log (n : ℝ) / (2 * Real.log 2)) /
      (Real.sqrt (Real.log (n : ℝ) / Real.log 2) / 2)) ^ r *
    (((popcount (k ^ 2) : ℝ) - Real.log (n : ℝ) / Real.log 2) /
      (Real.sqrt (Real.log (n : ℝ) / Real.log 2) / Real.sqrt 2)) ^ s

/-! ## Binary digits, additive characters, digital DFT, Fejer smoothing, and Weyl bounds -/

section DigitsAndCharacters
open Filter MeasureTheory Real
open Set (Icc Ico Ioc Ioo Ici Ioi)
open Finset hiding Icc Ico Ioc Ioo Ici Ioi mem_univ
open intervalIntegral (integral_add_adjacent_intervals norm_integral_le_integral_norm
 integral_comp_add_right integral_comp_mul_add integral_comp_mul_left integral_comp_mul_right
 integral_comp_neg integral_eq_sub_of_hasDerivAt integral_finsetSum integral_mono_on
 integral_nonneg integral_ofReal integral_symm)
private lemma mll {α : Type*} [CommSemiring α] [PartialOrder α] [IsOrderedRing α] {a b c : α}
 (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha
private lemma mlr {α : Type*} [CommSemiring α] [PartialOrder α] [IsOrderedRing α] {a b c : α}
 (h : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a := mul_le_mul_of_nonneg_right h ha
private lemma dlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
 div_le_div_of_nonneg_right h hc
private lemma dll {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a / b ≤ a / c :=
 div_le_div_of_nonneg_left ha hc h
private lemma ppr {α : Type*} [MonoidWithZero α] [PartialOrder α] [ZeroLEOneClass α]
 [PosMulMono α] {a : α} (ha : 1 ≤ a) {m n : ℕ} (h : m ≤ n) : a ^ m ≤ a ^ n :=
 pow_le_pow_right₀ ha h
private lemma ppl {α : Type*} [MonoidWithZero α] [PartialOrder α] [PosMulMono α]
 [MulPosMono α] {a b : α} (ha : 0 ≤ a) (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n :=
 pow_le_pow_left₀ ha h n
private lemma npr {a m n : ℕ} (ha : 0 < a) (h : m ≤ n) : a ^ m ≤ a ^ n := Nat.pow_le_pow_right ha h
private lemma p2p (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n
private lemma p2n (n : ℕ) : (0 : ℝ) ≤ (2 : ℝ) ^ n := (p2p n).le
private lemma p2i (n : ℕ) : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := inv_nonneg.mpr (p2n n)
private lemma p2r {m n : ℕ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := ppr one_le_two h
private lemma n2r {m n : ℕ} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := npr zero_lt_two h
private lemma ncn (n : ℕ) : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
private lemma dvn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := div_nonneg ha hb
private lemma ivn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ a⁻¹ := inv_nonneg.mpr ha
private lemma iml {a b c : ℤ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
 Int.mul_le_mul_of_nonneg_left h hc
private lemma p2s {M q : ℕ} (hM : 1 ≤ M) (hq : q ≤ M) :
 ((2 : ℝ) ^ (M - 1))⁻¹ * (2 : ℝ) ^ (M - q) = 2 * ((2 : ℝ) ^ q)⁻¹ := by
 rw [inv_mul_eq_iff_eq_mul₀ (p2p _).ne', ← mul_assoc, eq_comm,
  mul_inv_eq_iff_eq_mul₀ (p2p q).ne', ← pow_add, ← pow_succ]
 congr 1; omega
private lemma p2d {a b : ℕ} (h : b ≤ a) :
 (2 : ℝ) ^ (a - b) * ((2 : ℝ) ^ a)⁻¹ = ((2 : ℝ) ^ b)⁻¹ := by
 rw [mul_inv_eq_iff_eq_mul₀ (p2p a).ne', eq_comm,
  inv_mul_eq_iff_eq_mul₀ (p2p b).ne', ← pow_add]; congr 1; omega
private lemma p2q {M q : ℕ} (hM : 1 ≤ M) (hq : q ≤ M) :
 ((2 : ℝ) ^ (M - 1))⁻¹ * (2 * (2 : ℝ) ^ (M - q)) = 4 * ((2 : ℝ) ^ q)⁻¹ := by
 have := p2s hM hq; linarith only [this]
private lemma mdc {a b c : ℝ} (hc : c ≠ 0) : c * (a / (b * c)) = a / b := by
 rw [← mul_div_assoc, mul_comm c a, mul_div_mul_right _ _ hc]
private lemma p3p : (0 : ℝ) < 3 * π ^ 2 := mul_pos (by norm_num) (pow_pos pi_pos 2)
private lemma ssn {ι N : Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N]
 {f : ι → N} {s t : Finset ι} (h : s ⊆ t) (hf : ∀ i ∈ t, i ∉ s → 0 ≤ f i) :
 ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i := sum_le_sum_of_subset_of_nonneg h hf
private lemma mfp {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
 (h : a ∈ s.filter p) : a ∈ s ∧ p a := mem_filter.mp h
private lemma mrp {n a : ℕ} (h : a ∈ range n) : a < n := mem_range.mp h
private lemma mrm {n a : ℕ} (h : a < n) : a ∈ range n := mem_range.mpr h
private abbrev gM := stdGaussianMoment
private noncomputable abbrev uC := unitChar
private abbrev pC := popcount
private noncomputable abbrev pE := prefixExpSum
private abbrev fI {α : Type*} [Preorder α] [LocallyFiniteOrder α] := @Finset.Icc α _ _
private abbrev fO {α : Type*} [Preorder α] [LocallyFiniteOrder α] := @Finset.Ico α _ _
private noncomputable abbrev cI := Complex.I
private noncomputable abbrev cE := Complex.exp
private lemma mfm {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
 (h : a ∈ s ∧ p a) : a ∈ s.filter p := mem_filter.mpr h
private lemma mpp {α β : Type*} {s : Finset α} {t : Finset β} {x : α × β}
 (h : x ∈ s ×ˢ t) : x.1 ∈ s ∧ x.2 ∈ t := mem_product.mp h
private lemma n1p {n : ℕ} : 1 ≤ 2 ^ n := Nat.one_le_two_pow
private lemma n2p (n : ℕ) : 0 < 2 ^ n := Nat.two_pow_pos n
private lemma ncp {n : ℕ} (h : 0 < n) : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h
private lemma nsc {n m : ℕ} (h : m ≤ n) : n - m + m = n := Nat.sub_add_cancel h
private lemma iai {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b c : ℝ}
 (h1 : IntervalIntegrable f volume a b) (h2 : IntervalIntegrable f volume b c) :
 (∫ x in a..b, f x) + ∫ x in b..c, f x = ∫ x in a..c, f x := integral_add_adjacent_intervals h1 h2
private lemma aon {a : ℝ} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private lemma aop {a : ℝ} (h : 0 < a) : |a| = a := abs_of_pos h
private lemma iva {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha h
private lemma sls {ι N : Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N]
 {f g : ι → N} {s : Finset ι} (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := sum_le_sum h
private lemma scg {α β : Type*} [AddCommMonoid β] {s₁ s₂ : Finset α} {f g : α → β} (h : s₁ = s₂)
 (h' : ∀ x ∈ s₂, f x = g x) : ∑ x ∈ s₁, f x = ∑ x ∈ s₂, g x := sum_congr h h'
private lemma cfl {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
 (s.filter p).card ≤ s.card := card_filter_le s p
private lemma sfn {α M : Type*} [AddCommMonoid M] (s : Finset α) (p : α → Prop) [DecidablePred p]
 (f : α → M) :
 (∑ x ∈ s.filter p, f x) + ∑ x ∈ s.filter (fun x => ¬ p x), f x = ∑ x ∈ s, f x :=
 sum_filter_add_sum_filter_not s p f
private lemma sno {ι N : Type*} [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N]
 {f : ι → N} {s : Finset ι} (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := sum_nonneg h
private lemma nsl {E : Type*} [SeminormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → E) :
 ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
private lemma mlo {a b : ℝ} (u : 0 ≤ a) (v : b ≤ 1) : a * b ≤ a := mul_le_of_le_one_right u v
private lemma mlt {a b c : ℝ} (h : b < c) (u : 0 < a) : a * b < a * c := mul_lt_mul_of_pos_left h u
private lemma dlo {a b : ℝ} (u : 0 < b) : a / b ≤ 1 ↔ a ≤ b := div_le_one u
private lemma yf : pC 0 = 0 := by simp [popcount]
private lemma y3 (k : ℕ) : pC k = pC (k / 2) + k % 2 := by
 rcases eq_or_ne k 0 with rfl | hk
 · simp [popcount]
 · unfold pC popcount
   rw [Nat.digits_eq_cons_digits_div (by omega) hk, List.sum_cons, add_comm]
private lemma wC (q b : ℕ) (hb : b < 2) :
 pC (2 * q + b) = pC q + b := by
 rw [y3]; have h1 : (2 * q + b) / 2 = q := by omega
 have h2 : (2 * q + b) % 2 = b := by omega
 rw [h1, h2]
private lemma zm (a q r : ℕ) (hr : r < 2 ^ a) :
 pC (q * 2 ^ a + r) = pC q + pC r := by
 induction a generalizing q r with
 | zero =>
  have h2 : r = 0 := by omega
  subst h2; simp [yf]
 | succ a ih =>
  have h0 : r / 2 < 2 ^ a := by rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hr
  have h1 : q * 2 ^ (a + 1) + r = 2 * (q * 2 ^ a + r / 2) + r % 2 := by
   have : q * 2 ^ (a + 1) = 2 * (q * 2 ^ a) := by ring
   omega
  rw [h1, wC _ _ (Nat.mod_lt r (by omega)), ih q (r / 2) h0, y3 r, add_assoc]
private lemma yg (n a : ℕ) :
 pC n = pC (n / 2 ^ a) + pC (n % 2 ^ a) := by
 have h : n = (n / 2 ^ a) * 2 ^ a + n % 2 ^ a := by have := Nat.div_add_mod n (2 ^ a); linarith
 conv_lhs => rw [h]
 exact zm a (n / 2 ^ a) (n % 2 ^ a) (Nat.mod_lt n (n2p _))
private lemma yZ (m n : ℕ) (hn : n < 2 ^ m) :
 pC n = ∑ j ∈ range m, (n / 2 ^ j) % 2 := by
 induction m generalizing n with
 | zero =>
  have h1 : n = 0 := by omega
  subst h1; simp [yf]
 | succ m ih =>
  have h0 : n / 2 < 2 ^ m := by rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hn
  rw [sum_range_succ', pow_zero, Nat.div_one, y3 n, ih (n / 2) h0]; congr 1
  refine scg rfl fun j _ => ?_
  rw [pow_succ', Nat.div_div_eq_div_mul]
private lemma yl (m n : ℕ) (hn : n < 2 ^ m) : pC n ≤ m := by
 rw [yZ m n hn]; refine (show _ ≤ ∑ _j ∈ range m, 1 from sls fun j _ => by omega).trans_eq ?_
 simp
private lemma yt (a μ n : ℕ) :
 pC n = pC (n / 2 ^ (a + μ)) + pC ((n / 2 ^ a) % 2 ^ μ) + pC (n % 2 ^ a) := by
 rw [yg n a, yg (n / 2 ^ a) μ, Nat.div_div_eq_div_mul, ← pow_add, add_assoc]
private noncomputable def zl (j n : ℕ) : ℝ := 2 * (((n / 2 ^ j) % 2 : ℕ) : ℝ) - 1
private lemma ym (j n : ℕ) : zl j n = -1 ∨ zl j n = 1 := by
 unfold zl
 have h : (n / 2 ^ j) % 2 = 0 ∨ (n / 2 ^ j) % 2 = 1 := by omega
 rcases h with h0 | h1
 · left; simp [h0]
 · right; simp [h1]; norm_num
private lemma vb (j n : ℕ) : |zl j n| = 1 := by rcases ym j n with h | h <;> simp [h]
private lemma va (j n : ℕ) : zl j n ^ 2 = 1 := by rcases ym j n with h | h <;> simp [h]
private lemma wD (m n : ℕ) (hn : n < 2 ^ m) :
 (pC n : ℝ) - (m : ℝ) / 2 = (1 / 2 : ℝ) * ∑ j ∈ range m, zl j n := by
 rw [yZ m n hn, Nat.cast_sum]
 have h : ∑ j ∈ range m, zl j n = 2 * (∑ j ∈ range m, (((n / 2 ^ j) % 2 : ℕ) : ℝ)) - (m : ℝ) := by
  simp [zl, sum_sub_distrib, ← mul_sum]
 linarith
private lemma zN (m M n : ℕ) (S : Finset ℕ)
 (hS : S ⊆ range M) (hm : m ≤ M) (hn : n < 2 ^ M) :
 |(pC n : ℝ) - (m : ℝ) / 2 - (1 / 2 : ℝ) * ∑ j ∈ S, zl j n| ≤
  ((M - S.card : ℕ) : ℝ) / 2 + ((M - m : ℕ) : ℝ) / 2 := by
 have h5 := wD M n hn
 have h3 : ∑ j ∈ range M, zl j n - ∑ j ∈ S, zl j n =
  ∑ j ∈ range M \ S, zl j n := by linarith [sum_sdiff hS (f := fun j => zl j n)]
 have h2 : (pC n : ℝ) - (m : ℝ) / 2 - (1 / 2 : ℝ) * ∑ j ∈ S, zl j n =
  (1 / 2 : ℝ) * (∑ j ∈ range M \ S, zl j n) + ((M : ℝ) - (m : ℝ)) / 2 := by
  linarith
 rw [h2, Nat.cast_sub hm]
 have h1 : (range M \ S).card = M - S.card := by rw [card_sdiff_of_subset hS, card_range]
 have h4 : |∑ j ∈ range M \ S, zl j n| ≤ ((M - S.card : ℕ) : ℝ) := by
  refine (show _ ≤ ∑ j ∈ range M \ S, |zl j n| from abs_sum_le_sum_abs _ _).trans_eq ?_
  refine (show _ = ((range M \ S).card : ℝ) by simp [vb]).trans ?_
  rw [h1]
 have h0 : (0 : ℝ) ≤ ((M : ℝ) - (m : ℝ)) / 2 := by
  have : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm; linarith
 refine (abs_add_le _ _).trans ?_
 refine (show _ = (1 / 2 : ℝ) * |∑ j ∈ range M \ S, zl j n| + ((M : ℝ) - (m : ℝ)) / 2 by
  rw [abs_mul, aon (by norm_num), aon h0]).trans_le ?_
 linarith
private def zH (M n : ℕ) : Finset ℕ := (range M).filter (fun m => (n / 2 ^ m) % 2 = 1)
private def z8 (n m : ℕ) : ℕ := 2 * (n / 2 ^ (m + 1))
private lemma y9 (M n : ℕ) (hn : n < 2 ^ M) {E : Type*} [AddCommMonoid E]
 (f : ℕ → E) :
 ∑ k ∈ range n, f k = ∑ m ∈ zH M n, ∑ k ∈ range (2 ^ m), f (z8 n m * 2 ^ m + k) := by
 induction M generalizing n f with
 | zero =>
  have hj : n = 0 := by omega
  subst hj; simp [zH]
 | succ M ih =>
  have h3 : zH (M + 1) n = if (n / 2 ^ M) % 2 = 1 then insert M (zH M n) else zH M n := by
   ext m; simp only [zH, mem_filter, mem_range]
   split_ifs with h
   · simp only [mem_insert, mem_filter, mem_range]
     constructor
     · rintro ⟨hm, hb⟩
       rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | h9
       · exact Or.inl rfl
       · exact Or.inr ⟨h9, hb⟩
     · rintro (rfl | ⟨h9, hb⟩)
       · exact ⟨Nat.lt_succ_self _, h⟩
       · exact ⟨Nat.lt_succ_of_lt h9, hb⟩
   · simp only [mem_filter, mem_range]
     constructor
     · rintro ⟨hm, hb⟩
       refine ⟨?_, hb⟩
       rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | h9
       · exact absurd hb h
       · exact h9
     · rintro ⟨h9, hb⟩
       exact ⟨Nat.lt_succ_of_lt h9, hb⟩
  rw [h3]
  have hq : n / 2 ^ M < 2 :=
   (Nat.div_lt_iff_lt_mul (n2p _)).mpr (by rw [mul_comm, ← pow_succ]; exact hn)
  by_cases hb : (n / 2 ^ M) % 2 = 1
  · rw [if_pos hb]
    have h0 : M ∉ zH M n := by simp [zH]
    rw [sum_insert h0]
    have hh : n / 2 ^ M = 1 := by generalize n / 2 ^ M = qM at hq hb ⊢; omega
    have hf : z8 n M = 0 := by unfold z8; rw [Nat.div_eq_of_lt hn]
    have h2 : n = 2 ^ M + n % 2 ^ M := by
     have := Nat.div_add_mod n (2 ^ M); rw [hh] at this; linarith
    have h4 : zH M (n % 2 ^ M) = zH M n := by
     ext m; simp only [zH, mem_filter, mem_range, and_congr_right_iff]; intro hm
     have ha : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hm)]
     have he : (n % 2 ^ M) / 2 ^ m = (n / 2 ^ m) % 2 ^ (M - m) := by
      conv_lhs => rw [ha]
      rw [Nat.mod_mul_right_div_self]
     rw [he]; have h8 : 1 ≤ M - m := by omega
     have h7 : 2 ∣ 2 ^ (M - m) := dvd_pow_self 2 (by omega); rw [Nat.mod_mod_of_dvd _ h7]
    have h5 : ∀ m ∈ zH M n, z8 (n % 2 ^ M) m * 2 ^ m = z8 n m * 2 ^ m - 2 ^ M := by
     intro m hm; have h9 : m < M := (mfp hm).1 |> mrp; unfold z8
     have ha : 2 ^ M = 2 ^ (m + 1) * 2 ^ (M - (m + 1)) := by rw [← pow_add, Nat.add_sub_of_le h9]
     have he : (n % 2 ^ M) / 2 ^ (m + 1) = n / 2 ^ (m + 1) - 2 ^ (M - (m + 1)) := by
      have : n = 2 ^ (m + 1) * 2 ^ (M - (m + 1)) + n % 2 ^ M := by rw [← ha]; exact h2
      have h1 : n / 2 ^ (m + 1) = 2 ^ (M - (m + 1)) + (n % 2 ^ M) / 2 ^ (m + 1) := by
       conv_lhs => rw [this]
       have h6 : 0 < 2 ^ (m + 1) := n2p _; rw [add_comm, Nat.add_mul_div_left _ _ h6, add_comm]
      exact eq_tsub_of_add_eq (by rw [add_comm]; exact h1.symm)
     rw [he, Nat.mul_sub_left_distrib, Nat.sub_mul]; congr 1
     refine (show _ = 2 ^ (1 + (M - (m + 1)) + m) by
      rw [pow_add, pow_add, pow_one]).trans ?_
     congr 1; omega
    have hg : ∀ m ∈ zH M n, 2 ^ M ≤ z8 n m * 2 ^ m := by
     intro m hm; have h9 : m < M := (mfp hm).1 |> mrp; unfold z8
     have h1 : 2 ^ (M - (m + 1)) ≤ n / 2 ^ (m + 1) := by
      rw [Nat.le_div_iff_mul_le (n2p _), mul_comm, ← pow_add, Nat.add_sub_of_le h9]; omega
     refine (show _ = 2 * 2 ^ (M - (m + 1)) * 2 ^ m by
      rw [show 2 * 2 ^ (M - (m + 1)) * 2 ^ m = 2 ^ (m + 1) * 2 ^ (M - (m + 1)) by ring, ← pow_add,
       show m + 1 + (M - (m + 1)) = M by omega]).trans_le ?_
     gcongr
    conv_lhs => rw [h2, sum_range_add]
    rw [hf, zero_mul, add_comm (∑ k ∈ range (2 ^ M), _)]; simp only [zero_add]; rw [add_comm]
    congr 1
    rw [ih (n % 2 ^ M) (Nat.mod_lt n (n2p M)) (fun k => f (2 ^ M + k)), h4]
    refine scg rfl fun m hm => scg rfl fun k _ => ?_
    congr 1
    rw [h5 m hm]; have := hg m hm; omega
  · rw [if_neg hb]
    have hk : n / 2 ^ M = 0 := by generalize n / 2 ^ M = qM at hq hb ⊢; omega
    have h9 : n < 2 ^ M := by
     by_contra h
     push Not at h
     have : 1 ≤ n / 2 ^ M := Nat.div_pos h (n2p _); omega
    exact ih n h9 f
private lemma yx (M n : ℕ) (hn : n < 2 ^ M) :
 ∑ m ∈ zH M n, 2 ^ m = n := by
 have h := y9 M n hn (fun _ => (1 : ℕ)); simpa using h.symm
private lemma zW : uC 0 = 1 := by simp [unitChar]
private lemma zc (x y : ℝ) : uC (x + y) = uC x * uC y := by
 unfold uC unitChar; rw [← Complex.exp_add]; congr 1
 push_cast; ring
private lemma zT (x : ℝ) : uC (-x) = star (uC x) := by
 unfold uC unitChar; change cE _ = (starRingEnd ℂ) (cE _); rw [← Complex.exp_conj]; congr 1
 simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
private lemma wm (x y : ℝ) : uC (x - y) = uC x * star (uC y) := by rw [sub_eq_add_neg, zc, zT]
private lemma z5 (x : ℝ) : ‖uC x‖ = 1 := by
 unfold uC unitChar
 have h : 2 * (π : ℂ) * (x : ℂ) * cI = ((2 * π * x : ℝ) : ℂ) * cI := by push_cast; ring
 rw [h]; exact Complex.norm_exp_ofReal_mul_I _
private lemma wn (z : ℤ) : uC (z : ℝ) = 1 := by
 unfold uC unitChar
 have h : 2 * (π : ℂ) * ((z : ℝ) : ℂ) * cI = (z : ℂ) * (2 * π * cI) := by push_cast; ring
 rw [h]; exact Complex.exp_int_mul_two_pi_mul_I z
private lemma zw (x : ℝ) (z : ℤ) : uC (x + (z : ℝ)) = uC x := by rw [zc, wn, mul_one]
private lemma zO (n : ℕ) (x : ℝ) : uC ((n : ℝ) * x) = uC x ^ n := by
 unfold uC unitChar; rw [← Complex.exp_nat_mul]; congr 1
 push_cast; ring
private lemma z7 : Continuous uC := by
 unfold uC unitChar
 fun_prop
private lemma yo (k : ℤ) :
 ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), uC ((k : ℝ) * x) = if k = 0 then 1 else 0 := by
 by_cases hk : k = 0
 · subst hk
   simp [zW]
   norm_num
 · rw [if_neg hk]
   set c : ℂ := 2 * π * (k : ℝ) * cI
   have hc : c ≠ 0 := by simp [c, pi_ne_zero, hk, Complex.I_ne_zero]
   have h0 : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
    HasDerivAt (fun t : ℝ => c⁻¹ * uC ((k : ℝ) * t))
     (uC ((k : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
     simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ => cE (c * (t : ℂ)))
     (cE (c * (x : ℂ)) * c) x := h1.cexp
    have h3 := h2.const_mul c⁻¹
    have h8 : (fun t : ℝ => c⁻¹ * cE (c * (t : ℂ))) = (fun t : ℝ => c⁻¹ * uC ((k : ℝ) * t)) := by
     ext t; unfold uC unitChar; congr 2; simp [c]; ring
    rw [h8] at h3
    have h5 : cE (c * (x : ℂ)) = uC ((k : ℝ) * x) := by unfold uC unitChar; congr 1; simp [c]; ring
    have h6 : c⁻¹ * (cE (c * (x : ℂ)) * c) = uC ((k : ℝ) * x) := by
     rw [h5, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rwa [h6] at h3
   have h7 : IntervalIntegrable (fun x : ℝ => uC ((k : ℝ) * x)) volume
    (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := (z7.comp (by fun_prop)).intervalIntegrable _ _
   rw [integral_eq_sub_of_hasDerivAt h0 h7, ← mul_sub]
   have h4 : uC ((k : ℝ) * (1 / 2 : ℝ)) = uC ((k : ℝ) * (-(1 / 2 : ℝ))) := by
    have : (k : ℝ) * (1 / 2 : ℝ) = (k : ℝ) * (-(1 / 2 : ℝ)) + (k : ℝ) := by ring
    rw [this, zw]
   rw [h4, sub_self, mul_zero]
private lemma wb (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
 ((d : ℂ)⁻¹) * (∑ j ∈ range d, uC ((m : ℝ) * (j : ℝ) / (d : ℝ))) =
  if (d : ℤ) ∣ m then 1 else 0 := by
 have hb : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
 by_cases h5 : (d : ℤ) ∣ m
 · rw [if_pos h5]
   rcases h5 with ⟨q, rfl⟩
   have h0 : ∀ j ∈ range d, uC ((((d : ℤ) * q : ℤ) : ℝ) * (j : ℝ) / (d : ℝ)) = 1 := by
    intro j _; have h6 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (((d : ℤ) * q : ℤ) : ℝ) * (j : ℝ) / (d : ℝ) = ((q * (j : ℤ) : ℤ) : ℝ) := by
     push_cast; field_simp
    rw [this, wn]
   rw [sum_congr rfl h0, sum_const, card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hb]
 · rw [if_neg h5]
   set ζ : ℂ := uC ((m : ℝ) / (d : ℝ))
   have hζ : ζ ≠ 1 := by
    intro h1; unfold ζ uC unitChar at h1
    have h2 : 2 * (π : ℂ) * (((m : ℝ) / (d : ℝ) : ℝ) : ℂ) * cI =
     (((m : ℝ) / (d : ℝ) : ℝ) : ℂ) * (2 * π * cI) := by push_cast; ring
    rw [h2, Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨q, hq⟩
    have h7 : (2 : ℂ) * π * cI ≠ 0 := by simp [pi_ne_zero, Complex.I_ne_zero]
    have h9 := mul_right_cancel₀ h7 hq
    have h8 : (m : ℝ) / (d : ℝ) = (q : ℝ) := by exact_mod_cast h9
    have h6 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm : (m : ℝ) = (q : ℝ) * (d : ℝ) := (div_eq_iff h6).mp h8
    have ha : m = (d : ℤ) * q := by
     have : (m : ℝ) = (((d : ℤ) * q : ℤ) : ℝ) := by push_cast; linarith
     exact_mod_cast this
    exact h5 ⟨q, ha⟩
   have h3 : ∑ j ∈ range d, uC ((m : ℝ) * (j : ℝ) / (d : ℝ)) = ∑ j ∈ range d, ζ ^ j := by
    refine scg rfl fun j _ => ?_
    rw [← zO]; congr 1; ring
   rw [h3, geom_sum_eq hζ]
   have h4 : ζ ^ d = 1 := by
    rw [← zO]; have h6 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (d : ℝ) * ((m : ℝ) / (d : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ (ncp (by omega)).ne'
    rw [this, wn]
   simp [h4]
private noncomputable def z0 (x : ℝ) : ℝ := |x - (round x : ℝ)|
private lemma ze (x : ℝ) (z : ℤ) : z0 x ≤ |x - (z : ℝ)| := by
 unfold z0; have h1 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
 by_cases hz : z = round x
 · subst hz; exact le_rfl
 · have h0 : (1 : ℝ) ≤ |(round x : ℝ) - (z : ℝ)| := by
    have : (1 : ℤ) ≤ |round x - z| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hz))
    exact_mod_cast this
   have : |(round x : ℝ) - (z : ℝ)| ≤ |x - (round x : ℝ)| + |x - (z : ℝ)| := by
    have h2 : (round x : ℝ) - (z : ℝ) = (x - (z : ℝ)) - (x - (round x : ℝ)) := by ring
    rw [h2]
    refine (show _ ≤ |x - (z : ℝ)| + |x - (round x : ℝ)| from abs_sub _ _).trans_eq ?_
    exact add_comm _ _
   linarith
private lemma zp (x : ℝ) (hx : |x| ≤ 1 / 2) : z0 x = |x| := by
 apply le_antisymm
 · simpa using ze x 0
 · unfold z0
   by_cases hr : round x = 0
   · simp [hr]
   · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have : (1 : ℤ) ≤ |round x| := Int.one_le_abs hr; exact_mod_cast this
     have h2 : |(round x : ℝ)| ≤ |x| + |x - (round x : ℝ)| := by
      have : (round x : ℝ) = x - (x - (round x : ℝ)) := by ring
      conv_lhs => rw [this]
      exact abs_sub _ _
     linarith
private lemma zE (x : ℝ) (z : ℤ) : z0 (x + (z : ℝ)) = z0 x := by
 apply le_antisymm
 · have := ze (x + (z : ℝ)) (round x + z)
   have h0 : x + (z : ℝ) - ((round x + z : ℤ) : ℝ) = x - (round x : ℝ) := by push_cast; ring
   rwa [h0] at this
 · have := ze x (round (x + (z : ℝ)) - z)
   have h0 : x - ((round (x + (z : ℝ)) - z : ℤ) : ℝ) =
    x + (z : ℝ) - (round (x + (z : ℝ)) : ℝ) := by push_cast; ring
   rwa [h0] at this
private lemma wE (x : ℝ) : z0 (-x) = z0 x := by
 apply le_antisymm
 · have := ze (-x) (-round x)
   rw [Int.cast_neg, show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg] at this
   exact this
 · have := ze x (-round (-x))
   rw [Int.cast_neg, show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg] at this
   exact this
private lemma wF (x y : ℝ) : z0 (x + y) ≤ z0 x + z0 y := by
 refine (ze (x + y) (round x + round y)).trans ?_
 refine (show _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| by
  congr 1; push_cast; ring).trans_le ?_
 exact abs_add_le _ _
private lemma v6 (x y : ℝ) : z0 (x - y) ≤ z0 x + z0 y := by
 rw [sub_eq_add_neg, ← wE y]; exact wF x (-y)
private lemma w0 (u : ℝ) (h6 : 0 ≤ u) (h5 : u ≤ 1 / 2) :
 2 * u ≤ sin (π * u) := by
 have h2 := strictConcaveOn_sin_Icc.concaveOn; have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
 have h1 : π / 2 ∈ Icc 0 π := ⟨dvn pi_pos.le zero_le_two, by linarith [pi_pos]⟩
 have ha : 0 ≤ 1 - 2 * u := by linarith
 have hb : 0 ≤ 2 * u := by linarith
 have h3 : (1 - 2 * u) + 2 * u = 1 := by ring
 have := h2.2 h0 h1 ha hb h3
 simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_two, mul_one] at this
 have h4 : 2 * u * (π / 2) = π * u := by ring
 rwa [h4] at this
private lemma yp (u : ℝ) (hu : |u| ≤ 1 / 2) :
 2 * |u| ≤ |sin (π * u)| := by
 rcases le_total 0 u with h | h
 · rw [aon h] at hu ⊢
   have hs := w0 u h hu; exact hs.trans (le_abs_self _)
 · have hn : 0 ≤ -u := by linarith
   have h0 : |u| = -u := abs_of_nonpos h; rw [h0] at hu ⊢; have hs := w0 (-u) hn hu
   have : |sin (π * (-u))| = |sin (π * u)| := by rw [mul_neg, sin_neg, abs_neg]
   rw [← this]; exact hs.trans (le_abs_self _)
private lemma w5 (x : ℝ) :
 ‖uC x - 1‖ = 2 * |sin (π * x)| := by
 have h0 : uC x - 1 = uC (x / 2) * (uC (x / 2) - uC (-(x / 2))) := by
  rw [mul_sub, ← zc, ← zc]; simp [add_halves, zW]
 have h4 : uC (x / 2) - uC (-(x / 2)) = 2 * cI * (sin (π * x) : ℂ) := by
  unfold uC unitChar; rw [Complex.ofReal_sin, Complex.sin]
  have h1 : 2 * (π : ℂ) * ((x / 2 : ℝ) : ℂ) * cI = ((π * x : ℝ) : ℂ) * cI := by push_cast; ring
  have h2 : 2 * (π : ℂ) * ((-(x / 2) : ℝ) : ℂ) * cI = -((π * x : ℝ) : ℂ) * cI := by push_cast; ring
  have h3 : (((π * x : ℝ) : ℂ)) = (π : ℂ) * (x : ℂ) := by push_cast; rfl
  rw [h1, h2, h3]; have h5 : (cI : ℂ) * cI = -1 := Complex.I_mul_I; field_simp [Complex.I_ne_zero]
  linear_combination (cE ((π : ℂ) * (x : ℂ) * cI) - cE (-((π : ℂ) * (x : ℂ) * cI))) * h5
 rw [h0, h4, norm_mul, z5, one_mul, norm_mul, norm_mul,
  Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs]
private lemma zF (x : ℝ) :
 4 * z0 x ≤ ‖uC x - 1‖ := by
 set u := x - (round x : ℝ); have hx : x = u + (round x : ℝ) := by simp [u]
 rw [hx, zw, w5]; have hu : |u| ≤ 1 / 2 := abs_sub_round x; have hs := yp u hu
 have hd : 4 * z0 x = 4 * |u| := by unfold z0; rfl
 rw [← hx]; linarith [hs, hd]
private lemma wJ (N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
 ‖((N : ℂ)⁻¹) * ∑ k ∈ range N, uC (α * (k : ℝ))‖ ≤ 1 ∧ (0 < z0 α →
  ‖((N : ℂ)⁻¹) * ∑ k ∈ range N, uC (α * (k : ℝ))‖ ≤ (2 * (N : ℝ) * z0 α)⁻¹) := by
 have h0 : (0 : ℝ) < (N : ℝ) := ncp (by omega); constructor
 · rw [norm_mul, norm_inv, Complex.norm_natCast]
   refine (show _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ range N, ‖uC (α * (k : ℝ))‖ by
    gcongr; exact nsl _ _).trans_eq ?_
   simp [z5, inv_mul_cancel₀ h0.ne']
 · intro hd
   have h2 : 4 * z0 α ≤ ‖uC α - 1‖ := zF α
   have h6 : uC α ≠ 1 := by intro h1; rw [h1, sub_self, norm_zero] at h2; linarith
   have h3 : ∑ k ∈ range N, uC (α * (k : ℝ)) = ∑ k ∈ range N, uC α ^ k := by
    refine scg rfl fun k _ => ?_
    rw [mul_comm, zO]
   rw [h3, geom_sum_eq h6, norm_mul, norm_div, norm_inv, Complex.norm_natCast]
   have h5 : ‖uC α ^ N - 1‖ ≤ 2 := by
    refine (show _ ≤ ‖uC α ^ N‖ + ‖(1 : ℂ)‖ from norm_sub_le _ _).trans_eq ?_
    rw [norm_pow, z5, one_pow, norm_one]; norm_num
   have h4 : 0 < 4 * z0 α := mul_pos four_pos hd
   refine (show _ ≤ (N : ℝ)⁻¹ * (2 / (4 * z0 α)) by gcongr).trans_eq ?_
   field_simp; ring
private lemma wc (x : ℝ) :
 cos (π * x) ^ 2 ≤ rexp (-(4 * z0 x ^ 2)) := by
 set u := x - (round x : ℝ)
 have h0 : cos (π * x) ^ 2 = cos (π * u) ^ 2 := by
  have ht : π * x = π * u + (round x : ℝ) * π := by simp [u]; ring
  rw [ht, Real.cos_add_int_mul_pi]
  have h1 : ((-1 : ℝ) ^ round x) ^ 2 = 1 := by
   rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  rw [mul_pow, h1, one_mul]
 rw [h0]; have hs := yp u (abs_sub_round x)
 have h2 : 4 * z0 x ^ 2 ≤ sin (π * u) ^ 2 := by
  have : (2 * |u|) ^ 2 ≤ |sin (π * u)| ^ 2 := ppl (mul_nonneg zero_le_two (abs_nonneg u)) hs 2
  rw [sq_abs] at this; change 4 * |u| ^ 2 ≤ _; linarith [sq_abs u]
 refine (show _ = 1 - sin (π * u) ^ 2 by linarith [Real.sin_sq_add_cos_sq (π * u)]).trans_le ?_
 refine (show _ ≤ 1 - 4 * z0 x ^ 2 by linarith).trans ?_
 linarith [add_one_le_exp (-(4 * z0 x ^ 2))]
private lemma yM (θ α : ℝ) (hθ : θ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) :
 cos (π * (θ - α)) ^ 2 * cos (π * (θ - 2 * α)) ^ 2 ≤ rexp (-(4 / 9 : ℝ) * θ ^ 2) := by
 have hθabs : |θ| ≤ 1 / 2 := abs_le.mpr hθ; have hdθ : z0 θ = |θ| := zp θ hθabs
 have h0 : |θ| ≤ 2 * z0 (θ - α) + z0 (θ - 2 * α) := by
  have h3 : θ = ((θ - α) + (θ - α)) - (θ - 2 * α) := by ring
  refine (show _ = z0 θ from hdθ.symm).trans_le ?_
  refine (show _ = z0 (((θ - α) + (θ - α)) - (θ - 2 * α)) by rw [← h3]).trans_le ?_
  refine (show _ ≤ z0 ((θ - α) + (θ - α)) + z0 (θ - 2 * α) from v6 _ _).trans ?_
  refine (show _ ≤ z0 (θ - α) + z0 (θ - α) + z0 (θ - 2 * α) by
   linarith [wF (θ - α) (θ - α)]).trans_eq ?_
  ring
 have h2 : (1 / 9 : ℝ) * θ ^ 2 ≤ z0 (θ - α) ^ 2 + z0 (θ - 2 * α) ^ 2 := by
  have h1 : θ ^ 2 ≤ (2 * z0 (θ - α) + z0 (θ - 2 * α)) ^ 2 := by
   rw [← sq_abs θ]; exact ppl (abs_nonneg θ) h0 2
  have heq : (2 * z0 (θ - α) + z0 (θ - 2 * α)) ^ 2 =
   5 * (z0 (θ - α) ^ 2 + z0 (θ - 2 * α) ^ 2) - (z0 (θ - α) - 2 * z0 (θ - 2 * α)) ^ 2 := by ring
  linarith [sq_nonneg (z0 (θ - α) - 2 * z0 (θ - 2 * α)), sq_nonneg θ]
 refine (mul_le_mul (wc _) (wc _) (sq_nonneg _) (exp_nonneg _)).trans ?_
 refine (show _ = rexp (-(4 * (z0 (θ - α) ^ 2 + z0 (θ - 2 * α) ^ 2))) by
  rw [← exp_add]; congr 1; ring).trans_le ?_
 apply exp_le_exp.mpr; linarith
private noncomputable def zC (θ : ℝ) (n : ℕ) : ℂ := uC (θ * (pC n : ℝ))
private noncomputable def z9 (μ : ℕ) (θ : ℝ) (h : ℕ) : ℂ := ((2 : ℂ) ^ μ)⁻¹ * ∑ n ∈ range (2 ^ μ),
 zC θ n * uC (-((h : ℝ) * (n : ℝ) / (2 : ℝ) ^ μ))
private lemma wR (μ : ℕ) (θ : ℝ) (n : ℕ) :
 zC θ (n % 2 ^ μ) = ∑ h ∈ range (2 ^ μ), z9 μ θ h * uC ((h : ℝ) * (n : ℝ) / (2 : ℝ) ^ μ) := by
 unfold z9; simp_rw [mul_assoc, sum_mul]; rw [← mul_sum, sum_comm]
 have h0 : ∀ m ∈ range (2 ^ μ), ∑ h ∈ range (2 ^ μ),
  zC θ m * (uC (-((h : ℝ) * (m : ℝ) / (2 : ℝ) ^ μ)) * uC ((h : ℝ) * (n : ℝ) / (2 : ℝ) ^ μ)) =
  zC θ m * if ((2 ^ μ : ℕ) : ℤ) ∣ ((n : ℤ) - (m : ℤ)) then ((2 : ℂ) ^ μ) else 0 := by
  intro m _; rw [← mul_sum]; congr 1
  have h1 : ∑ h ∈ range (2 ^ μ), uC (-((h : ℝ) * (m : ℝ) / (2 : ℝ) ^ μ)) *
   uC ((h : ℝ) * (n : ℝ) / (2 : ℝ) ^ μ) =
   ∑ h ∈ range (2 ^ μ), uC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (h : ℝ) / ((2 ^ μ : ℕ) : ℝ)) := by
   refine scg rfl fun h _ => ?_
   rw [← zc]; congr 1
   push_cast; ring
  rw [h1]; have h4 := wb (2 ^ μ) (n1p) ((n : ℤ) - (m : ℤ))
  have ha : ((2 ^ μ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n2p μ).ne'
  have h5 : ∑ r ∈ range (2 ^ μ), uC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * (r : ℝ) / ((2 ^ μ : ℕ) : ℝ)) =
   ((2 ^ μ : ℕ) : ℂ) * (if ((2 ^ μ : ℕ) : ℤ) ∣ (n : ℤ) - (m : ℤ) then 1 else 0) := by
   rw [← h4, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [h5]
  split_ifs <;> simp
 have h2 : ∀ m ∈ range (2 ^ μ),
  zC θ m * (if ((2 ^ μ : ℕ) : ℤ) ∣ ((n : ℤ) - (m : ℤ)) then (2 : ℂ) ^ μ else 0) =
  if m = n % 2 ^ μ then zC θ (n % 2 ^ μ) * (2 : ℂ) ^ μ else 0 := by
  intro m hm; have h6 : m < 2 ^ μ := mrp hm
  by_cases h9 : m = n % 2 ^ μ
  · subst h9
    have h7 : ((2 ^ μ : ℕ) : ℤ) ∣ ((n : ℤ) - ((n % 2 ^ μ : ℕ) : ℤ)) :=
     ⟨((n / 2 ^ μ : ℕ) : ℤ), by have := Nat.div_add_mod n (2 ^ μ); omega⟩
    rw [if_pos h7, if_pos rfl]
  · have h3 : ¬ ((2 ^ μ : ℕ) : ℤ) ∣ ((n : ℤ) - (m : ℤ)) := by
     rintro ⟨q, hq⟩
     have hz : (m : ℤ) % ((2 ^ μ : ℕ) : ℤ) = (n : ℤ) % ((2 ^ μ : ℕ) : ℤ) := by
      rw [show (n : ℤ) = (m : ℤ) + ((2 ^ μ : ℕ) : ℤ) * q by linarith, Int.add_mul_emod_self_left]
     have : m % 2 ^ μ = n % 2 ^ μ := by exact_mod_cast hz
     rw [Nat.mod_eq_of_lt h6] at this; exact h9 this
    rw [if_neg h3, if_neg h9, mul_zero]
 symm; simp_rw [mul_assoc]; rw [sum_congr rfl h0, sum_congr rfl h2]
 have h8 : n % 2 ^ μ ∈ range (2 ^ μ) := mrm (Nat.mod_lt _ (n2p _))
 simp only [sum_ite_eq', h8, ↓reduceIte]; have ha : (2 : ℂ) ^ μ ≠ 0 := pow_ne_zero μ two_ne_zero
 rw [← mul_assoc, mul_comm ((2 : ℂ) ^ μ)⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one]
private lemma ys (μ : ℕ) (θ : ℝ) :
 ∑ h ∈ range (2 ^ μ), ‖z9 μ θ h‖ ^ 2 = 1 := by
 have hc : (((∑ h ∈ range (2 ^ μ), ‖z9 μ θ h‖ ^ 2) : ℝ) : ℂ) = 1 := by
  push_cast
  have h0 : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z => by
   rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp_rw [h0]
  have h3 : ∀ h : ℕ, z9 μ θ h * star (z9 μ θ h) = ∑ m ∈ range (2 ^ μ), ((2 : ℂ) ^ μ)⁻¹ *
   ((z9 μ θ h * uC ((h : ℝ) * (m : ℝ) / (2 : ℝ) ^ μ)) * star (zC θ m)) := by
   intro h
   have hs : star (z9 μ θ h) = ((2 : ℂ) ^ μ)⁻¹ * ∑ m ∈ range (2 ^ μ),
    star (zC θ m) * uC ((h : ℝ) * (m : ℝ) / (2 : ℝ) ^ μ) := by
    unfold z9
    have h1 : ∀ m : ℕ, star (zC θ m * uC (-((h : ℝ) * (m : ℝ) / (2 : ℝ) ^ μ))) =
     star (zC θ m) * uC ((h : ℝ) * (m : ℝ) / (2 : ℝ) ^ μ) := fun m => by
     rw [star_mul', ← zT, neg_neg, mul_comm]
    change (starRingEnd ℂ) _ = _; rw [map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
    congr 1; exact scg rfl fun m _ => h1 m
   rw [hs, mul_left_comm, mul_sum, mul_sum]; refine scg rfl fun m _ => ?_; ring
  simp_rw [h3]; rw [sum_comm]
  have h2 : ∀ n ∈ range (2 ^ μ), (∑ h ∈ range (2 ^ μ), ((2 : ℂ) ^ μ)⁻¹ *
   ((z9 μ θ h * uC ((h : ℝ) * (n : ℝ) / (2 : ℝ) ^ μ)) * star (zC θ n))) =
   ((2 : ℂ) ^ μ)⁻¹ * (zC θ (n % 2 ^ μ) * star (zC θ n)) := by
   intro n _; rw [← mul_sum, ← sum_mul, ← wR]
  rw [sum_congr rfl h2, ← mul_sum]
  have h1 : ∀ n ∈ range (2 ^ μ), zC θ (n % 2 ^ μ) * star (zC θ n) = 1 := by
   intro n hn; rw [Nat.mod_eq_of_lt (mrp hn), ← h0]; simp [zC, z5]
  rw [sum_congr rfl h1]; have h4 : (2 : ℂ) ^ μ ≠ 0 := pow_ne_zero μ two_ne_zero
  rw [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; exact inv_mul_cancel₀ h4
 exact_mod_cast hc
private lemma wX (μ : ℕ) (θ : ℝ) :
 (∑ h ∈ range (2 ^ μ), ‖z9 μ θ h‖) ^ 4 ≤ (2 : ℝ) ^ (2 * μ) := by
 have h0 : (∑ h ∈ range (2 ^ μ), ‖z9 μ θ h‖ * 1) ^ 2 ≤
  (∑ h ∈ range (2 ^ μ), ‖z9 μ θ h‖ ^ 2) * (∑ _h ∈ range (2 ^ μ), (1 : ℝ) ^ 2) :=
  sum_mul_sq_le_sq_mul_sq _ _ _
 simp only [mul_one, ys, one_mul, one_pow, sum_const, card_range,
  nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h0
 have h4 := ppl (sq_nonneg _) h0 2
 refine (show _ = ((∑ h ∈ range (2 ^ μ), ‖z9 μ θ h‖) ^ 2) ^ 2 by ring).trans_le ?_
 refine (show _ ≤ ((2 : ℝ) ^ μ) ^ 2 from h4).trans_eq ?_
 rw [← pow_mul, mul_comm]
private lemma w6 (α : ℝ) :
 ‖(1 : ℂ) + uC α‖ ^ 2 = 4 * cos (π * α) ^ 2 := by
 have h0 : (1 : ℂ) + uC α = uC (α / 2) * (uC (-(α / 2)) + uC (α / 2)) := by
  rw [mul_add, ← zc, ← zc]; simp [zW]
 have h4 : uC (-(α / 2)) + uC (α / 2) = 2 * (cos (π * α) : ℂ) := by
  unfold uC unitChar; rw [Complex.ofReal_cos, Complex.cos]
  have h1 : 2 * (π : ℂ) * ((-(α / 2) : ℝ) : ℂ) * cI =
   -((π : ℂ) * (α : ℂ) * cI) := by push_cast; ring
  have h2 : 2 * (π : ℂ) * ((α / 2 : ℝ) : ℂ) * cI = (π : ℂ) * (α : ℂ) * cI := by push_cast; ring
  have h3 : ((π * α : ℝ) : ℂ) = (π : ℂ) * (α : ℂ) := by push_cast; rfl
  rw [h1, h2, h3]; dsimp only [cE, cI]; rw [add_comm, mul_div_cancel₀ _ two_ne_zero, neg_mul]
 rw [h0, h4, norm_mul, z5, one_mul, norm_mul, Complex.norm_ofNat,
  Complex.norm_real, norm_eq_abs, mul_pow, sq_abs]
 norm_num
private lemma w1 (μ : ℕ) (θ : ℝ) (h : ℕ) :
 ‖z9 μ θ h‖ ^ 2 = ∏ j ∈ range μ, cos (π * (θ - (h : ℝ) * (2 : ℝ) ^ j / (2 : ℝ) ^ μ)) ^ 2 := by
 have h1 : z9 μ θ h = ((2 : ℂ) ^ μ)⁻¹ *
  ∏ j ∈ range μ, ((1 : ℂ) + uC (θ - (h : ℝ) * (2 : ℝ) ^ j / (2 : ℝ) ^ μ)) := by
  unfold z9; congr 1
  set α : ℝ := -(h : ℝ) / (2 : ℝ) ^ μ
  have h2 : ∀ k : ℕ, ∑ n ∈ range (2 ^ k), zC θ n * uC (α * (n : ℝ)) =
   ∏ j ∈ range k, ((1 : ℂ) + uC (θ + α * (2 : ℝ) ^ j)) := by
   intro k
   induction k with
   | zero => simp [zC, yf, zW]
   | succ k ih =>
    rw [pow_succ, prod_range_succ, ← ih, mul_add, mul_one]
    have h0 : ∑ n ∈ range (2 ^ k * 2), zC θ n * uC (α * (n : ℝ)) =
     (∑ n ∈ range (2 ^ k), zC θ n * uC (α * (n : ℝ))) +
     (∑ n ∈ range (2 ^ k), zC θ (2 ^ k + n) * uC (α * ((2 ^ k + n : ℕ) : ℝ))) := by
     rw [show 2 ^ k * 2 = 2 ^ k + 2 ^ k by ring]; exact sum_range_add _ (2 ^ k) (2 ^ k)
    rw [h0]; congr 1; rw [sum_mul]; refine scg rfl fun n hn => ?_
    have h8 : pC (2 ^ k + n) = 1 + pC n := by
     have := zm k 1 n (mrp hn); have h7 : pC 1 = 1 := by simp [popcount]
     simpa [h7] using this
    simp only [zC, h8, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [← zc, ← zc, ← zc]; congr 1; ring
  have hgμ := h2 μ; have h3 :
   ∑ n ∈ range (2 ^ μ), zC θ n * uC (-((h : ℝ) * (n : ℝ) / (2 : ℝ) ^ μ)) =
   ∑ n ∈ range (2 ^ μ), zC θ n * uC (α * (n : ℝ)) := by
   refine scg rfl fun n _ => ?_; congr 2; simp [α]; ring
  rw [h3, hgμ]; refine prod_congr rfl fun j _ => ?_; congr 2; simp [α]; ring
 have h6 : (∏ j ∈ range μ, ‖1 + uC (θ - (h : ℝ) * (2 : ℝ) ^ j / (2 : ℝ) ^ μ)‖) ^ 2 =
  (4 : ℝ) ^ μ * ∏ j ∈ range μ, cos (π * (θ - (h : ℝ) * (2 : ℝ) ^ j / (2 : ℝ) ^ μ)) ^ 2 := by
  rw [← prod_pow, prod_congr rfl fun j _ => w6 _, prod_mul_distrib, prod_const, card_range]
 rw [h1, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow, norm_prod, h6]
 have h5 : ((2 : ℝ) ^ μ) ^ 2 ≠ 0 := pow_ne_zero 2 (p2p μ).ne'
 have h4 : (4 : ℝ) ^ μ = ((2 : ℝ) ^ μ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
 rw [h4, inv_pow, ← mul_assoc, inv_mul_cancel₀ h5, one_mul]
private lemma yq (μ w q : ℕ) (hw : w ≤ μ) (θ : ℝ)
 (hθ : θ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) :
 ∑ r ∈ range (2 ^ w), ‖z9 μ θ (q * 2 ^ w + r)‖ ^ 2 ≤
  rexp (-(4 / 9 : ℝ) * (((μ - w) / 2 : ℕ) : ℝ) * θ ^ 2) := by
 set d := μ - w; have hμ : μ = d + w := by omega
 have h4 : ∀ r ∈ range (2 ^ w), ‖z9 μ θ (q * 2 ^ w + r)‖ ^ 2 ≤
  rexp (-(4 / 9 : ℝ) * ((d / 2 : ℕ) : ℝ) * θ ^ 2) * ‖z9 w θ r‖ ^ 2 := by
  intro r _; rw [w1, w1, hμ, prod_range_add]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => sq_nonneg _) (exp_nonneg _)
  · set m := d / 2
    have hb : 2 * m ≤ d := by omega
    have h0 : d = 2 * m + (d - 2 * m) := by omega
    rw [h0, prod_range_add]
    have h5 : ∏ x ∈ range (d - 2 * m), cos (π * (θ - ((q * 2 ^ w + r : ℕ) : ℝ) *
     (2 : ℝ) ^ (2 * m + x) / (2 : ℝ) ^ (d + w))) ^ 2 ≤ 1 := by
     refine prod_le_one₀ (fun _ _ => sq_nonneg _) fun x _ => ?_
     exact cos_sq_le_one _
    have h6 : ∀ k : ℕ, ∏ j ∈ range (2 * k), cos (π * (θ - ((q * 2 ^ w + r : ℕ) : ℝ) *
     (2 : ℝ) ^ j / (2 : ℝ) ^ (d + w))) ^ 2 ≤ rexp (-(4 / 9 : ℝ) * (k : ℝ) * θ ^ 2) := by
     intro k
     induction k with
     | zero => simp
     | succ k ih =>
      rw [Nat.mul_succ, prod_range_succ, prod_range_succ, mul_assoc]
      set α := ((q * 2 ^ w + r : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ (d + w); have h7 :
       cos (π * (θ - ((q * 2 ^ w + r : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ (d + w))) ^ 2 *
        cos (π * (θ - ((q * 2 ^ w + r : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ (d + w))) ^ 2 ≤
        rexp (-(4 / 9 : ℝ) * θ ^ 2) := by
       have h2α : ((q * 2 ^ w + r : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ (d + w) =
        2 * α := by simp [α, pow_succ]; ring
       rw [h2α]; exact yM θ α hθ
      refine (mul_le_mul ih h7 (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (exp_nonneg _)).trans_eq ?_
      rw [← exp_add]; congr 1; push_cast; ring
    have h2 := mul_le_mul (h6 m) h5 (prod_nonneg fun _ _ => sq_nonneg _)
     (exp_nonneg _)
    rw [mul_one] at h2; dsimp only [m] at h2 ⊢
    rwa [show 2 * (d / 2) + (d - 2 * (d / 2)) = d by omega]
  · refine le_of_eq (prod_congr rfl fun i _ => ?_)
    have h3 : π * (θ - ((q * 2 ^ w + r : ℕ) : ℝ) * (2 : ℝ) ^ (d + i) / (2 : ℝ) ^ (d + w)) =
     π * (θ - (r : ℝ) * (2 : ℝ) ^ i / (2 : ℝ) ^ w) + ((-(q * 2 ^ i : ℤ)) : ℝ) * π := by
     have h8 : (2 : ℝ) ^ d ≠ 0 := (p2p _).ne'; have h9 : (2 : ℝ) ^ w ≠ 0 := (p2p _).ne'
     rw [pow_add, pow_add]; push_cast; field_simp; ring
    set zq : ℤ := -((q : ℤ) * (2 : ℤ) ^ i); have ha :
     π * (θ - ((q * 2 ^ w + r : ℕ) : ℝ) * (2 : ℝ) ^ (d + i) / (2 : ℝ) ^ (d + w)) =
     π * (θ - (r : ℝ) * (2 : ℝ) ^ i / (2 : ℝ) ^ w) +
      (zq : ℝ) * π := by simp only [zq]; push_cast at h3 ⊢; linarith
    have h1 : ((-1 : ℝ) ^ zq) ^ 2 = 1 := by
     rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    rw [ha, Real.cos_add_int_mul_pi, mul_pow, h1, one_mul]
 refine (show _ ≤ ∑ r ∈ range (2 ^ w), rexp (-(4 / 9 : ℝ) * ((d / 2 : ℕ) : ℝ) * θ ^ 2) * ‖z9 w θ r‖
  ^ 2 from sls h4).trans_eq ?_
 rw [← mul_sum, ys, mul_one]
private def zf (μ : ℕ) (z : ℤ) : ℕ := (z.emod ((2 : ℤ) ^ μ)).toNat
private lemma ya (μ : ℕ) (z : ℤ) : zf μ z < 2 ^ μ := by
 unfold zf
 have h0 : (0 : ℤ) < (2 : ℤ) ^ μ := pow_pos zero_lt_two _
 have h1 := Int.emod_lt_of_pos z h0; have h2 := Int.emod_nonneg z h0.ne'
 have : ((z % (2 : ℤ) ^ μ).toNat : ℤ) < ((2 ^ μ : ℕ) : ℤ) := by
  rw [Int.toNat_of_nonneg h2]; push_cast; exact h1
 exact_mod_cast this
private lemma wd (μ w : ℕ) (hw : w ≤ μ) (θ : ℝ)
 (hθ : θ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) (he : ℤ) (N : ℕ) (hN : N ≤ 2 ^ w) :
 ∑ t ∈ range N, ‖z9 μ θ (zf μ (he + (t : ℤ)))‖ ^ 2 ≤
  2 * rexp (-(4 / 9 : ℝ) * (((μ - w) / 2 : ℕ) : ℝ) * θ ^ 2) := by
 set d := μ - w; have hμ : 2 ^ μ = 2 ^ d * 2 ^ w := by rw [← pow_add]; congr 1; omega
 set hl := zf μ he; set hf := hl / 2 ^ w; set ho := (hf + 1) % 2 ^ d
 have hC : hf < 2 ^ d := by rw [Nat.div_lt_iff_lt_mul (n2p _), ← hμ]; exact ya μ he
 have hH : ho < 2 ^ d := Nat.mod_lt _ (n2p _)
 have h3 : ∀ hm ∈ range N, ∀ hj ∈ range N,
  zf μ (he + (hm : ℤ)) = zf μ (he + (hj : ℤ)) → hm = hj := by
  intro hm hz hj hA hG; have h8 : hm < 2 ^ μ := lt_of_lt_of_le (mrp hz)
   (hN.trans (n2r hw))
  have h9 : hj < 2 ^ μ := lt_of_lt_of_le (mrp hA)
   (hN.trans (n2r hw))
  unfold zf at hG
  have hp : (0 : ℤ) < (2 : ℤ) ^ μ := pow_pos zero_lt_two _
  have h4 : (he + (hm : ℤ)).emod ((2 : ℤ) ^ μ) = (he + (hj : ℤ)).emod ((2 : ℤ) ^ μ) := by
   have hc : (((he + (hm : ℤ)) % (2 : ℤ) ^ μ).toNat : ℤ) =
    (((he + (hj : ℤ)) % (2 : ℤ) ^ μ).toNat : ℤ) := congr_arg Nat.cast hG
   rw [Int.toNat_of_nonneg (Int.emod_nonneg (he + (hm : ℤ)) hp.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg (he + (hj : ℤ)) hp.ne')] at hc
   exact hc
  have hF : (2 : ℤ) ^ μ ∣ ((hm : ℤ) - (hj : ℤ)) := by
   have h1 := Int.modEq_iff_dvd.mp h4.symm; convert h1 using 1; ring
  rcases hF with ⟨k, hk⟩
  have hJ : k = 0 := by
   have hL : ((2 ^ μ : ℕ) : ℤ) = (2 : ℤ) ^ μ := by push_cast; rfl
   by_contra hkne
   have : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
   have h5 : (2 : ℤ) ^ μ ≤ |(2 : ℤ) ^ μ * k| := by
    rw [abs_mul, abs_of_pos hp]; exact le_mul_of_one_le_right hp.le this
   rw [← hk] at h5
   have ha : |(hm : ℤ) - (hj : ℤ)| < (2 : ℤ) ^ μ := by rw [abs_lt]; constructor <;> omega
   omega
  rw [hJ, mul_zero] at hk; omega
 set hr : Finset ℕ := (range (2 ^ w)).image (fun r => hf * 2 ^ w + r)
 set hv : Finset ℕ := (range (2 ^ w)).image (fun r => ho * 2 ^ w + r)
 set Im : Finset ℕ := Finset.image (fun t : ℕ => zf μ (he + (t : ℤ))) (range N)
 have h6 : Im ⊆ hr ∪ hv := by
  intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩
  have hb : t < 2 ^ w := lt_of_lt_of_le (mrp ht) hN; have hE : hl < 2 ^ μ := ya μ he
  have h0 : zf μ (he + (t : ℤ)) = (hl + t) % 2 ^ μ := by
   unfold zf hl
   have hp : (0 : ℤ) < (2 : ℤ) ^ μ := pow_pos zero_lt_two _
   have hy : ((he % (2 : ℤ) ^ μ).toNat : ℤ) = he % (2 : ℤ) ^ μ :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
   have h1 : (he + (t : ℤ)) % (2 : ℤ) ^ μ =
    (((he % (2 : ℤ) ^ μ).toNat + t : ℕ) : ℤ) % (2 : ℤ) ^ μ := by
    push_cast; rw [hy, Int.add_emod (he % (2 : ℤ) ^ μ), Int.emod_emod, ← Int.add_emod]
   change ((he + (t : ℤ)) % (2 : ℤ) ^ μ).toNat = _; rw [h1]
   have hK : ((((he % (2 : ℤ) ^ μ).toNat + t) % 2 ^ μ : ℕ) : ℤ) =
    (((he % (2 : ℤ) ^ μ).toNat + t : ℕ) : ℤ) % (2 : ℤ) ^ μ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
     (Int.natCast_emod ((he % (2 : ℤ) ^ μ).toNat + t) (2 ^ μ))
   exact Int.ofNat.inj (by
     dsimp only [Int.ofNat_eq_natCast, hl, zf]
     rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'),
      show he.emod ((2 : ℤ) ^ μ) = he % (2 : ℤ) ^ μ from rfl, hK])
  rw [h0, mem_union]; set hn := hl % 2 ^ w
  have hg : hl = hf * 2 ^ w + hn := by have := Nat.div_add_mod hl (2 ^ w); dsimp [hf, hn]; linarith
  have hI : hn < 2 ^ w := Nat.mod_lt _ (n2p _)
  by_cases hD : hn + t < 2 ^ w
  · left
    have hltμ : hl + t < 2 ^ μ := by
     have := Nat.mul_le_mul_right (2 ^ w) (show hf + 1 ≤ 2 ^ d from hC)
     rw [Nat.add_mul, one_mul] at this; omega
    rw [Nat.mod_eq_of_lt hltμ, hg, add_assoc]; exact mem_image.mpr ⟨hn + t, mrm hD, rfl⟩
  · right
    push Not at hD
    set hq := hn + t - 2 ^ w; have hs : hq < 2 ^ w := by omega
    have h2 : hl + t = (hf + 1) * 2 ^ w + hq := by
     rw [hg, Nat.add_mul, one_mul]; dsimp only [hq]; omega
    rw [h2]
    by_cases hB : hf + 1 < 2 ^ d
    · have hh : ho = hf + 1 := Nat.mod_eq_of_lt hB
      have hltμ : (hf + 1) * 2 ^ w + hq < 2 ^ μ := by
       have := Nat.mul_le_mul_right (2 ^ w) (show (hf + 1) + 1 ≤ 2 ^ d from hB)
       rw [Nat.add_mul, one_mul] at this; omega
      rw [Nat.mod_eq_of_lt hltμ, ← hh]; exact mem_image.mpr ⟨hq, mrm hs, rfl⟩
    · have hd : hf + 1 = 2 ^ d := by omega
      have hh : ho = 0 := by simp [ho, hd]
      rw [hd, ← hμ, Nat.add_mod_left, Nat.mod_eq_of_lt (lt_of_lt_of_le hs (n2r hw))]
      exact mem_image.mpr ⟨hq, mrm hs, by simp [hh]⟩
 refine (show _ = ∑ x ∈ Im, ‖z9 μ θ x‖ ^ 2 from
  (sum_image (f := fun x => ‖z9 μ θ x‖ ^ 2) h3).symm).trans_le ?_
 refine (show _ ≤ ∑ x ∈ hr ∪ hv, ‖z9 μ θ x‖ ^ 2 from ssn h6 fun _ _ _ => sq_nonneg _).trans ?_
 refine (show _ ≤ (∑ x ∈ hr, ‖z9 μ θ x‖ ^ 2) + (∑ x ∈ hv, ‖z9 μ θ x‖ ^ 2) by
  have hu := sum_union_inter (s₁ := hr) (s₂ := hv) (f := fun x => ‖z9 μ θ x‖ ^ 2)
  have hi : 0 ≤ ∑ x ∈ hr ∩ hv, ‖z9 μ θ x‖ ^ 2 := sno fun _ _ => sq_nonneg _; linarith).trans ?_
 refine (show _ = (∑ r ∈ range (2 ^ w), ‖z9 μ θ (hf * 2 ^ w + r)‖ ^ 2) + (∑ r ∈ range (2 ^ w), ‖z9 μ
  θ (ho * 2 ^ w + r)‖ ^ 2) by
  rw [sum_image (fun a _ b _ h => Nat.add_left_cancel h),
   sum_image (fun a _ b _ h => Nat.add_left_cancel h)]).trans_le ?_
 linarith [yq μ w hf hw θ hθ, yq μ w ho hw θ hθ]
private noncomputable def zi (N : ℕ) (j : ℤ) : ℝ := (1 : ℝ) - (|j| : ℝ) / (N : ℝ)
private noncomputable def zh (N : ℕ) (x : ℝ) : ℝ :=
 ((N : ℝ)⁻¹) * ‖∑ r ∈ range N, uC ((r : ℝ) * x)‖ ^ 2
private lemma zX (N : ℕ) (x : ℝ) : 0 ≤ zh N x := by unfold zh; positivity
private lemma wO (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
 ((zh N x : ℝ) : ℂ) = ∑ j ∈ fI (-((N : ℤ) - 1)) ((N : ℤ) - 1), (zi N j : ℂ) * uC ((j : ℝ) * x) := by
 have h9 : (0 : ℝ) < (N : ℝ) := ncp (by omega)
 have hm : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); unfold zh; push_cast
 have h4 : (‖∑ r ∈ range N, uC ((r : ℝ) * x)‖ : ℂ) ^ 2 =
  (∑ r ∈ range N, uC ((r : ℝ) * x)) * star (∑ s ∈ range N, uC ((s : ℝ) * x)) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
 have h0 : star (∑ s ∈ range N, uC ((s : ℝ) * x)) = ∑ s ∈ range N, uC (-((s : ℝ) * x)) := by
  change (starRingEnd ℂ) _ = _; rw [map_sum]; exact scg rfl fun s _ => (zT _).symm
 rw [h4, h0, sum_mul]; simp_rw [mul_sum, ← zc]
 have h5 : ∑ r ∈ range N, ∑ s ∈ range N, uC (((r : ℝ) * x) + -((s : ℝ) * x)) =
  ∑ j ∈ fI (-((N : ℤ) - 1)) ((N : ℤ) - 1), (((N : ℤ) - |j| : ℤ) : ℂ) * uC ((j : ℝ) * x) := by
  have h8 : ∑ r ∈ range N, ∑ s ∈ range N, uC ((((r : ℤ) - (s : ℤ) : ℤ) : ℝ) * x) =
   ∑ p ∈ range N ×ˢ range N, uC ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
   rw [sum_product]
  have h1 : (∑ r ∈ range N, ∑ s ∈ range N, uC ((r : ℝ) * x + -((s : ℝ) * x))) =
   ∑ p ∈ range N ×ˢ range N, uC ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
   rw [← h8]; refine scg rfl fun r _ => scg rfl fun s _ => ?_
   congr 1; push_cast; ring
  rw [h1]
  have h6 : ∀ p ∈ range N ×ˢ range N,
   (p.1 : ℤ) - (p.2 : ℤ) ∈ fI (-((N : ℤ) - 1)) ((N : ℤ) - 1) := by
   intro p hp; rcases mpp hp with ⟨h1, h2⟩; rw [mem_range] at h1 h2; rw [mem_Icc]; omega
  rw [← sum_fiberwise_of_maps_to h6]; refine scg rfl fun j hj => ?_
  have h3 : ∀ p ∈ (range N ×ˢ range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j),
   uC ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) = uC ((j : ℝ) * x) := by
   intro p hp; rw [(mfp hp).2]
  rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]; congr 1; rw [mem_Icc] at hj
  have h7 : ((range N ×ˢ range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j)).card =
   (N - j.natAbs : ℕ) := by
   rcases le_or_gt 0 j with hj0 | hj0
   · rw [← card_range (N - j.natAbs)]
     refine card_bij (fun (p : ℕ × ℕ) _ => p.2) ?_ ?_ ?_
     · intro p hp
       rcases mfp hp with ⟨he, hf⟩; rcases mpp he with ⟨hr, hs⟩; rw [mem_range] at hr hs ⊢; omega
     · intro hh ha hg hb hf
       have e1 := (mfp ha).2; have e2 := (mfp hb).2; exact Prod.ext (by omega) (by omega)
     · intro s hs
       rw [mem_range] at hs; refine ⟨((s + j.natAbs : ℕ), s), ?_, rfl⟩
       rw [mem_filter, mem_product, mem_range, mem_range]; refine ⟨⟨by omega, by omega⟩, by omega⟩
   · rw [← card_range (N - j.natAbs)]
     refine card_bij (fun (p : ℕ × ℕ) _ => p.1) ?_ ?_ ?_
     · intro p hp
       rcases mfp hp with ⟨he, hf⟩; rcases mpp he with ⟨hr, hs⟩; rw [mem_range] at hr hs ⊢; omega
     · intro hh ha hg hb hf
       have e1 := (mfp ha).2; have e2 := (mfp hb).2; exact Prod.ext (by omega) (by omega)
     · intro r hr
       rw [mem_range] at hr; refine ⟨(r, (r + j.natAbs : ℕ)), ?_, rfl⟩
       rw [mem_filter, mem_product, mem_range, mem_range]; refine ⟨⟨by omega, by omega⟩, by omega⟩
  rw [h7]; have hk : ((N - j.natAbs : ℕ) : ℤ) = (N : ℤ) - |j| := by rw [Int.abs_eq_natAbs]; omega
  exact_mod_cast hk
 simp_rw [← mul_sum]
 refine (show _ = (N : ℂ)⁻¹ * ∑ j ∈ fI (-((N : ℤ) - 1)) ((N : ℤ) - 1), (((N : ℤ) - |j| : ℤ) : ℂ) *
  uC ((j : ℝ) * x) from congr_arg _ h5).trans ?_
 rw [mul_sum]; refine scg rfl fun j _ => ?_
 have hl : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [← mul_assoc]; congr 1; unfold zi
 push_cast; rw [← Int.cast_abs, Complex.ofReal_intCast]; field_simp [hl]
private lemma zy (N : ℕ) : Continuous (zh N) := by
 unfold zh; refine continuous_const.mul ((continuous_finsetSum _ fun r _ => ?_).norm.pow 2)
 exact z7.comp (continuous_const.mul continuous_id)
private lemma yD (N : ℕ) (hN : 1 ≤ N) :
 ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), zh N x = 1 := by
 have hc : (((∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), zh N x) : ℝ) : ℂ) = 1 := by
  rw [← intervalIntegral.integral_ofReal]; simp_rw [wO N hN]
  rw [intervalIntegral.integral_finsetSum]
  · have h1 : ∀ j ∈ fI (-((N : ℤ) - 1)) ((N : ℤ) - 1),
     ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (zi N j : ℂ) * uC ((j : ℝ) * x) =
      if j = 0 then 1 else 0 := by
     intro j _; rw [intervalIntegral.integral_const_mul, yo]
     split_ifs with hj
     · subst hj
       simp [zi]
     · simp
    rw [sum_congr rfl h1]
    have h0 : (0 : ℤ) ∈ fI (-((N : ℤ) - 1)) ((N : ℤ) - 1) := by rw [mem_Icc]; omega
    rw [sum_ite_eq', if_pos h0]
  · intro j _
    exact ((z7.comp (by fun_prop)).const_mul _).intervalIntegrable _ _
 exact_mod_cast hc
private lemma wY (N : ℕ) (hN : 1 ≤ N) {x : ℝ} (h9 : 0 < |x|) (h6 : |x| ≤ 1 / 2) :
 zh N x ≤ (4 * (N : ℝ) * x ^ 2)⁻¹ := by
 have hd : z0 x = |x| := zp x h6
 have h0 : 4 * |x| ≤ ‖uC x - 1‖ := by simpa [hd] using zF x
 have h7 : uC x ≠ 1 := by intro h1; rw [h1, sub_self, norm_zero] at h0; linarith
 have h2 : ‖∑ r ∈ range N, uC ((r : ℝ) * x)‖ ≤ (2 * |x|)⁻¹ := by
  have h3 : ∑ r ∈ range N, uC ((r : ℝ) * x) = ∑ r ∈ range N, uC x ^ r := scg rfl fun r _ => zO r x
  rw [h3, geom_sum_eq h7, norm_div]
  have h5 : ‖uC x ^ N - 1‖ ≤ 2 := by
   refine (show _ ≤ ‖uC x ^ N‖ + ‖(1 : ℂ)‖ from norm_sub_le _ _).trans_eq ?_
   rw [norm_pow, z5, one_pow, norm_one]; norm_num
  refine (show _ ≤ 2 / (4 * |x|) by gcongr).trans_eq ?_
  field_simp; ring
 have h8 : ‖∑ r ∈ range N, uC ((r : ℝ) * x)‖ ^ 2 ≤ (4 * x ^ 2)⁻¹ := by
  refine (show _ ≤ ((2 * |x|)⁻¹) ^ 2 from ppl (norm_nonneg _) h2 2).trans_eq ?_
  rw [inv_pow, mul_pow, sq_abs]; norm_num
 have h4 : (0 : ℝ) < (N : ℝ) := ncp (by omega); unfold zh
 refine (show _ ≤ (N : ℝ)⁻¹ * (4 * x ^ 2)⁻¹ by gcongr).trans_eq ?_
 field_simp
private lemma we (N : ℕ) (hN : 1 ≤ N) {η : ℝ} (hη0 : 0 < η)
 (hη1 : η ≤ 1 / 2) :
 (∫ x in (-(1 / 2 : ℝ))..(-η), zh N x) + (∫ x in η..(1 / 2 : ℝ), zh N x) ≤ (2 * (N : ℝ) * η)⁻¹ := by
 have ha : (0 : ℝ) < (N : ℝ) := ncp (by omega)
 have h0 : ∫ x in η..(1 / 2 : ℝ), zh N x ≤ (4 * (N : ℝ) * η)⁻¹ := by
  have h5 : IntervalIntegrable (zh N) volume η (1 / 2 : ℝ) := (zy N).intervalIntegrable _ _
  have h3 : ContinuousOn (fun x : ℝ => (4 * (N : ℝ) * x ^ 2)⁻¹)
   (Set.uIcc η (1 / 2 : ℝ)) := by
   rw [Set.uIcc_of_le hη1]; intro x hx
   have h9 : 4 * (N : ℝ) * x ^ 2 ≠ 0 := by have : 0 < x := lt_of_lt_of_le hη0 hx.1; positivity
   exact ((continuous_const.mul (continuous_pow 2)).continuousAt.inv₀ h9).continuousWithinAt
  have h2 : IntervalIntegrable (fun x : ℝ => (4 * (N : ℝ) * x ^ 2)⁻¹) volume
   η (1 / 2 : ℝ) := h3.intervalIntegrable
  have he : ∫ x in η..(1 / 2 : ℝ), zh N x ≤ ∫ x in η..(1 / 2 : ℝ), (4 * (N : ℝ) * x ^ 2)⁻¹ := by
   refine integral_mono_on hη1 h5 h2 fun x hx => ?_
   have hb : 0 < x := lt_of_lt_of_le hη0 hx.1; exact wY N hN (by rw [aop hb]; exact hb)
    (by rw [aop hb]; exact hx.2)
  have h4 : ∀ x ∈ Set.uIcc η (1 / 2 : ℝ),
   HasDerivAt (fun t : ℝ => -(4 * (N : ℝ) * t)⁻¹) ((4 * (N : ℝ) * x ^ 2)⁻¹) x := by
   intro x hx; rw [Set.uIcc_of_le hη1] at hx; have hb : 0 < x := lt_of_lt_of_le hη0 hx.1
   have hg : x ≠ 0 := hb.ne'; have h1 : HasDerivAt (fun t : ℝ => -((4 * (N : ℝ))⁻¹ * t⁻¹))
    (-((4 * (N : ℝ))⁻¹ * (-(x ^ 2)⁻¹))) x := ((hasDerivAt_inv hg).const_mul ((4 * (N : ℝ))⁻¹)).neg
   have hf : (fun t : ℝ => -(4 * (N : ℝ) * t)⁻¹) = (fun t : ℝ => -((4 * (N : ℝ))⁻¹ * t⁻¹)) := by
    ext t; rw [mul_inv]
   have hv : (4 * (N : ℝ) * x ^ 2)⁻¹ = -((4 * (N : ℝ))⁻¹ * (-(x ^ 2)⁻¹)) := by
    rw [mul_neg, neg_neg, ← mul_inv]
   rwa [hf, hv]
  rw [integral_eq_sub_of_hasDerivAt h4 h2] at he
  have h6 : 0 ≤ (4 * (N : ℝ) * (1 / 2 : ℝ))⁻¹ := by positivity
  linarith
 have h7 : ∀ x : ℝ, zh N (-x) = zh N x := by
  intro x; unfold zh; congr 2
  have : ∑ r ∈ range N, uC ((r : ℝ) * (-x)) =
   (starRingEnd ℂ) (∑ r ∈ range N, uC ((r : ℝ) * x)) := by
   rw [map_sum]; refine scg rfl fun r _ => ?_
   rw [mul_neg, zT]; rfl
  rw [this, RingHomIsometric.norm_map]
 have h8 : ∫ x in (-(1 / 2 : ℝ))..(-η), zh N x = ∫ x in η..(1 / 2 : ℝ), zh N x := by
  have := integral_comp_neg (zh N) (a := η) (b := 1 / 2); simp_rw [h7] at this
  simpa using this.symm
 rw [h8]
 refine (show _ ≤ (4 * (N : ℝ) * η)⁻¹ + (4 * (N : ℝ) * η)⁻¹ from add_le_add h0 h0).trans_eq ?_
 field_simp; ring
private lemma zz (N : ℕ) (hN : 1 ≤ N) (F : ℝ → ℂ)
 (hh : Measurable F) (hg : ∀ y : ℝ, ‖F y‖ ≤ 1) (P y : ℝ) :
 ‖∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (zh N α : ℂ) * F (y - P * α)‖ ≤ 1 ∧
  ∀ {η : ℝ}, 0 < η → η < 1 / 2 → (∀ α : ℝ, |α| < η → F (y - P * α) = F y) →
   ‖(∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (zh N α : ℂ) * F (y - P * α)) - F y‖ ≤
    ((N : ℝ) * η)⁻¹ := by
 have h3 : ∀ a b : ℝ,
  IntervalIntegrable (fun α : ℝ => (zh N α : ℂ) * F (y - P * α)) volume a b := by
  intro a b; refine IntervalIntegrable.mono_fun'
   (((zy N).intervalIntegrable a b)) ?_ ?_
  · exact (((Complex.continuous_ofReal.comp (zy N)).measurable.mul
     (hh.comp (by fun_prop)))).aestronglyMeasurable
  · filter_upwards with α
    rw [norm_mul, Complex.norm_real, norm_eq_abs, aon (zX N α)]; exact mlo (zX N α) (hg _)
 constructor
 · calc
    ‖∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (zh N α : ℂ) * F (y - P * α)‖ ≤
     ∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖(zh N α : ℂ) * F (y - P * α)‖ :=
     norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), zh N α := by
     refine integral_mono_on (by norm_num)
      ((h3 _ _).norm) ((zy N).intervalIntegrable _ _) fun α _ => ?_
     rw [norm_mul, Complex.norm_real, norm_eq_abs, aon (zX N α)]; exact mlo (zX N α) (hg _)
    _ = 1 := yD N hN
 · intro η hη0 hη1 hj
   set D : ℝ → ℂ := fun α => (zh N α : ℂ) * (F (y - P * α) - F y)
   have h0 : ∀ a b : ℝ, IntervalIntegrable D volume a b := fun a b => by
    have h1 := h3 a b
    have h2 : IntervalIntegrable (fun α : ℝ => (zh N α : ℂ) * F y) volume a b :=
     ((Complex.continuous_ofReal.comp (zy N)).mul continuous_const).intervalIntegrable a b
    simpa [D, mul_sub] using h1.sub h2
   have h8 : (∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (zh N α : ℂ) * F (y - P * α)) - F y =
    ∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), D α := by
    have hn : IntervalIntegrable (fun α : ℝ => (zh N α : ℂ) * F y)
     volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
     ((Complex.continuous_ofReal.comp (zy N)).mul continuous_const).intervalIntegrable _ _
    have h9 := intervalIntegral.integral_sub (h3 (-(1 / 2)) (1 / 2)) hn; have h5 :
     (fun α : ℝ => (zh N α : ℂ) * F (y - P * α) - (zh N α : ℂ) * F y) = D := by
     ext α; simp [D, mul_sub]
    rw [h5] at h9
    rw [h9, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, yD N hN]
    simp
   have hb : ∫ α in (-η)..η, D α = 0 := by
    have hl : -η ≤ η := by linarith
    rw [intervalIntegral.integral_of_le hl]
    have hm : ∀ᵐ α ∂(volume.restrict (Ioc (-η) η)), D α = 0 := by
     rw [ae_restrict_iff' measurableSet_Ioc]
     have h6 : ∀ᵐ α ∂volume, α ≠ η := by exact ae_iff.mpr (by simp)
     filter_upwards [h6] with α hα hmem
     have hd : |α| < η := abs_lt.mpr ⟨hmem.1, lt_of_le_of_ne hmem.2 hα⟩; simp [D, hj α hd]
    rw [integral_congr_ae hm, integral_zero]
   have h7 : ∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), D α =
    (∫ α in (-(1 / 2 : ℝ))..(-η), D α) + (∫ α in η..(1 / 2 : ℝ), D α) := by
    rw [← iai (h0 (-(1 / 2)) (-η)) (h0 (-η) (1 / 2)), ← iai (h0 (-η) η) (h0 η (1 / 2)),
     hb, zero_add]
   have h4 : ∀ α : ℝ, ‖D α‖ ≤ 2 * zh N α := fun α => by
    simp only [D, norm_mul, Complex.norm_real, norm_eq_abs, aon (zX N α)]
    have : ‖F (y - P * α) - F y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hg (y - P * α), hg y])
    exact (mll this (zX N α)).trans_eq (mul_comm _ _)
   have ha : ∀ a b : ℝ, a ≤ b → ‖∫ α in a..b, D α‖ ≤ 2 * ∫ α in a..b, zh N α := by
    intro a b hk
    refine (show _ ≤ ∫ α in a..b, ‖D α‖ from norm_integral_le_integral_norm hk).trans ?_
    refine (show _ ≤ ∫ α in a..b, 2 * zh N α from integral_mono_on hk (h0 a b).norm
      (((zy N).const_mul 2).intervalIntegrable a b) fun α _ => h4 α).trans_eq ?_
    exact intervalIntegral.integral_const_mul _ _
   rw [h8, h7]; have he := we N hN hη0 hη1.le; have hf : (0 : ℝ) < (N : ℝ) := ncp (by omega)
   refine (norm_add_le _ _).trans ?_
   refine (show _ ≤ 2 * ((∫ α in (-(1 / 2 : ℝ))..(-η), zh N α) + (∫ α in η..(1 / 2 : ℝ), zh N α)) by
    linarith [ha (-(1 / 2)) (-η) (by linarith), ha η (1 / 2) hη1.le]).trans ?_
   refine (show _ ≤ 2 * (2 * (N : ℝ) * η)⁻¹ by gcongr).trans_eq ?_
   field_simp
private lemma yy {G : ℝ → ℂ} {P : ℝ} (hP : 0 < P)
 (h4 : Function.Periodic G P) (h5 : ∀ a b : ℝ, IntervalIntegrable G volume a b) (a : ℝ) :
 ∫ z in a..(a + P), G z = ∫ z in (0 : ℝ)..P, G z := by
 set k : ℤ := ⌊a / P⌋; set u : ℝ := a - (k : ℝ) * P
 have h8 : 0 ≤ u := by simp only [u, sub_nonneg]; exact (le_div_iff₀ hP).mp (Int.floor_le (a / P))
 have h7 : u ≤ P := by
  have h6 : a / P < (k : ℝ) + 1 := Int.lt_floor_add_one (a / P); have := (div_lt_iff₀ hP).mp h6
  simp only [u]; linarith
 have h2 : ∀ z : ℝ, G (z + (k : ℝ) * P) = G z := fun z => by simpa [mul_comm] using h4.int_mul k z
 have h0 : ∫ z in u..(u + P), G z = ∫ z in a..(a + P), G z := by
  have h := intervalIntegral.integral_comp_add_right G ((k : ℝ) * P) (a := u) (b := u + P)
  simp_rw [h2] at h
  have e1 : u + (k : ℝ) * P = a := by simp [u]
  have e2 : u + P + (k : ℝ) * P = a + P := by simp [u]; ring
  rwa [e1, e2] at h
 have h1 : ∫ z in (0 : ℝ)..u, G z = ∫ z in P..(u + P), G z := by
  have h := intervalIntegral.integral_comp_add_right G P (a := (0 : ℝ)) (b := u)
  have h3 : (fun z : ℝ => G (z + P)) = G := funext h4; rw [h3] at h
  have e1 : (0 : ℝ) + P = P := zero_add P
  rwa [e1] at h
 rw [← h0, ← iai (h5 u P) (h5 P (u + P)), ← h1, add_comm, iai (h5 0 u) (h5 u P)]
private lemma yN (N : ℕ) (hN : 1 ≤ N) (F : ℝ → ℂ)
 (hf : Measurable F) (hb : ∀ y : ℝ, ‖F y‖ ≤ 1)
 {P : ℝ} (hP : 0 < P) (hg : ∀ z : ℝ, F (z + P) = F z) (y : ℝ) :
 ∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (zh N α : ℂ) * F (y - P * α) =
  ∑ j ∈ fI (-((N : ℤ) - 1)) ((N : ℤ) - 1), ((zi N j : ℂ) * ((P : ℂ)⁻¹ * ∫ z in (0 : ℝ)..P,
    F z * uC (-((j : ℝ) * z / P)))) * uC ((j : ℝ) * y / P) := by
 have h2 : ∀ (a b : ℝ) (j : ℤ),
  IntervalIntegrable (fun z : ℝ => F z * uC (-((j : ℝ) * z / P))) volume a b := by
  intro a b j; refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ))) ?_ ?_
  · exact (hf.mul (z7.measurable.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul, z5, mul_one]; exact hb z
 simp_rw [wO N hN, sum_mul]; rw [intervalIntegral.integral_finsetSum]
 · refine scg rfl fun j _ => ?_
   simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul]
   have h3 : ∀ α : ℝ, uC ((j : ℝ) * α) * F (y - P * α) = uC ((j : ℝ) * y / P) *
    (F (y - P * α) * uC (-((j : ℝ) * (y - P * α) / P))) := by
    intro α; rw [mul_left_comm (unitChar ((j : ℝ) * y / P)) (F (y - P * α)), ← zc]
    rw [mul_comm (F (y - P * α))]; congr 2
    field_simp; ring
   simp_rw [h3, intervalIntegral.integral_const_mul]
   set G : ℝ → ℂ := fun z => F z * uC (-((j : ℝ) * z / P))
   have h4 : Function.Periodic G P := by
    intro z; simp only [G, hg z]; congr 1
    have h8 : -((j : ℝ) * (z + P) / P) = -((j : ℝ) * z / P) + ((-j : ℤ) : ℝ) := by
     have h9 : P ≠ 0 := hP.ne'; push_cast; field_simp [h9]; ring
    rw [h8, zw]
   have ha : ∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (y - P * α) =
    (P : ℂ)⁻¹ * ∫ z in (0 : ℝ)..P, G z := by
    have h1 : (fun α : ℝ => G (y - P * α)) = (fun α : ℝ => G ((-P) * α + y)) := by
     ext α; congr 1; ring
    have h5 := intervalIntegral.integral_comp_mul_add (fun z => G z)
     (neg_ne_zero.mpr hP.ne') y (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    rw [h1, h5]; have h6 : -P * -(1 / 2 : ℝ) + y = y + P / 2 := by ring
    have h7 : -P * (1 / 2 : ℝ) + y = y - P / 2 := by ring
    rw [h6, h7, integral_symm (y - P / 2) (y + P / 2), smul_neg, inv_neg, neg_smul, neg_neg]
    have hh : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b => h2 a b j
    have h0 : ∫ z in (y - P / 2)..(y + P / 2), G z = ∫ z in (0 : ℝ)..P, G z := by
     have h := yy hP h4 hh (y - P / 2); have he : y - P / 2 + P = y + P / 2 := by ring
     rwa [he] at h
    rw [h0, Complex.real_smul, Complex.ofReal_inv]
   change (zi N j : ℂ) *
    (uC ((j : ℝ) * y / P) * ∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (y - P * α)) = _
   rw [ha]; ring
 · intro j _
   refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := |zi N j|)) ?_ ?_
   · exact (((continuous_const.mul (z7.comp (by fun_prop))).measurable.mul
      (hf.comp (by fun_prop)))).aestronglyMeasurable
   · filter_upwards with α
     rw [norm_mul, norm_mul, Complex.norm_real, norm_eq_abs, z5, mul_one]
     exact mlo (abs_nonneg _) (hb _)
private noncomputable def zk (μ : ℕ) (θ : ℝ) (y : ℝ) : ℂ := zC θ (zf μ ⌊y⌋)
private lemma yu : Measurable (fun x : ℝ => (⌊x⌋ : ℤ)) := by
 refine measurable_to_countable' fun z => ?_
 have h0 : (fun x : ℝ => ⌊x⌋) ⁻¹' ({z} : Set ℤ) = Ico (z : ℝ) ((z : ℝ) + 1) := by ext x; simp
 rw [h0]; exact measurableSet_Ico
private lemma zU (μ : ℕ) (θ : ℝ) : Measurable (zk μ θ) :=
 (measurable_of_countable (fun n => zC θ (zf μ n))).comp yu
private lemma zG (μ : ℕ) (θ y : ℝ) : ‖zk μ θ y‖ = 1 := z5 _
private lemma wZ (μ : ℕ) (θ y : ℝ) :
 zk μ θ (y + (2 : ℝ) ^ μ) = zk μ θ y := by
 unfold zk zf
 have h0 : ⌊y + (2 : ℝ) ^ μ⌋ = ⌊y⌋ + (2 : ℤ) ^ μ := by
  simpa using Int.floor_add_intCast y ((2 : ℤ) ^ μ)
 change zC θ ((⌊y + (2 : ℝ) ^ μ⌋ % (2 : ℤ) ^ μ).toNat) = zC θ ((⌊y⌋ % (2 : ℤ) ^ μ).toNat)
 rw [h0, Int.add_emod_right]
private lemma y4 {y δ : ℝ} (hδ : |δ| < z0 y) :
 ⌊y - δ⌋ = ⌊y⌋ := by
 have h3 : 0 < z0 y := lt_of_le_of_lt (abs_nonneg δ) hδ
 have h1 : z0 y ≤ y - (⌊y⌋ : ℝ) := by
  have := ze y ⌊y⌋
  rwa [aon (Int.sub_floor_div_mul_nonneg y zero_lt_one |> fun _ =>
   sub_nonneg.mpr (Int.floor_le y))] at this
 have h2 : z0 y ≤ ((⌊y⌋ + 1 : ℤ) : ℝ) - y := by
  have := ze y (⌊y⌋ + 1)
  have h0 : y < ((⌊y⌋ + 1 : ℤ) : ℝ) := by push_cast; exact Int.lt_floor_add_one y
  rw [abs_of_neg (sub_neg.mpr h0), neg_sub] at this; exact this
 rw [abs_lt] at hδ; rw [Int.floor_eq_iff]; push_cast at h2 ⊢
 constructor <;> linarith
private noncomputable def yz (μ : ℕ) (h : ℕ) (t : ℤ) : ℂ :=
 ∫ v in (0 : ℝ)..(1 : ℝ), uC (-(((t : ℝ) + (h : ℝ) / (2 : ℝ) ^ μ) * v))
private noncomputable def zd (t : ℤ) : ℝ := if t = 0 ∨ t = -1 then 1
 else if 0 < t then (t : ℝ)⁻¹
 else ((-(t + 1) : ℤ) : ℝ)⁻¹
private lemma zx (t : ℤ) : 0 ≤ zd t := by
 unfold zd
 split_ifs with h1 h2
 · norm_num
 · positivity
 · have : (0 : ℤ) < -(t + 1) := by omega
   positivity
private lemma v7 (μ h : ℕ) (hh : h < 2 ^ μ) (t : ℤ) :
 ‖yz μ h t‖ ≤ zd t := by
 have hβ0 : (0 : ℝ) ≤ (h : ℝ) / (2 : ℝ) ^ μ := dvn (ncn h) (p2n μ)
 have hβ1 : (h : ℝ) / (2 : ℝ) ^ μ < 1 := by rw [div_lt_one (p2p _)]; exact_mod_cast hh
 have h3 : ‖yz μ h t‖ ≤ 1 := by
  unfold yz
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  simp [z5]
 unfold zd
 split_ifs with h01 hpos
 · exact h3
 · set γ : ℝ := (t : ℝ) + (h : ℝ) / (2 : ℝ) ^ μ
   have hg : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hpos
   have hγpos : 0 < γ := by dsimp [γ]; linarith
   have hγge : (t : ℝ) ≤ γ := by dsimp [γ]; linarith
   set c : ℂ := -(2 * π * γ * cI)
   have hc : c ≠ 0 := by simp [c, pi_ne_zero, hγpos.ne', Complex.I_ne_zero]
   have h7 : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
    HasDerivAt (fun s : ℝ => c⁻¹ * uC (-(γ * s))) (uC (-(γ * v))) v := by
    intro v _
    have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c v := by
     simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul c
    have h2 := h1.cexp.const_mul c⁻¹
    have hb : (fun s : ℝ => c⁻¹ * cE (c * (s : ℂ))) = (fun s : ℝ => c⁻¹ * uC (-(γ * s))) := by
     ext s; unfold uC unitChar; congr 2; simp [c]; ring
    rw [hb] at h2
    have h8 : cE (c * (v : ℂ)) = uC (-(γ * v)) := by unfold uC unitChar; congr 1; simp [c]; ring
    have ha : c⁻¹ * (cE (c * (v : ℂ)) * c) = uC (-(γ * v)) := by
     rw [h8, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rwa [ha] at h2
   have h9 : IntervalIntegrable (fun v : ℝ => uC (-(γ * v))) volume 0 1 :=
    (z7.comp (by fun_prop)).intervalIntegrable 0 1
   unfold yz; change ‖∫ v in (0 : ℝ)..(1 : ℝ), uC (-(γ * v))‖ ≤ _
   rw [integral_eq_sub_of_hasDerivAt h7 h9, ← mul_sub, norm_mul, norm_inv]
   have h6 : ‖c‖ = 2 * π * γ := by simp [c, aop pi_pos, aop hγpos, mul_assoc]
   rw [h6]
   have he : ‖uC (-(γ * 1)) - uC (-(γ * 0))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [z5, z5]; exact one_add_one_eq_two.le)
   have hf : (1 : ℝ) ≤ π := by linarith [two_le_pi]
   refine (show _ ≤ (2 * π * γ)⁻¹ * 2 by gcongr).trans ?_
   refine (show _ = (π * γ)⁻¹ by field_simp).trans_le ?_
   refine (show _ ≤ (1 * (t : ℝ))⁻¹ by gcongr).trans_eq ?_
   simp
 · have h4 : t ≤ -2 := by omega
   set γ : ℝ := (t : ℝ) + (h : ℝ) / (2 : ℝ) ^ μ; have h0 : (0 : ℤ) < -(t + 1) := by omega
   have h5 : (1 : ℝ) ≤ ((-(t + 1) : ℤ) : ℝ) := by exact_mod_cast h0
   have hγneg : γ < 0 := by
    have : (t : ℝ) ≤ -2 := by exact_mod_cast h4
    dsimp [γ]; linarith
   have hγabs : ((-(t + 1) : ℤ) : ℝ) ≤ |γ| := by
    rw [abs_of_neg hγneg]; dsimp [γ]; push_cast; linarith
   set c : ℂ := -(2 * π * γ * cI)
   have hc : c ≠ 0 := by simp [c, pi_ne_zero, hγneg.ne, Complex.I_ne_zero]
   have h7 : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
    HasDerivAt (fun s : ℝ => c⁻¹ * uC (-(γ * s))) (uC (-(γ * v))) v := by
    intro v _
    have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c v := by
     simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul c
    have h2 := h1.cexp.const_mul c⁻¹
    have hb : (fun s : ℝ => c⁻¹ * cE (c * (s : ℂ))) = (fun s : ℝ => c⁻¹ * uC (-(γ * s))) := by
     ext s; unfold uC unitChar; congr 2; simp [c]; ring
    rw [hb] at h2
    have h8 : cE (c * (v : ℂ)) = uC (-(γ * v)) := by unfold uC unitChar; congr 1; simp [c]; ring
    have ha : c⁻¹ * (cE (c * (v : ℂ)) * c) = uC (-(γ * v)) := by
     rw [h8, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rwa [ha] at h2
   have h9 : IntervalIntegrable (fun v : ℝ => uC (-(γ * v))) volume 0 1 :=
    (z7.comp (by fun_prop)).intervalIntegrable 0 1
   unfold yz; change ‖∫ v in (0 : ℝ)..(1 : ℝ), uC (-(γ * v))‖ ≤ _
   rw [integral_eq_sub_of_hasDerivAt h7 h9, ← mul_sub, norm_mul, norm_inv]
   have h6 : ‖c‖ = 2 * π * |γ| := by simp [c, aop pi_pos, mul_assoc]
   rw [h6]
   have he : ‖uC (-(γ * 1)) - uC (-(γ * 0))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [z5, z5]; exact one_add_one_eq_two.le)
   have hf : (1 : ℝ) ≤ π := by linarith [two_le_pi]
   refine (show _ ≤ (2 * π * |γ|)⁻¹ * 2 by gcongr).trans ?_
   refine (show _ = (π * |γ|)⁻¹ by field_simp).trans_le ?_
   refine (show _ ≤ (1 * ((-(t + 1) : ℤ) : ℝ))⁻¹ by gcongr).trans_eq ?_
   simp
private lemma zD (K : ℕ) (hK : 1 ≤ K) :
 ∑ k ∈ fI 1 K, ((k : ℝ)⁻¹) ≤ 1 + log (K : ℝ) := by
 induction K with
 | zero => omega
 | succ K ih =>
  rcases eq_or_ne K 0 with rfl | hKne
  · simp
  · have h5 : 1 ≤ K := by omega
    have h0 : fI 1 (K + 1) = insert (K + 1) (fI 1 K) := by
     ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h0, sum_insert (by simp)]
    have h4 : ((K + 1 : ℕ) : ℝ)⁻¹ ≤ log ((K + 1 : ℕ) : ℝ) - log (K : ℝ) := by
     have h6 : (0 : ℝ) < (K : ℝ) := ncp (by omega)
     have h1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := ncp (Nat.succ_pos K)
     have h2 : log ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤ (K : ℝ) / ((K + 1 : ℕ) : ℝ) - 1 :=
      log_le_sub_one_of_pos (by positivity)
     rw [log_div h6.ne' h1.ne'] at h2
     have : 1 - (K : ℝ) / ((K + 1 : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ)⁻¹ := by
      have h3 : ((K + 1 : ℕ) : ℝ) ≠ 0 := h1.ne'; field_simp [h3]; push_cast; ring
     linarith
    linarith [ih h5]
private lemma v9 (k : ℕ) (hk : 1 ≤ k) :
 ∑ t ∈ fO (-(2 ^ k : ℤ)) (2 ^ k : ℤ), zd t ≤ 4 + 2 * (k : ℝ) := by
 set T : ℕ := 2 ^ k; have hT : 2 ≤ T := n2r hk
 have h0 : ∑ t ∈ fI (1 : ℤ) ((T : ℤ) - 1), zd t ≤ 1 + log (T : ℝ) := by
  have h7 : ∑ t ∈ fI (1 : ℤ) ((T : ℤ) - 1), zd t = ∑ n ∈ fI 1 (T - 1), ((n : ℝ)⁻¹) := by
   refine sum_bij (fun t _ => t.toNat) ?_ ?_ ?_ ?_
   · intro t ht; rw [mem_Icc] at ht ⊢; omega
   · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
   · intro n hn; rw [mem_Icc] at hn
     exact ⟨(n : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast n⟩
   · intro t ht; rw [mem_Icc] at ht
     unfold zd; rw [if_neg (by omega), if_pos (by omega)]
     have : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
     exact_mod_cast congr_arg (fun z : ℤ => (z : ℝ)⁻¹) this.symm
  rw [h7]; refine (show _ ≤ 1 + log ((T - 1 : ℕ) : ℝ) from zD (T - 1) (by omega)).trans ?_
  have h1 : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := ncp (by omega)
  have h2 : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T 1)
  linarith [log_le_log h1 h2]
 have h3 : ∑ t ∈ fI (-(T : ℤ)) (-2 : ℤ), zd t ≤ 1 + log (T : ℝ) := by
  have h7 : ∑ t ∈ fI (-(T : ℤ)) (-2 : ℤ), zd t = ∑ n ∈ fI 1 (T - 1), ((n : ℝ)⁻¹) := by
   refine sum_bij (fun t _ => (-(t + 1)).toNat) ?_ ?_ ?_ ?_
   · intro t ht; rw [mem_Icc] at ht ⊢; omega
   · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
   · intro n hn; rw [mem_Icc] at hn
     refine ⟨-((n : ℤ) + 1), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
   · intro t ht; rw [mem_Icc] at ht
     unfold zd; rw [if_neg (by omega), if_neg (by omega)]
     have : ((-(t + 1)).toNat : ℤ) = -(t + 1) := Int.toNat_of_nonneg (by omega)
     exact_mod_cast congr_arg (fun z : ℤ => (z : ℝ)⁻¹) this.symm
  rw [h7]; exact (zD (T - 1) (by omega)).trans
   (by
    have h1 : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := ncp (by omega)
    have h2 : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T 1)
    linarith [log_le_log h1 h2])
 have h4 : ∑ t ∈ fO (-(T : ℤ)) (T : ℤ), zd t =
  (∑ t ∈ fI (-(T : ℤ)) (-2 : ℤ), zd t) + zd (-1) + zd 0 +
   (∑ t ∈ fI (1 : ℤ) ((T : ℤ) - 1), zd t) := by
  have h1 : fO (-(T : ℤ)) (T : ℤ) = fI (-(T : ℤ)) (-2 : ℤ) ∪ (insert (-1 : ℤ) (insert (0 : ℤ)
    (fI (1 : ℤ) ((T : ℤ) - 1)))) := by
   ext t; simp only [mem_Ico, mem_union, mem_Icc, mem_insert]; omega
  rw [h1, sum_union, sum_insert, sum_insert]
  · ring
  · simp
  · simp
  · rw [disjoint_left]
    intro t h8 h9; simp only [mem_Icc, mem_insert] at h8 h9; omega
 have hf : zd (-1) = 1 := by simp [zd]
 have he : zd 0 = 1 := by simp [zd]
 have h5 : log (T : ℝ) ≤ (k : ℝ) := by
  have : (T : ℝ) = (2 : ℝ) ^ k := by simp only [T, Nat.cast_pow, Nat.cast_ofNat]
  rw [this, log_pow]
  exact mlo (ncn k) (by linarith [log_le_sub_one_of_pos two_pos])
 change ∑ t ∈ fO (-(T : ℤ)) (T : ℤ), zd t ≤ _; linarith
private noncomputable def yj (μ T : ℕ) (θ : ℝ) (h : ℕ) (t : ℤ) : ℂ :=
 if (h : ℤ) + (2 : ℤ) ^ μ * t = -((2 ^ μ * T : ℕ) : ℤ) then 0
 else (zi (2 ^ μ * T) ((h : ℤ) + (2 : ℤ) ^ μ * t) : ℂ) * z9 μ θ h * yz μ h t
private noncomputable def zg (μ T : ℕ) (θ y : ℝ) : ℂ := ∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
 (zh (2 ^ μ * T) α : ℂ) * zk μ θ (y - (2 : ℝ) ^ μ * α)
private lemma zZ (μ T : ℕ) (hT : 1 ≤ T) (θ : ℝ) {h : ℕ} (hh : h < 2 ^ μ)
 {t : ℤ} (ht : t ∈ fO (-(T : ℤ)) (T : ℤ)) :
 ‖yj μ T θ h t‖ ≤ ‖z9 μ θ h‖ * zd t := by
 unfold yj
 split_ifs with heq
 · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (zx t)
 · rw [norm_mul, norm_mul, Complex.norm_real, norm_eq_abs]
   rw [mem_Ico] at ht; set N : ℕ := 2 ^ μ * T; set u : ℤ := (h : ℤ) + (2 : ℤ) ^ μ * t
   have h0 : |u| ≤ (N : ℤ) := by
    have h1 : -((N : ℤ)) ≤ u := by
     have : (N : ℤ) = (2 : ℤ) ^ μ * (T : ℤ) := by
      simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
     have hm := iml ht.1 (pow_nonneg zero_le_two μ); rw [mul_neg] at hm; dsimp only [u]; omega
    have h2 : u < (N : ℤ) := by
     have : (N : ℤ) = (2 : ℤ) ^ μ * (T : ℤ) := by
      simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
     have : (h : ℤ) < (2 : ℤ) ^ μ := by exact_mod_cast hh
     have hm := iml (show t + 1 ≤ (T : ℤ) from ht.2) (pow_nonneg zero_le_two μ)
     rw [mul_add, mul_one] at hm; dsimp only [u]; omega
    exact abs_le.mpr ⟨h1, h2.le⟩
   have h3 : 0 ≤ zi N u := by
    unfold zi; rw [sub_nonneg, dlo (ncp (Nat.mul_pos (n2p _) (by omega)))]; exact_mod_cast h0
   have h4 : zi N u ≤ 1 := by
    unfold zi
    have : (0 : ℝ) ≤ (|u| : ℝ) / (N : ℝ) := dvn (by exact_mod_cast abs_nonneg u) (ncn N)
    linarith
   rw [aon h3]
   refine (show _ ≤ 1 * ‖z9 μ θ h‖ * zd t by
    refine mul_le_mul (mlr h4 (norm_nonneg _))
     (v7 μ h hh t) (norm_nonneg _) (by positivity)).trans_eq ?_
   ring
private lemma yO (μ T : ℕ) (hT : 1 ≤ T) (θ y : ℝ) :
 zg μ T θ y = ∑ h ∈ range (2 ^ μ), ∑ t ∈ fO (-(T : ℤ)) (T : ℤ), yj μ T θ h t *
  uC ((((h : ℤ) + (2 : ℤ) ^ μ * t : ℤ) : ℝ) * y / (2 : ℝ) ^ μ) := by
 set N : ℕ := 2 ^ μ * T; have hN : 1 ≤ N := Nat.mul_pos (n2p _) (by omega); unfold zg
 rw [yN N hN (zk μ θ) (zU μ θ) (fun z => (zG μ θ z).le) (p2p μ) (wZ μ θ) y]
 have h4 : ∀ (h : ℕ), h < 2 ^ μ → ∀ (t : ℤ),
  ((2 : ℝ) ^ μ : ℂ)⁻¹ * (∫ z in (0 : ℝ)..((2 : ℝ) ^ μ), zk μ θ z *
   uC (-((((h : ℤ) + (2 : ℤ) ^ μ * t : ℤ) : ℝ) * z / (2 : ℝ) ^ μ))) = z9 μ θ h * yz μ h t := by
  intro h hh t; set u : ℤ := (h : ℤ) + (2 : ℤ) ^ μ * t
  have h0 : ∀ a b : ℝ, IntervalIntegrable (fun z : ℝ =>
   zk μ θ z * uC (-((u : ℝ) * z / (2 : ℝ) ^ μ))) volume a b := by
   intro a b; refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ))) ?_ ?_
   · exact ((zU μ θ).mul (z7.measurable.comp (by fun_prop))).aestronglyMeasurable
   · filter_upwards with z; simp [zG, z5]
  have h3 : ∀ K : ℕ, ∫ z in (0 : ℝ)..(K : ℝ), zk μ θ z * uC (-((u : ℝ) * z / (2 : ℝ) ^ μ)) =
   ∑ n ∈ range K, ∫ z in (n : ℝ)..((n + 1 : ℕ) : ℝ),
    zk μ θ z * uC (-((u : ℝ) * z / (2 : ℝ) ^ μ)) := by
   intro K
   induction K with
   | zero => simp
   | succ K ih =>
    rw [sum_range_succ, ← ih, iai (h0 0 K) (h0 K ((K + 1 : ℕ) : ℝ))]
  have h5 : ((2 ^ μ : ℕ) : ℝ) = (2 : ℝ) ^ μ := by push_cast; rfl
  have hy := h3 (2 ^ μ); rw [h5] at hy; rw [hy]
  have h6 : ∀ n ∈ range (2 ^ μ), ∫ z in (n : ℝ)..((n + 1 : ℕ) : ℝ),
   zk μ θ z * uC (-((u : ℝ) * z / (2 : ℝ) ^ μ)) =
   zC θ n * uC (-((h : ℝ) * (n : ℝ) / (2 : ℝ) ^ μ)) * yz μ h t := by
   intro n hn; have he : n < 2 ^ μ := mrp hn; have hx := intervalIntegral.integral_comp_add_right
    (fun z : ℝ => zk μ θ z * uC (-((u : ℝ) * z / (2 : ℝ) ^ μ))) (n : ℝ)
    (a := 0) (b := 1)
   simp only [zero_add, show (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at hx
   rw [← hx, intervalIntegral.integral_of_le zero_le_one]
   have hE : ∀ᵐ v ∂(volume.restrict (Ioc (0 : ℝ) 1)),
    zk μ θ (v + (n : ℝ)) * uC (-((u : ℝ) * (v + (n : ℝ)) / (2 : ℝ) ^ μ)) =
    (zC θ n * uC (-((h : ℝ) * (n : ℝ) / (2 : ℝ) ^ μ))) *
     uC (-(((t : ℝ) + (h : ℝ) / (2 : ℝ) ^ μ) * v)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hf : ∀ᵐ v ∂volume, v ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hf] with v hv hmem
    have hF : v < 1 := lt_of_le_of_ne hmem.2 hv
    have hB : ⌊v + (n : ℝ)⌋ = (n : ℤ) := by
     rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith [hmem.1], by linarith⟩
    have hD : zk μ θ (v + (n : ℝ)) = zC θ n := by
     unfold zk zf
     have hC : (n : ℤ) < (2 : ℤ) ^ μ := by
      have : (n : ℤ) < ((2 ^ μ : ℕ) : ℤ) := Int.ofNat_lt.mpr he; simpa using this
     change zC θ ((⌊v + (n : ℝ)⌋ % (2 : ℤ) ^ μ).toNat) = zC θ n
     rw [hB, Int.emod_eq_of_lt (Int.natCast_nonneg n) hC, Int.toNat_natCast]
    rw [hD, mul_assoc]; congr 1; rw [← zc]; have hi : (2 : ℝ) ^ μ ≠ 0 := (p2p _).ne'
    have : -((u : ℝ) * (v + (n : ℝ)) / (2 : ℝ) ^ μ) = (-((h : ℝ) * (n : ℝ) / (2 : ℝ) ^ μ) +
     -(((t : ℝ) + (h : ℝ) / (2 : ℝ) ^ μ) * v)) + ((-(t * (n : ℤ)) : ℤ) : ℝ) := by
     simp only [u]; push_cast; field_simp; ring
    rw [this, zw]
   rw [integral_congr_ae hE, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]; rfl
  rw [sum_congr rfl h6, ← sum_mul, ← mul_assoc]; rfl
 rw [← sum_product']; set hA := fI (-((N : ℤ) - 1)) ((N : ℤ) - 1)
 set hl := (range (2 ^ μ) ×ˢ fO (-(T : ℤ)) (T : ℤ)).filter
  (fun p => (p.1 : ℤ) + (2 : ℤ) ^ μ * p.2 ≠ -((N : ℤ)))
 have h7 : ∑ p ∈ range (2 ^ μ) ×ˢ fO (-(T : ℤ)) (T : ℤ), yj μ T θ p.1 p.2 *
  uC ((((p.1 : ℤ) + (2 : ℤ) ^ μ * p.2 : ℤ) : ℝ) * y / (2 : ℝ) ^ μ) = ∑ p ∈ hl, yj μ T θ p.1 p.2 *
   uC ((((p.1 : ℤ) + (2 : ℤ) ^ μ * p.2 : ℤ) : ℝ) * y / (2 : ℝ) ^ μ) := by
  symm
  refine sum_subset (filter_subset _ _) fun p hp hnp => ?_
  have hs : (p.1 : ℤ) + (2 : ℤ) ^ μ * p.2 = -((N : ℤ)) := by
   simp only [hl, mem_filter, hp, true_and, not_not] at hnp; exact hnp
  simp [yj, N, hs]
 rw [h7]; symm; refine sum_bij (fun p _ => (p.1 : ℤ) + (2 : ℤ) ^ μ * p.2) ?_ ?_ ?_ ?_
 · intro p hp
   rcases mfp hp with ⟨hw, hq⟩; rcases mpp hw with ⟨hh, ht⟩
   rw [mem_range] at hh; rw [mem_Ico] at ht
   have hM : (0 : ℤ) < (2 : ℤ) ^ μ := pow_pos zero_lt_two _
   have hz : (N : ℤ) = (2 : ℤ) ^ μ * (T : ℤ) := by
    simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
   have hI : (p.1 : ℤ) < (2 : ℤ) ^ μ := by exact_mod_cast hh
   have hG : -((N : ℤ)) ≤ (p.1 : ℤ) + (2 : ℤ) ^ μ * p.2 := by
    have hm := iml ht.1 hM.le; rw [mul_neg] at hm; omega
   have hJ : (p.1 : ℤ) + (2 : ℤ) ^ μ * p.2 < (N : ℤ) := by
    have hm := iml (show p.2 + 1 ≤ (T : ℤ) from ht.2) hM.le; rw [mul_add, mul_one] at hm; omega
   exact mem_Icc.mpr ⟨by omega, by omega⟩
 · intro hj hm hk ho hs
   have hK : (hj.1 : ℤ) < (2 : ℤ) ^ μ := by exact_mod_cast mrp (mpp (mfp hm).1).1
   have hH : (hk.1 : ℤ) < (2 : ℤ) ^ μ := by exact_mod_cast mrp (mpp (mfp ho).1).1
   have ht : hj.2 = hk.2 := by
    by_contra hq
    rcases lt_or_gt_of_ne hq with h | h
    · have hm := iml (show hj.2 + 1 ≤ hk.2 from h) (pow_nonneg zero_le_two μ)
      rw [mul_add, mul_one] at hm; omega
    · have hm := iml (show hk.2 + 1 ≤ hj.2 from h) (pow_nonneg zero_le_two μ)
      rw [mul_add, mul_one] at hm; omega
   have hh : hj.1 = hk.1 := by rw [ht] at hs; omega
   exact Prod.ext hh ht
 · intro u hu
   rw [mem_Icc] at hu; set M : ℤ := (2 : ℤ) ^ μ; have hM : 0 < M := pow_pos zero_lt_two μ
   have hz : (N : ℤ) = M * (T : ℤ) := by simp [N, M]
   set h := (u.emod M).toNat; set t := u.ediv M
   have hr : (h : ℤ) = u.emod M := Int.toNat_of_nonneg (Int.emod_nonneg u hM.ne')
   have h8 : (h : ℤ) + M * t = u := by rw [hr, add_comm]; exact Int.mul_ediv_add_emod u M
   have h9 : h < 2 ^ μ := by
    have ha : (h : ℤ) < M := by rw [hr]; exact Int.emod_lt_of_pos u hM
    have hg : M = ((2 ^ μ : ℕ) : ℤ) := by simp [M]
    rw [hg] at ha; exact Int.ofNat_lt.mp ha
   have hb : -(T : ℤ) ≤ t := by
    by_contra hlt; push Not at hlt
    have hm := iml (show t + 1 ≤ -(T : ℤ) by omega) hM.le
    have h2 : (h : ℤ) < M := by rw [hr]; exact Int.emod_lt_of_pos u hM
    rw [mul_add, mul_one, mul_neg] at hm; omega
   have hd : t < (T : ℤ) := by
    by_contra hge; push Not at hge; have hm := iml hge hM.le; omega
   refine ⟨(h, t), mfm ⟨mem_product.mpr
    ⟨mrm h9, mem_Ico.mpr ⟨hb, hd⟩⟩, by linarith [hu.1]⟩, h8⟩
 · intro p hp
   rcases mfp hp with ⟨hw, hq⟩; have hh : p.1 < 2 ^ μ := mrp (mpp hw).1; unfold yj; rw [if_neg hq]
   have hc := h4 p.1 hh p.2
   have h1 : (((2 : ℂ) ^ μ)⁻¹ * ∫ z in (0 : ℝ)..(2 : ℝ) ^ μ,
    zk μ θ z * uC (-((((p.1 : ℤ) + (2 : ℤ) ^ μ * p.2 : ℤ) : ℝ) * z /
     (2 : ℝ) ^ μ))) = z9 μ θ p.1 * yz μ p.1 p.2 := by simpa using hc
   rw [mul_assoc (zi N ((p.1 : ℤ) + (2 : ℤ) ^ μ * p.2) : ℂ), ← h1]; push_cast; ring
private lemma zn (μ T : ℕ) (hT : 1 ≤ T) (θ y : ℝ) :
 ‖zg μ T θ y‖ ≤ 1 :=
 (zz (2 ^ μ * T) (Nat.mul_pos (n2p _) (by omega)) (zk μ θ) (zU μ θ) (fun z => (zG μ θ z).le)
  ((2 : ℝ) ^ μ) y).1
private lemma y0 (μ r : ℕ) (hr : 2 ≤ r) (θ y : ℝ)
 (hy : ((2 : ℝ) ^ r)⁻¹ ≤ z0 y) :
 ‖zg μ (2 ^ (3 * r)) θ y - zk μ θ y‖ ≤ ((2 : ℝ) ^ (2 * r))⁻¹ := by
 set N : ℕ := 2 ^ μ * 2 ^ (3 * r); have hN : 1 ≤ N := Nat.mul_pos (n2p _) (n2p _)
 set η : ℝ := ((2 : ℝ) ^ (μ + r))⁻¹; have hη0 : 0 < η := by positivity
 have hη1 : η < 1 / 2 := by
  have : (2 : ℝ) < (2 : ℝ) ^ (μ + r) := by
   have : 1 < μ + r := by omega
   exact_mod_cast Nat.lt_pow_self (by omega : 1 < 2) |> fun _ =>
    Nat.pow_lt_pow_right (by omega : 1 < 2) this
  dsimp [η]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
 have h0 : ∀ α : ℝ, |α| < η → zk μ θ (y - (2 : ℝ) ^ μ * α) = zk μ θ y := by
  intro α hα; unfold zk; congr 2
  apply y4
  rw [abs_mul, aop (p2p μ)]; refine (show _ < (2 : ℝ) ^ μ * η by gcongr).trans_le ?_
  refine (show _ = ((2 : ℝ) ^ r)⁻¹ by simp [η, pow_add]; field_simp).trans_le ?_
  exact hy
 have hb := (zz N hN (zk μ θ) (zU μ θ) (fun z => (zG μ θ z).le) ((2 : ℝ) ^ μ) y).2 hη0 hη1 h0
 have h1 : (N : ℝ) = (2 : ℝ) ^ μ * (2 : ℝ) ^ r * (2 : ℝ) ^ (2 * r) := by
  simp only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show 3 * r = r + 2 * r by ring, pow_add, ← mul_assoc]
 have hηcast : η = ((2 : ℝ) ^ μ * (2 : ℝ) ^ r)⁻¹ := by simp only [η, pow_add]
 have h2 : ((N : ℝ) * η)⁻¹ = ((2 : ℝ) ^ (2 * r))⁻¹ := by rw [h1, hηcast]; field_simp
 exact hb.trans_eq h2
private noncomputable def zo (x : ℝ) : ℂ := if x - (⌊x⌋ : ℝ) < 1 / 2 then -1 else 1
private lemma zI : Measurable zo := by
 unfold zo
 exact Measurable.ite (measurableSet_lt (measurable_id.sub
  ((measurable_of_countable _).comp yu)) measurable_const)
  measurable_const measurable_const
private lemma y5 (x : ℝ) : ‖zo x‖ = 1 := by unfold zo; split_ifs <;> simp
private lemma v1 (x : ℝ) : zo (x + 1) = zo x := by
 unfold zo; have : ⌊x + 1⌋ = ⌊x⌋ + 1 := Int.floor_add_one x; rw [this]; push_cast
 have h0 : x + 1 - ((⌊x⌋ : ℝ) + 1) = x - (⌊x⌋ : ℝ) := by ring
 rw [h0]
private lemma v2 (x : ℝ) : zo (x + 1 / 2) = -zo x := by
 unfold zo; set f := x - (⌊x⌋ : ℝ); have h1 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le x)
 have h2 : f < 1 := by linarith [Int.lt_floor_add_one x]
 by_cases h : f < 1 / 2
 · rw [if_pos h]
   have h0 : ⌊x + 1 / 2⌋ = ⌊x⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
   rw [h0, if_neg (by linarith)]; simp
 · rw [if_neg h]
   have h0 : ⌊x + 1 / 2⌋ = ⌊x⌋ + 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
   rw [h0]; push_cast; rw [if_pos (by linarith)]
private lemma wG (j n : ℕ) :
 zo ((n : ℝ) / (2 : ℝ) ^ (j + 1)) = (zl j n : ℂ) := by
 unfold zo zl; set q := n / 2 ^ (j + 1); set r := n % 2 ^ (j + 1)
 have hn : n = q * 2 ^ (j + 1) + r := by
  have := Nat.div_add_mod n (2 ^ (j + 1)); dsimp [q, r]; linarith
 have hr : r < 2 ^ (j + 1) := Nat.mod_lt _ (n2p _)
 have h0 : (n : ℝ) / (2 : ℝ) ^ (j + 1) = (q : ℝ) + (r : ℝ) / (2 : ℝ) ^ (j + 1) := by
  conv_lhs => rw [hn]
  push_cast; field_simp
 have h3 : (0 : ℝ) ≤ (r : ℝ) / (2 : ℝ) ^ (j + 1) := dvn (ncn r) (p2n _)
 have h4 : (r : ℝ) / (2 : ℝ) ^ (j + 1) < 1 := by rw [div_lt_one (p2p _)]; exact_mod_cast hr
 have h9 : ⌊(n : ℝ) / (2 : ℝ) ^ (j + 1)⌋ = (q : ℤ) := by
  rw [h0, Int.floor_eq_iff]; push_cast; constructor <;> linarith
 have h5 : (n / 2 ^ j) % 2 = r / 2 ^ j := by
  conv_lhs => rw [hn]
  have : q * 2 ^ (j + 1) + r = r + 2 ^ j * (2 * q) := by rw [pow_succ]; ring
  rw [this, Nat.add_mul_div_left _ _ (n2p _)]
  have ha : r / 2 ^ j < 2 :=
   (Nat.div_lt_iff_lt_mul (n2p j)).mpr (by rw [mul_comm, ← pow_succ]; exact hr)
  generalize r / 2 ^ j = u at ha ⊢; omega
 rw [h9, h0, h5]
 have h6 : (q : ℝ) + (r : ℝ) / (2 : ℝ) ^ (j + 1) - ((q : ℤ) : ℝ) =
  (r : ℝ) / (2 : ℝ) ^ (j + 1) := by push_cast; ring
 rw [h6]
 by_cases h8 : r < 2 ^ j
 · have h1 : (r : ℝ) / (2 : ℝ) ^ (j + 1) < 1 / 2 := by
    rw [pow_succ, div_lt_iff₀ (mul_pos (p2p j) two_pos)]
    have : (r : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast h8
    linarith
   rw [if_pos h1, Nat.div_eq_of_lt h8]; simp
 · push Not at h8
   have h1 : ¬ (r : ℝ) / (2 : ℝ) ^ (j + 1) < 1 / 2 := by
    rw [not_lt, pow_succ, le_div_iff₀ (mul_pos (p2p j) two_pos)]
    have : (2 : ℝ) ^ j ≤ (r : ℝ) := by exact_mod_cast h8
    linarith
   have hb : r / 2 ^ j = 1 := by
    have h2 : r < 2 * 2 ^ j := by rw [← pow_succ']; exact hr
    have he : 1 ≤ r / 2 ^ j := Nat.div_pos h8 (n2p _)
    have h7 : r / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul (n2p _)).mpr (by linarith); omega
   rw [if_neg h1, hb]; push_cast; norm_num
private lemma w7 {x δ : ℝ} (hδ : 2 * |δ| < z0 (2 * x)) :
 zo (x - δ) = zo x := by
 have h1 : ⌊2 * x - 2 * δ⌋ = ⌊2 * x⌋ := y4 (by rwa [abs_mul, aop two_pos])
 have h0 : ∀ u : ℝ, zo u = if Even ⌊2 * u⌋ then -1 else 1 := by
  intro u; unfold zo; set f := u - (⌊u⌋ : ℝ); have h2 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le u)
  have h3 : f < 1 := by linarith [Int.lt_floor_add_one u]
  by_cases h : f < 1 / 2
  · have : ⌊2 * u⌋ = 2 * ⌊u⌋ := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [if_pos h, this, if_pos ⟨⌊u⌋, by ring⟩]
  · have : ⌊2 * u⌋ = 2 * ⌊u⌋ + 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [if_neg h, this, if_neg (by rw [Int.not_even_iff_odd]; exact ⟨⌊u⌋, rfl⟩)]
 rw [h0 (x - δ), h0 x, show 2 * (x - δ) = 2 * x - 2 * δ by ring, h1]
private noncomputable def w2 (T : ℕ) (h : ℤ) : ℂ :=
 (zi T h : ℂ) * ∫ z in (0 : ℝ)..(1 : ℝ), zo z * uC (-((h : ℝ) * z))
private noncomputable def zJ (T : ℕ) (x : ℝ) : ℂ :=
 ∫ α in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (zh T α : ℂ) * zo (x - α)
private noncomputable def yb (T : ℕ) : Finset ℤ := (fI (-((T : ℤ) - 1)) ((T : ℤ) - 1)).filter Odd
private lemma wS (T : ℕ) {h : ℤ} (hh : Even h) : w2 T h = 0 := by
 unfold w2
 suffices hint : ∫ z in (0 : ℝ)..(1 : ℝ), zo z * uC (-((h : ℝ) * z)) = 0 by
  rw [hint, mul_zero]
 set G : ℝ → ℂ := fun z => zo z * uC (-((h : ℝ) * z))
 have h2 : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b => by
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ))) ?_ ?_
  · exact (zI.mul (z7.measurable.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards with z; simp [G, y5, z5]
 have h1 : ∀ z : ℝ, G (z + 1 / 2) = -G z := by
  intro z; rcases hh with ⟨k, rfl⟩; simp only [G, v2, neg_mul]; congr 2
  have : -(((k + k : ℤ) : ℝ) * (z + 1 / 2)) =
   -(((k + k : ℤ) : ℝ) * z) + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [this, zw]
 rw [← iai (h2 0 (1 / 2)) (h2 (1 / 2) 1)]
 have h3 : ∫ z in (0 : ℝ)..(1 / 2 : ℝ), G (z + 1 / 2) = ∫ z in (1 / 2 : ℝ)..(1 : ℝ), G z := by
  have h0 := intervalIntegral.integral_comp_add_right (fun z => G z) (1 / 2 : ℝ)
   (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
  have ha : (0 : ℝ) + 1 / 2 = 1 / 2 := by norm_num
  have hb : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rwa [ha, hb] at h0
 rw [← h3]; simp_rw [h1]; rw [intervalIntegral.integral_neg, add_neg_cancel]
private lemma v0 (T : ℕ) (hT : 1 ≤ T) (x : ℝ) :
 zJ T x = ∑ h ∈ yb T, w2 T h * uC ((h : ℝ) * x) := by
 unfold zJ; have hf := yN T hT zo zI (fun z => (y5 z).le)
  zero_lt_one v1 x
 simp only [Complex.ofReal_one, inv_one, one_mul, div_one] at hf; rw [hf]; symm
 refine sum_subset (filter_subset _ _) fun h hh hno => ?_
 have h0 : Even h := Int.not_odd_iff_even.mp fun ho => hno (mfm ⟨hh, ho⟩); rw [wS T h0, zero_mul]
private lemma wK (k : ℕ) (hk : 1 ≤ k) :
 ∑ h ∈ yb (2 ^ k), ‖w2 (2 ^ k) h‖ ≤ 2 + 2 * (k : ℝ) := by
 set T : ℕ := 2 ^ k; have hT : 2 ≤ T := n2r hk
 have h3 : ∀ h ∈ yb T, ‖w2 T h‖ ≤ (|h| : ℝ)⁻¹ := by
  intro h hh; rcases mfp hh with ⟨hI, hl⟩; rw [mem_Icc] at hI
  have hp : h ≠ 0 := by rintro rfl; exact Int.not_odd_zero hl
  have h9 : 0 ≤ zi T h := by
   unfold zi; rw [sub_nonneg, dlo (by positivity)]
   have : |h| ≤ (T : ℤ) := abs_le.mpr ⟨by omega, by omega⟩; exact_mod_cast this
  have hd : zi T h ≤ 1 := by
   unfold zi; linarith [dvn (show (0 : ℝ) ≤ (|h| : ℝ) by exact_mod_cast abs_nonneg h) (ncn T)]
  unfold w2; rw [norm_mul, Complex.norm_real, norm_eq_abs, aon h9]
  set G : ℝ → ℂ := fun z => zo z * uC (-((h : ℝ) * z))
  have hq : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b => by
   refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ))) ?_ ?_
   · exact (zI.mul (z7.measurable.comp (by fun_prop))).aestronglyMeasurable
   · filter_upwards with z; simp [G, y5, z5]
  have h6 : ∀ (a b : ℝ) (s : ℂ), a < b → ‖s‖ = 1 → (∀ z ∈ Ioo a b, zo z = s) →
   ‖∫ z in a..b, G z‖ ≤ (π * (|h| : ℝ))⁻¹ := by
   intro a b s hr hs hj
   have h4 : ∫ z in a..b, G z = s * ∫ z in a..b, uC (-((h : ℝ) * z)) := by
    rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le,
     ← integral_const_mul]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have he : ∀ᵐ z ∂volume, z ≠ b := ae_iff.mpr (by simp)
    filter_upwards [he] with z hz hmem
    simp [G, hj z ⟨hmem.1, lt_of_le_of_ne hmem.2 hz⟩]
   set c : ℂ := -(2 * π * (h : ℝ) * cI)
   have hc : c ≠ 0 := by simp [c, pi_ne_zero, hp, Complex.I_ne_zero]
   have h5 : ∀ z ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => c⁻¹ * uC (-((h : ℝ) * t)))
    (uC (-((h : ℝ) * z))) z := by
    intro z _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c z := by
     simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul c
    have h2 := h1.cexp.const_mul c⁻¹
    have hu : (fun t : ℝ => c⁻¹ * cE (c * (t : ℂ))) = (fun t : ℝ => c⁻¹ * uC (-((h : ℝ) * t))) := by
     ext t; unfold uC unitChar; congr 2; simp [c]; ring
    rw [hu] at h2
    have hf : cE (c * (z : ℂ)) = uC (-((h : ℝ) * z)) := by
     unfold uC unitChar; congr 1; simp [c]; ring
    have hg : c⁻¹ * (cE (c * (z : ℂ)) * c) = uC (-((h : ℝ) * z)) := by
     rw [hf, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rwa [hg] at h2
   rw [h4, integral_eq_sub_of_hasDerivAt h5
    ((z7.comp (by fun_prop)).intervalIntegrable a b),
    ← mul_sub, norm_mul, hs, one_mul, norm_mul, norm_inv]
   have ht : ‖c‖ = 2 * π * (|h| : ℝ) := by simp [c, aop pi_pos, mul_assoc]
   rw [ht]
   have hi : ‖uC (-((h : ℝ) * b)) - uC (-((h : ℝ) * a))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [z5, z5]; exact one_add_one_eq_two.le)
   refine (show _ ≤ (2 * π * (|h| : ℝ))⁻¹ * 2 by gcongr).trans_eq ?_
   field_simp
  have h0 : ‖∫ z in (0 : ℝ)..(1 : ℝ), G z‖ ≤ (|h| : ℝ)⁻¹ := by
   rw [← iai (hq 0 (1 / 2)) (hq (1 / 2) 1)]
   have h1 : ‖∫ z in (0 : ℝ)..(1 / 2 : ℝ), G z‖ ≤ (π * (|h| : ℝ))⁻¹ := by
    refine h6 0 (1 / 2) (-1) (by norm_num) (by simp) fun z hz => ?_
    unfold zo
    have hm : ⌊z⌋ = 0 :=
     Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hz.1], by norm_num; linarith [hz.2]⟩
    rw [hm, Int.cast_zero, sub_zero, if_pos hz.2]
   have h2 : ‖∫ z in (1 / 2 : ℝ)..(1 : ℝ), G z‖ ≤ (π * (|h| : ℝ))⁻¹ := by
    refine h6 (1 / 2) 1 1 (by norm_num) (by simp) fun z hz => ?_
    unfold zo
    have hm : ⌊z⌋ = 0 :=
     Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hz.1], by norm_num; linarith [hz.2]⟩
    rw [hm, Int.cast_zero, sub_zero, if_neg (not_lt.mpr hz.1.le)]
   have hw : (2 : ℝ) ≤ π := by linarith [two_le_pi]
   have h7 : (0 : ℝ) < (|h| : ℝ) := by exact_mod_cast abs_pos.mpr hp
   refine ((norm_add_le _ _).trans (add_le_add h1 h2)).trans ?_
   refine (show _ = 2 / (π * (|h| : ℝ)) by ring).trans_le ?_
   refine (show _ ≤ 2 / (2 * (|h| : ℝ)) by gcongr).trans_eq ?_
   field_simp
  refine (mul_le_mul hd h0 (norm_nonneg _) zero_le_one).trans_eq ?_
  exact one_mul _
 calc
  ∑ h ∈ yb T, ‖w2 T h‖ ≤ ∑ h ∈ yb T, (|h| : ℝ)⁻¹ := sls h3
  _ ≤ ∑ h ∈ (fI (-((T : ℤ) - 1)) ((T : ℤ) - 1)).filter (fun h => h ≠ 0), (|h| : ℝ)⁻¹ := by
   refine ssn ?_ fun _ _ _ => by positivity
   intro h hh; rcases mfp hh with ⟨hI, ho⟩; exact mfm ⟨hI, by rintro rfl; exact Int.not_odd_zero ho⟩
  _ = 2 * ∑ n ∈ fI 1 (T - 1), ((n : ℝ)⁻¹) := by
   have hv : (fI (-((T : ℤ) - 1)) ((T : ℤ) - 1)).filter (fun h => h ≠ 0) =
    fI (-((T : ℤ) - 1)) (-1 : ℤ) ∪ fI (1 : ℤ) ((T : ℤ) - 1) := by
    ext h; simp only [mem_filter, mem_Icc, mem_union]; omega
   have h8 : Disjoint (fI (-((T : ℤ) - 1)) (-1 : ℤ))
    (fI (1 : ℤ) ((T : ℤ) - 1)) := by
    rw [disjoint_left]; intro h h1 h2; rw [mem_Icc] at h1 h2; omega
   rw [hv, sum_union h8, two_mul]; congr 1
   · refine sum_bij (fun h _ => (-h).toNat) ?_ ?_ ?_ ?_
     · intro h hh; rw [mem_Icc] at hh ⊢; omega
     · intro a ha b hb e; rw [mem_Icc] at ha hb; omega
     · intro n hn; rw [mem_Icc] at hn
       exact ⟨-(n : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
     · intro h hh; rw [mem_Icc] at hh
       have : ((-h).toNat : ℤ) = |h| := by rw [abs_of_neg (by omega)]; omega
       exact_mod_cast congr_arg (fun z : ℤ => (z : ℝ)⁻¹) this.symm
   · refine sum_bij (fun h _ => h.toNat) ?_ ?_ ?_ ?_
     · intro h hh; rw [mem_Icc] at hh ⊢; omega
     · intro a ha b hb e; rw [mem_Icc] at ha hb; omega
     · intro n hn; rw [mem_Icc] at hn
       exact ⟨(n : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
     · intro h hh; rw [mem_Icc] at hh
       have : (h.toNat : ℤ) = |h| := by rw [abs_of_pos (by omega)]; omega
       exact_mod_cast congr_arg (fun z : ℤ => (z : ℝ)⁻¹) this.symm
  _ ≤ 2 * (1 + log ((T - 1 : ℕ) : ℝ)) := by gcongr; exact zD (T - 1) (by omega)
  _ ≤ 2 * (1 + log (T : ℝ)) := by
   have h1 : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := ncp (by omega)
   have h2 : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Nat.sub_le T 1)
   linarith [log_le_log h1 h2]
  _ ≤ 2 + 2 * (k : ℝ) := by
   have : (T : ℝ) = (2 : ℝ) ^ k := by simp only [T, Nat.cast_pow, Nat.cast_ofNat]
   rw [this, log_pow]
   linarith [mll (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos two_pos]) (ncn k)]
private lemma yv (T : ℕ) (hT : 1 ≤ T) (x : ℝ) : ‖zJ T x‖ ≤ 1 := by
 simpa [zJ] using (zz T hT zo zI (fun z => (y5 z).le) 1 x).1
private lemma v3 (r : ℕ) (hr : 1 ≤ r) (x : ℝ)
 (hx : ((2 : ℝ) ^ r)⁻¹ ≤ z0 (2 * x)) :
 ‖zJ (2 ^ (2 * r + 1)) x - zo x‖ ≤ ((2 : ℝ) ^ r)⁻¹ := by
 set η : ℝ := ((2 : ℝ) ^ (r + 1))⁻¹; have hη0 : 0 < η := by positivity
 have hη1 : η < 1 / 2 := by
  dsimp [η]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]
  have h1 : (2 : ℕ) < 2 ^ (r + 1) := by
   simpa using (Nat.pow_lt_pow_right Nat.one_lt_two (show 1 < r + 1 by omega) : 2 ^ 1 < 2 ^ (r + 1))
  have : ((2 : ℕ) : ℝ) < ((2 ^ (r + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr h1; simpa using this
 have hb := (zz (2 ^ (2 * r + 1)) n1p zo zI (fun z => (y5 z).le) 1 x).2 hη0 hη1 fun α hα => by
   rw [one_mul]; apply w7; refine (show _ < 2 * η by gcongr).trans_le ?_
   refine (show _ = ((2 : ℝ) ^ r)⁻¹ by dsimp [η]; rw [pow_succ]; field_simp).trans_le ?_
   exact hx
 simp only [one_mul] at hb
 have h0 : ((2 ^ (2 * r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ r := by
  push_cast; rw [show 2 * r + 1 = (r + 1) + r by ring, pow_add]
 have h2 : (((2 ^ (2 * r + 1) : ℕ) : ℝ) * η)⁻¹ = ((2 : ℝ) ^ r)⁻¹ := by
  rw [h0]; simp only [η]; field_simp
 exact hb.trans_eq h2
open scoped Classical in
private lemma v4 (m : ℕ) (α β γ : ℝ) :
 ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), uC (α * (k : ℝ) ^ 2 + β * (k : ℝ) + γ)‖ ^ 2 ≤
  ((2 : ℝ) ^ m)⁻¹ + 2 * ((2 : ℝ) ^ m)⁻¹ * ∑ d ∈ fI (1 : ℕ) (2 ^ m - 1),
   (if 0 < z0 (2 * α * (d : ℝ)) then min (1 : ℝ) ((2 * (2 : ℝ) ^ m * z0 (2 * α * (d : ℝ)))⁻¹)
   else 1) := by
 set N : ℕ := 2 ^ m; have h5 : (0 : ℝ) < (N : ℝ) := ncp (n2p m)
 set f : ℕ → ℂ := fun k => unitChar (α * (k : ℝ) ^ 2 + β * (k : ℝ) + γ)
 have h3 : ‖∑ k ∈ range N, f k‖ ^ 2 ≤ (N : ℝ) + 2 * ∑ d ∈ fI 1 (N - 1),
  ‖∑ k ∈ range (N - d), f (k + d) * star (f k)‖ := by
  have hg : ((‖∑ k ∈ range N, f k‖ ^ 2 : ℝ) : ℂ) = (∑ k ∈ range N, f k * star (f k)) +
   (∑ d ∈ fI 1 (N - 1), ∑ k ∈ range (N - d), f (k + d) * star (f k)) +
   (∑ d ∈ fI 1 (N - 1), ∑ k ∈ range (N - d), star (f (k + d) * star (f k))) := by
   have h1 : ((‖∑ k ∈ range N, f k‖ ^ 2 : ℝ) : ℂ) =
    ∑ p ∈ range N ×ˢ range N, f p.1 * star (f p.2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    simp_rw [mul_sum, Complex.star_def]; rw [sum_product]
   rw [h1]; set hl := (range N ×ˢ range N).filter (fun p => p.1 = p.2)
   set hm := (range N ×ˢ range N).filter (fun p => p.2 < p.1)
   set hn := (range N ×ˢ range N).filter (fun p => p.1 < p.2)
   have h7 : range N ×ˢ range N = hl ∪ hm ∪ hn := by
    ext ⟨a, b⟩; simp only [hl, hm, hn, mem_union, mem_filter, mem_product]
    by_cases h1 : a < N <;> by_cases h2 : b < N <;> (simp [h1, h2]; try omega)
   rw [h7, sum_union, sum_union]
   · have h4 : ∀ ho ht hv hq hu hr : ℂ, ho = ht → hv = hq → hu = hr →
      ho + hv + hu = ht + hq + hr := by intros; subst_vars; rfl
     refine h4 _ _ _ _ _ _ ?_ ?_ ?_
     · refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
       · intro p hp; exact (mpp (mfp hp).1).1
       · intro a ha b hb e
         have ea := (mfp ha).2; have eb := (mfp hb).2; exact Prod.ext (by omega) (by omega)
       · intro k hk
         exact ⟨(k, k), mfm ⟨mem_product.mpr ⟨hk, hk⟩, rfl⟩, rfl⟩
       · intro p hp; rw [(mfp hp).2]
     · conv_rhs => rw [sum_sigma']
       refine sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
       · intro p hp
         rcases mfp hp with ⟨hw, hy⟩; rcases mpp hw with ⟨h1, h2⟩
         rw [mem_range] at h1 h2; simp only [Finset.mem_sigma, mem_Icc, mem_range]; omega
       · intro a ha b hb e
         simp only [Sigma.mk.inj_iff] at e; rcases e with ⟨e1, e2⟩
         have h2 : a.2 = b.2 := eq_of_heq e2; have la := (mfp ha).2; have lb := (mfp hb).2
         ext <;> omega
       · intro x hx
         simp only [Finset.mem_sigma, mem_Icc, mem_range] at hx
         refine ⟨(x.2 + x.1, x.2), mfm ⟨mem_product.mpr
          ⟨mrm (by omega), mrm (by omega)⟩, by omega⟩, ?_⟩
         ext <;> simp
       · intro p hp
         have hy := (mfp hp).2; simp [show p.2 + (p.1 - p.2) = p.1 by omega]
     · conv_rhs => rw [sum_sigma']
       refine sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
       · intro p hp
         rcases mfp hp with ⟨hw, hy⟩; rcases mpp hw with ⟨h1, h2⟩
         rw [mem_range] at h1 h2; simp only [Finset.mem_sigma, mem_Icc, mem_range]; omega
       · intro a ha b hb e
         simp only [Sigma.mk.inj_iff] at e; rcases e with ⟨e1, e2⟩
         have h2 : a.1 = b.1 := eq_of_heq e2; have la := (mfp ha).2; have lb := (mfp hb).2
         ext <;> omega
       · intro x hx
         simp only [Finset.mem_sigma, mem_Icc, mem_range] at hx
         refine ⟨(x.2, x.2 + x.1), mfm ⟨mem_product.mpr
          ⟨mrm (by omega), mrm (by omega)⟩, by omega⟩, ?_⟩
         ext <;> simp
       · intro p hp
         have hy := (mfp hp).2; simp [show p.1 + (p.2 - p.1) = p.2 by omega, mul_comm]
   · rw [disjoint_left]; intro p h1 h2
     simp only [hl, hm, mem_filter] at h1 h2; omega
   · rw [disjoint_left]; intro p h1 h2
     simp only [hl, hm, hn, mem_union, mem_filter] at h1 h2; omega
  have h8 : ‖∑ k ∈ range N, f k * star (f k)‖ ≤ (N : ℝ) := (nsl _ _).trans (by simp [f, z5])
  have h0 := congr_arg norm hg; rw [Complex.norm_real, norm_eq_abs, aon (sq_nonneg _)] at h0
  refine (show _ ≤ ‖∑ k ∈ range N, f k * star (f k)‖ + ‖∑ d ∈ fI 1 (N - 1), ∑ k ∈ range (N - d), f
   (k + d) * star (f k)‖ + ‖∑ d ∈ fI 1 (N - 1), ∑ k ∈ range (N - d), star (f (k + d) * star (f k))‖
   by
   rw [h0]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)).trans ?_
  refine (show _ ≤ (N : ℝ) + (∑ d ∈ fI 1 (N - 1), ‖∑ k ∈ range (N - d), f (k + d) * star (f k)‖) +
   (∑ d ∈ fI 1 (N - 1), ‖∑ k ∈ range (N - d), f (k + d) * star (f k)‖) by
   refine add_le_add (add_le_add h8 (nsl _ _)) ?_
   refine (nsl _ _).trans (sls fun d _ => ?_)
   have hs : ∑ k ∈ range (N - d), star (f (k + d) * star (f k)) =
    star (∑ k ∈ range (N - d), f (k + d) * star (f k)) := by
    change _ = (starRingEnd ℂ) _; rw [map_sum]; rfl
   rw [hs, norm_star]).trans_eq ?_
  ring
 have h9 : ∀ d ∈ fI 1 (N - 1), ‖∑ k ∈ range (N - d), f (k + d) * star (f k)‖ =
  ‖∑ k ∈ range (N - d), uC (2 * α * (d : ℝ) * (k : ℝ))‖ := by
  intro d _
  have h1 : ∀ k : ℕ, f (k + d) * star (f k) =
   uC (α * (d : ℝ) ^ 2 + β * (d : ℝ)) * uC (2 * α * (d : ℝ) * (k : ℝ)) := by
   intro k; simp only [f, ← wm, ← zc]; congr 1; push_cast; ring
  simp_rw [h1, ← mul_sum, norm_mul, z5, one_mul]
 have he : ∀ d ∈ fI 1 (N - 1), ‖∑ k ∈ range (N - d), uC (2 * α * (d : ℝ) * (k : ℝ))‖ ≤
   (N : ℝ) * (if 0 < z0 (2 * α * (d : ℝ)) then
    min (1 : ℝ) ((2 * (N : ℝ) * z0 (2 * α * (d : ℝ)))⁻¹) else 1) := by
  intro d hd; rw [mem_Icc] at hd
  have h6 : ‖∑ k ∈ range (N - d), uC (2 * α * (d : ℝ) * (k : ℝ))‖ ≤ (N : ℝ) := (nsl _ _).trans (by
    simp only [z5, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.sub_le N d)
  split_ifs with hpos
  · rw [mul_min_of_nonneg _ _ h5.le, mul_one]
    refine le_min h6 ?_
    have hh : 4 * z0 (2 * α * (d : ℝ)) ≤ ‖uC (2 * α * (d : ℝ)) - 1‖ := zF _
    have hA : uC (2 * α * (d : ℝ)) ≠ 1 := by intro h1; rw [h1, sub_self, norm_zero] at hh; linarith
    have hi : ∑ k ∈ range (N - d), uC (2 * α * (d : ℝ) * (k : ℝ)) =
     ∑ k ∈ range (N - d), uC (2 * α * (d : ℝ)) ^ k := scg rfl fun k _ => by rw [mul_comm, zO]
    rw [hi, geom_sum_eq hA, norm_div]
    have hj : ‖uC (2 * α * (d : ℝ)) ^ (N - d) - 1‖ ≤ 2 :=
     (norm_sub_le _ _).trans (by rw [norm_pow, z5, one_pow, norm_one]; norm_num)
    refine (show _ ≤ 2 / (4 * z0 (2 * α * (d : ℝ))) by gcongr).trans_eq ?_
    have hC : (N : ℝ) ≠ 0 := h5.ne'; have hB : z0 (2 * α * (d : ℝ)) ≠ 0 := hpos.ne'
    field_simp [hC, hB]; ring
  · simpa using h6
 rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow, inv_pow]
 have hz : (N : ℝ) = (2 : ℝ) ^ m := by simp [N]
 rw [← hz]
 calc
  ((N : ℝ) ^ 2)⁻¹ * ‖∑ k ∈ range N, f k‖ ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) + 2 * ∑ d ∈ fI 1 (N - 1),
    (N : ℝ) * (if 0 < z0 (2 * α * (d : ℝ)) then
     min (1 : ℝ) ((2 * (N : ℝ) * z0 (2 * α * (d : ℝ)))⁻¹) else 1)) := by
   gcongr
   refine h3.trans ?_
   have hf : ∑ d ∈ fI 1 (N - 1), ‖∑ k ∈ range (N - d), f (k + d) * star (f k)‖ ≤
    ∑ d ∈ fI 1 (N - 1), (N : ℝ) * (if 0 < z0 (2 * α * (d : ℝ)) then
     min (1 : ℝ) ((2 * (N : ℝ) * z0 (2 * α * (d : ℝ)))⁻¹) else 1) :=
    sls fun d hd => by rw [h9 d hd]; exact he d hd
   linarith
  _ = (N : ℝ)⁻¹ + 2 * (N : ℝ)⁻¹ * ∑ d ∈ fI 1 (N - 1), (if 0 < z0 (2 * α * (d : ℝ)) then
   min (1 : ℝ) ((2 * (N : ℝ) * z0 (2 * α * (d : ℝ)))⁻¹) else 1) := by
   rw [← mul_sum]; field_simp
private lemma zA {A : ℤ} (hA : A ≠ 0) :
 ∃ (v : ℕ) (H : ℤ), Odd H ∧ A = (2 : ℤ) ^ v * H := by
 have h1 : ∀ n : ℕ, 0 < n → ∃ (v : ℕ) (u : ℕ), Odd u ∧ n = 2 ^ v * u := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
   by_cases h3 : 2 ∣ n
   · rcases h3 with ⟨k, rfl⟩
     rcases ih k (by omega) (by omega) with ⟨v, u, hu, rfl⟩
     exact ⟨v + 1, u, hu, by rw [pow_succ']; ring⟩
   · refine ⟨0, n, Nat.not_even_iff_odd.mp fun he => h3 (even_iff_two_dvd.mp he), by simp⟩
 rcases h1 A.natAbs (Int.natAbs_pos.mpr hA) with ⟨v, u, hu, h2⟩
 have h0 : Odd (u : ℤ) := by rcases hu with ⟨k, rfl⟩; exact ⟨(k : ℤ), by push_cast; ring⟩
 rcases Int.natAbs_eq A with h | h
 · exact ⟨v, (u : ℤ), h0, by rw [h, h2]; push_cast; rfl⟩
 · exact ⟨v, -(u : ℤ), h0.neg, by rw [h, h2]; push_cast; ring⟩
open scoped Classical in
private lemma yh5 (q : ℕ) (H : ℤ) (hQ : IsCoprime H ((2 : ℤ) ^ q)) :
 let M := 2 ^ q; let K := 2 ^ (q - 1)
 let hE : ℕ → ℕ := fun d => min (zf q (H * (d : ℤ))) (M - zf q (H * (d : ℤ)))
 ∀ (hG w : ℕ), 1 ≤ w → w ≤ K → ((range M).filter (fun u => hE (hG + u) = w)).card ≤ 2 := by
 intro M K hE hG w _ _; set F := (range M).filter (fun u => hE (hG + u) = w)
 have hs : Set.InjOn (fun u => zf q (H * ((hG + u : ℕ) : ℤ))) F := by
  intro hL hS hK hR e5; have h1 : hL < 2 ^ q := mrp (mfp hS).1
  have h2 : hK < 2 ^ q := mrp (mfp hR).1; have hJ : (0 : ℤ) < (2 : ℤ) ^ q := pow_pos zero_lt_two _
  have hz : (H * ((hG + hL : ℕ) : ℤ)).emod ((2 : ℤ) ^ q) =
   (H * ((hG + hK : ℕ) : ℤ)).emod ((2 : ℤ) ^ q) := by
   have hc : ((H * ((hG + hL : ℕ) : ℤ) % (2 : ℤ) ^ q).toNat : ℤ) =
    ((H * ((hG + hK : ℕ) : ℤ) % (2 : ℤ) ^ q).toNat : ℤ) := congr_arg Nat.cast e5
   rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hJ.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hJ.ne')] at hc
   exact hc
  have hT : (2 : ℤ) ^ q ∣ H * ((hL : ℤ) - (hK : ℤ)) := by
   have hm := Int.modEq_iff_dvd.mp hz.symm; convert hm using 1; push_cast; ring
  rcases hQ.symm.dvd_of_dvd_mul_left hT with ⟨t, ht⟩
  have ee : t = 0 := by
   by_contra htn
   have hM : (2 : ℤ) ^ q ≤ |(2 : ℤ) ^ q * t| := by
    rw [abs_mul, abs_of_pos hJ]; exact le_mul_of_one_le_right hJ.le (Int.one_le_abs htn)
   have el : (hL : ℤ) < (2 : ℤ) ^ q := by
    have : (hL : ℤ) < ((2 ^ q : ℕ) : ℤ) := Int.ofNat_lt.mpr h1; simpa using this
   have eh : (hK : ℤ) < (2 : ℤ) ^ q := by
    have : (hK : ℤ) < ((2 ^ q : ℕ) : ℤ) := Int.ofNat_lt.mpr h2; simpa using this
   rw [← ht] at hM; rcases le_total ((hL : ℤ) - (hK : ℤ)) 0 with hn | hp
   · rw [abs_of_nonpos hn] at hM; omega
   · rw [abs_of_nonneg hp] at hM; omega
  rw [ee, mul_zero] at ht; omega
 have hv : F.image (fun u => zf q (H * ((hG + u : ℕ) : ℤ))) ⊆
  ({w, M - w} : Finset ℕ) := by
  intro r hr; rcases mem_image.mp hr with ⟨u, hu, rfl⟩; have hY := (mfp hu).2
  have em := ya q (H * ((hG + u : ℕ) : ℤ)); simp only [hE] at hY
  simp only [mem_insert, mem_singleton]; omega
 rw [← card_image_of_injOn hs]; exact (card_le_card hv).trans card_le_two
private lemma yr (m q : ℕ) (hq : 1 ≤ q) (H : ℤ) (hH : Odd H) (β γ : ℝ) :
 ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
  uC ((H : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ (q + 1) + β * (k : ℝ) + γ)‖ ^ 2 ≤
  if q ≤ m then 3 * ((2 : ℝ) ^ q)⁻¹ + 4 * ((q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹
  else 10 * ((q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ q) / ((2 : ℝ) ^ (2 * m)) := by
 have hw := v4 m ((H : ℝ) / (2 : ℝ) ^ (q + 1)) β γ
 have ho : (fun k : ℕ => uC ((H : ℝ) / (2 : ℝ) ^ (q + 1) * (k : ℝ) ^ 2 + β * (k : ℝ) + γ)) =
  (fun k : ℕ => uC ((H : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ (q + 1) + β * (k : ℝ) + γ)) := by
  ext k; congr 1; ring
 rw [ho] at hw
 have h2α : ∀ d : ℕ, 2 * ((H : ℝ) / (2 : ℝ) ^ (q + 1)) * (d : ℝ) =
  ((H * (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ q := fun d => by
  rw [pow_succ, Int.cast_mul, Int.cast_natCast]; ring
 simp_rw [h2α] at hw
 have hQ : IsCoprime H ((2 : ℤ) ^ q) := by
  refine IsCoprime.pow_right ?_
  rcases hH with ⟨t, rfl⟩; exact ⟨1, -t, by ring⟩
 set M : ℕ := 2 ^ q; set K : ℕ := 2 ^ (q - 1)
 have ej : M = 2 * K := by dsimp [M, K]; rw [← pow_succ', nsc hq]
 set hE : ℕ → ℕ := fun d => min (zf q (H * (d : ℤ))) (M - zf q (H * (d : ℤ)))
 have h9 : ∀ d : ℕ, hE d ≤ K := fun d => by have := ya q (H * (d : ℤ)); dsimp [hE]; omega
 have hF : ∀ d : ℕ, hE d = 0 ↔ 2 ^ q ∣ d := by
  intro d; set r := zf q (H * (d : ℤ)); have hP : r < M := ya q (H * (d : ℤ))
  have h1 : hE d = 0 ↔ r = 0 := by change min r (M - r) = 0 ↔ r = 0; omega
  rw [h1]
  have hJ : (0 : ℤ) < (2 : ℤ) ^ q := pow_pos zero_lt_two _
  constructor
  · intro hO
    have hz : (H * (d : ℤ)).emod ((2 : ℤ) ^ q) = 0 := by
     have := Int.toNat_of_nonneg (Int.emod_nonneg (H * (d : ℤ)) hJ.ne')
     change (r : ℤ) = _ at this; rw [hO] at this; exact this.symm
    exact_mod_cast hQ.symm.dvd_of_dvd_mul_left (Int.dvd_of_emod_eq_zero hz)
  · rintro ⟨t, rfl⟩
    unfold r zf
    have : H * ((2 ^ q * t : ℕ) : ℤ) = (H * (t : ℤ)) * (2 : ℤ) ^ q := by push_cast; ring
    change ((H * ↑(2 ^ q * t) % (2 : ℤ) ^ q).toNat) = 0; rw [this, Int.mul_emod_left]; rfl
 have hb : ∀ d : ℕ, (hE d : ℝ) / (M : ℝ) ≤ z0 (((H * (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ q) := by
  intro d; set r := zf q (H * (d : ℤ)); have hP : r < M := ya q (H * (d : ℤ))
  have hJ : (0 : ℤ) < (2 : ℤ) ^ q := pow_pos zero_lt_two _
  have e2 : (r : ℤ) = (H * (d : ℤ)).emod ((2 : ℤ) ^ q) :=
   Int.toNat_of_nonneg (Int.emod_nonneg _ hJ.ne')
  have hg : ((H * (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ q =
   (r : ℝ) / (2 : ℝ) ^ q + ((H * (d : ℤ)).ediv ((2 : ℤ) ^ q) : ℝ) := by
   have e6 : H * (d : ℤ) = (2 : ℤ) ^ q * ((H * (d : ℤ)) / (2 : ℤ) ^ q) + (r : ℤ) := by
    rw [e2]; exact (Int.mul_ediv_add_emod (H * (d : ℤ)) ((2 : ℤ) ^ q)).symm
   have this := e6
   have hZ : ((H * (d : ℤ) : ℤ) : ℝ) =
    (2 : ℝ) ^ q * ((H * (d : ℤ)).ediv ((2 : ℤ) ^ q) : ℝ) + (r : ℝ) := by
    exact_mod_cast this
   rw [hZ]; field_simp; ring
  rw [hg, zE]; have hV : (M : ℝ) = (2 : ℝ) ^ q := by simp only [M, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hV]
  by_cases ef : r ≤ K
  · have hU : hE d = r := min_eq_left (by omega)
    have hM : |(r : ℝ) / (M : ℝ)| ≤ 1 / 2 := by
     rw [aon (dvn (ncn _) (ncn M)), div_le_iff₀ (ncp (by omega))]
     have : (2 : ℝ) * (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 * r ≤ M by omega)
     linarith
    rw [hU, zp _ hM, aon (dvn (ncn _) (ncn M))]
  · have hU : hE d = M - r := min_eq_right (by omega)
    have e4 : (r : ℝ) / (M : ℝ) = -(((M - r : ℕ) : ℝ) / (M : ℝ)) + ((1 : ℤ) : ℝ) := by
     have ed : (M : ℝ) ≠ 0 := (ncp (by omega)).ne'
     rw [Nat.cast_sub hP.le]; push_cast; field_simp [ed]; ring
    rw [e4, zE, wE, hU]
    have hM : |((M - r : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / 2 := by
     rw [aon (dvn (ncn _) (ncn M)), div_le_iff₀ (ncp (by omega))]
     have : (2 : ℝ) * ((M - r : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show 2 * (M - r) ≤ M by omega)
     linarith
    rw [zp _ hM, aon (dvn (ncn _) (ncn M))]
 have h5 := yh5 q H hQ
 have hk : ∑ w ∈ fI 1 K, (w : ℝ)⁻¹ ≤ ((q + 1 : ℕ) : ℝ) := by
  refine (show _ ≤ 1 + log (K : ℝ) from zD K n1p).trans ?_
  have : (K : ℝ) = (2 : ℝ) ^ (q - 1) := by simp only [K, Nat.cast_pow, Nat.cast_ofNat]
  rw [this, log_pow]; push_cast
  have hq1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  linarith only [hq1, mlo (ncn (q - 1))
   (show log 2 ≤ 1 by linarith only [log_le_sub_one_of_pos two_pos])]
 have h6 : ∀ d : ℕ, (if 0 < z0 (((H * (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ q) then
  min (1 : ℝ) ((2 * (2 : ℝ) ^ m * z0 (((H * (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ q))⁻¹)
  else 1) ≤ if hE d = 0 then 1 else (M : ℝ) / (2 * (2 : ℝ) ^ m * (hE d : ℝ)) := by
  intro d
  by_cases hO : hE d = 0
  · rw [if_pos hO]; split_ifs <;> simp
  · rw [if_neg hO]
    have eg : (0 : ℝ) < (hE d : ℝ) := ncp (by omega); have e7 := hb d
    rw [if_pos (lt_of_lt_of_le (by positivity) e7)]; refine (min_le_right _ _).trans ?_
    refine (show _ ≤ (2 * (2 : ℝ) ^ m * ((hE d : ℝ) / (M : ℝ)))⁻¹ by gcongr).trans_eq ?_
    field_simp
 split_ifs with hqm
 · have he : ∀ w ∈ fI 1 K, ((range (2 ^ m)).filter (fun d => hE d = w)).card ≤ 2 * 2 ^ (m - q) := by
    intro w hw; rw [mem_Icc] at hw
    have hx : 2 ^ m = 2 ^ (m - q) * M := by simp only [M, ← pow_add, nsc hqm]
    have hh : ((range (2 ^ m)).filter (fun d => hE d = w)).card =
     ∑ j ∈ range (2 ^ (m - q)), ((range M).filter (fun u => hE (j * M + u) = w)).card := by
     simp_rw [card_filter]; rw [hx]
     induction (2 ^ (m - q)) with
     | zero => simp
     | succ t ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    rw [hh]
    refine (show _ ≤ ∑ _j ∈ range (2 ^ (m - q)), 2 from
     sls fun j _ => h5 (j * M) w hw.1 hw.2).trans_eq ?_
    simp [mul_comm]
   have h8 : ((range (2 ^ m)).filter (fun d => hE d = 0)).card ≤ 2 ^ (m - q) := by
    have hN : (range (2 ^ m)).filter (fun d => hE d = 0) ⊆
     (range (2 ^ (m - q))).image (fun t => t * 2 ^ q) := by
     intro d hd; rcases mfp hd with ⟨hX, hO⟩
     rcases (hF d).mp hO with ⟨t, rfl⟩; rw [mem_range] at hX
     refine mem_image.mpr ⟨t, mrm ?_, mul_comm t _⟩
     by_contra hge; push Not at hge
     have : 2 ^ m ≤ 2 ^ q * t := by
      refine (show _ = 2 ^ q * 2 ^ (m - q) by rw [← pow_add, Nat.add_sub_cancel' hqm]).trans_le ?_
      exact Nat.mul_le_mul_left _ hge
     omega
    exact (card_le_card hN).trans (card_image_le.trans (by simp))
   have hf : ∑ d ∈ fI (1 : ℕ) (2 ^ m - 1),
    (if 0 < z0 (((H * (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ q) then min (1 : ℝ) ((2 * (2 : ℝ) ^ m *
     z0 (((H * (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ q))⁻¹)
    else 1) ≤ (2 : ℝ) ^ (m - q) + ((q + 1 : ℕ) : ℝ) := by
    have hi : fI 1 (2 ^ m - 1) ⊆ range (2 ^ m) := by
     intro d hd; rw [mem_Icc] at hd; exact mrm (by omega)
    calc
     _ ≤ ∑ d ∈ fI (1 : ℕ) (2 ^ m - 1),
      (if hE d = 0 then (1 : ℝ) else (M : ℝ) / (2 * (2 : ℝ) ^ m * (hE d : ℝ))) :=
      sls fun d _ => h6 d
     _ ≤ ∑ d ∈ range (2 ^ m),
      (if hE d = 0 then (1 : ℝ) else (M : ℝ) / (2 * (2 : ℝ) ^ m * (hE d : ℝ))) :=
      ssn hi fun d _ _ => by split_ifs <;> positivity
     _ = (((range (2 ^ m)).filter (fun d => hE d = 0)).card : ℝ) + ∑ w ∈ fI 1 K,
      ∑ d ∈ (range (2 ^ m)).filter (fun d => hE d = w), (M : ℝ) / (2 * (2 : ℝ) ^ m * (w : ℝ)) := by
      rw [← sfn (range (2 ^ m)) (fun d => hE d = 0)]; congr 1
      · rw [sum_congr rfl fun d hd => if_pos (mfp hd).2]; simp
      · have hl : ∀ d ∈ (range (2 ^ m)).filter (fun d => ¬ hE d = 0),
         hE d ∈ fI 1 K := fun d hd => by
         have ek := (mfp hd).2; have hM := h9 d; exact mem_Icc.mpr ⟨by omega, hM⟩
        rw [← sum_fiberwise_of_maps_to hl]; refine scg rfl fun w hw => ?_
        have hy : ((range (2 ^ m)).filter (fun d => ¬ hE d = 0)).filter
         (fun d => hE d = w) = (range (2 ^ m)).filter (fun d => hE d = w) := by
         ext d; simp only [mem_filter]; have en : 1 ≤ w := (mem_Icc.mp hw).1; constructor
         · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
         · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
        rw [hy]; refine scg rfl fun d hd => ?_
        have hA : hE d ≠ 0 := by have := (mfp hd).2; have := (mem_Icc.mp hw).1; omega
        rw [if_neg hA, (mfp hd).2]
     _ ≤ (2 : ℝ) ^ (m - q) + ∑ w ∈ fI 1 K, (w : ℝ)⁻¹ := by
      refine add_le_add (by exact_mod_cast h8) (sls fun w hw => ?_)
      rw [sum_const, nsmul_eq_mul]
      have ei : (((range (2 ^ m)).filter (fun d => hE d = w)).card : ℝ) ≤
       2 * (2 : ℝ) ^ (m - q) := by exact_mod_cast he w hw
      calc
       (((range (2 ^ m)).filter (fun d => hE d = w)).card : ℝ) *
        ((M : ℝ) / (2 * (2 : ℝ) ^ m * (w : ℝ))) ≤
        (2 * (2 : ℝ) ^ (m - q)) * ((M : ℝ) / (2 * (2 : ℝ) ^ m * (w : ℝ))) := by gcongr
       _ = (w : ℝ)⁻¹ := by
        have hj : (M : ℝ) = (2 : ℝ) ^ q := by simp [M]
        have e0 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - q) * (2 : ℝ) ^ q := by rw [← pow_add, nsc hqm]
        have e3 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hw).1; omega)
        rw [hj, e0]; field_simp [e3]
     _ ≤ (2 : ℝ) ^ (m - q) + ((q + 1 : ℕ) : ℝ) := add_le_add_right hk _
   have h1 : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ q)⁻¹ := iva (p2p q) (p2r (by omega))
   have h2 : 2 * ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ (m - q) + ((q + 1 : ℕ) : ℝ)) =
    2 * ((2 : ℝ) ^ q)⁻¹ + 2 * ((q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
    have : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - q) * (2 : ℝ) ^ q := by rw [← pow_add, nsc hqm]
    rw [mul_add]; congr 1
    · rw [this]; field_simp
    · ring
   have hB : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ := mul_nonneg (ncn _) (p2i m)
   linarith only [hw, h1, h2, hB, mll hf (mul_nonneg zero_le_two (p2i m))]
 · have hW : m < q := by omega
   have h7 : ∀ d ∈ fI 1 (2 ^ m - 1), hE d ≠ 0 := by
    intro d hd h0; rw [mem_Icc] at hd; have hM := Nat.le_of_dvd (by omega) ((hF d).mp h0)
    have : 2 ^ m < 2 ^ q := Nat.pow_lt_pow_right Nat.one_lt_two hW; omega
   have ha : ∑ d ∈ fI (1 : ℕ) (2 ^ m - 1),
    (if 0 < z0 (((H * (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ q) then min (1 : ℝ) ((2 * (2 : ℝ) ^ m *
     z0 (((H * (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ q))⁻¹)
    else 1) ≤ (M : ℝ) / (2 : ℝ) ^ m * ((q + 1 : ℕ) : ℝ) := by
    calc
     _ ≤ ∑ d ∈ fI (1 : ℕ) (2 ^ m - 1), (M : ℝ) / (2 * (2 : ℝ) ^ m * (hE d : ℝ)) := by
      refine sls fun d hd => ?_
      simpa [h7 d hd] using h6 d
     _ = ∑ w ∈ fI 1 K, ∑ d ∈ (fI 1 (2 ^ m - 1)).filter (fun d => hE d = w),
      (M : ℝ) / (2 * (2 : ℝ) ^ m * (w : ℝ)) := by
      rw [← sum_fiberwise_of_maps_to fun d hd =>
       mem_Icc.mpr ⟨Nat.pos_of_ne_zero (h7 d hd), h9 d⟩]
      refine scg rfl fun w _ => scg rfl fun d hd => ?_
      rw [(mfp hd).2]
     _ ≤ ∑ w ∈ fI 1 K, 2 * ((M : ℝ) / (2 * (2 : ℝ) ^ m * (w : ℝ))) := by
      refine sls fun w hw => ?_
      rw [sum_const, nsmul_eq_mul]; gcongr
      rw [mem_Icc] at hw; have hN : (fI 1 (2 ^ m - 1)).filter (fun d => hE d = w) ⊆
       (range M).filter (fun u => hE (0 + u) = w) := by
       intro d hd; rcases mfp hd with ⟨hI, eb⟩; rw [mem_Icc] at hI
       have : 2 ^ m < M := Nat.pow_lt_pow_right Nat.one_lt_two hW
       exact mfm ⟨mrm (by omega), by simpa using eb⟩
      exact_mod_cast (card_le_card hN).trans (h5 0 w hw.1 hw.2)
     _ = (M : ℝ) / (2 : ℝ) ^ m * ∑ w ∈ fI 1 K, (w : ℝ)⁻¹ := by
      rw [mul_sum]; refine scg rfl fun w _ => by field_simp
     _ ≤ (M : ℝ) / (2 : ℝ) ^ m * ((q + 1 : ℕ) : ℝ) := by gcongr
   have hV : (M : ℝ) = (2 : ℝ) ^ q := by simp only [M, Nat.cast_pow, Nat.cast_ofNat]
   rw [hV] at ha
   have h1 : ((2 : ℝ) ^ m)⁻¹ ≤ (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) := by
    rw [pow_mul', sq, inv_eq_one_div, div_le_div_iff₀ (p2p m) (mul_pos (p2p m) (p2p m))]
    have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ q := p2r (by omega)
    simpa only [one_mul] using mlr this (p2p m).le
   have h2 : 2 * ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ q / (2 : ℝ) ^ m * ((q + 1 : ℕ) : ℝ)) =
    2 * ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) := by
    rw [pow_mul', sq]; field_simp
   have e9 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
   have ec : 0 < (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) := div_pos (p2p q) (p2p _)
   have h3 : (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) ≤
    ((q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m)) := le_mul_of_one_le_left ec.le e9
   have h4 := mll ha (mul_nonneg zero_le_two (p2i m)); rw [h2] at h4
   calc
    _ ≤ ((2 : ℝ) ^ m)⁻¹ + 2 * ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) :=
     hw.trans (add_le_add_right h4 _)
    _ ≤ 10 * ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) := by
     have e1 : (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) ≤
      ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) := by
      simpa [mul_div_assoc] using h3
     have hD : 0 ≤ ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) :=
   dvn (mul_nonneg (ncn _) (p2n q)) (p2n _)
     have e8 : ((2 : ℝ) ^ m)⁻¹ ≤ ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) := h1.trans e1
     set X : ℝ := ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m)
     have ea : 2 * ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) = 2 * X := by
      dsimp only [X]; ring
     have hC : 10 * ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) = 10 * X := by
      dsimp only [X]; ring
     linarith [e8, hD, ea, hC]
private lemma yU (m b s p : ℕ) {A : ℤ} (hA : A ≠ 0)
 (ho : |A| < (2 : ℤ) ^ s) (hl : s + 1 ≤ b) (hk : p ≤ b - s) (hh : p ≤ m)
 (hn : b ≤ 2 * m + 1 - p) (_ : 1 ≤ p) (β γ : ℝ) :
 ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
  uC ((A : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ b + β * (k : ℝ) + γ)‖ ^ 2 ≤
  10 * ((b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p)⁻¹ := by
 rcases zA hA with ⟨v, H, hH, rfl⟩
 have hm : v < s := by
  by_contra hge; push Not at hge
  have h8 : H ≠ 0 := by rintro rfl; exact Int.not_odd_zero hH
  have h1 : (2 : ℤ) ^ s ≤ |(2 : ℤ) ^ v * H| := by
   rw [abs_mul, abs_of_pos (pow_pos zero_lt_two v)]
   refine (show _ ≤ (2 : ℤ) ^ v by exact_mod_cast n2r hge).trans ?_
   exact le_mul_of_one_le_right (pow_nonneg zero_le_two v) (Int.one_le_abs h8)
  omega
 set q : ℕ := b - v - 1; have hg : 1 ≤ q := by omega
 have hf : b = v + (q + 1) := by omega
 have h7 : ∀ k : ℕ, (((2 : ℤ) ^ v * H : ℤ) : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ b =
  (H : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ (q + 1) := fun k => by
  rw [hf, pow_add]; push_cast; field_simp
 simp_rw [h7]; have ha := yr m q hg H hH β γ
 have hj : ((q + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (show q + 1 ≤ b + 1 by omega)
 have he : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos b
 by_cases hb : q ≤ m
 · rw [if_pos hb] at ha
   have h1 : ((2 : ℝ) ^ q)⁻¹ ≤ ((2 : ℝ) ^ p)⁻¹ := iva (p2p _) (p2r (by omega))
   have h2 : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ p)⁻¹ := iva (p2p _) (p2r hh)
   have h3 : ((2 : ℝ) ^ p)⁻¹ ≤ ((b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p)⁻¹ :=
    le_mul_of_one_le_left (p2i _) he
   have h4 : ((q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ ((b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p)⁻¹ :=
    mul_le_mul hj h2 (by positivity) (by positivity)
   have h5 : ((2 : ℝ) ^ p)⁻¹ ≤ ((b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p)⁻¹ :=
    le_mul_of_one_le_left (p2i _) he
   have h6 : ((2 : ℝ) ^ q)⁻¹ ≤ ((b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p)⁻¹ := h1.trans h5
   have h0 : 0 ≤ ((b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p)⁻¹ := mul_nonneg (ncn _) (p2i p); linarith
 · rw [if_neg hb] at ha
   have h9 : (2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m) ≤ ((2 : ℝ) ^ p)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (p2p _) (p2p _), one_mul, ← pow_add]
    exact_mod_cast n2r (show q + p ≤ 2 * m by omega)
   refine (show _ ≤ 10 * ((q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ q / (2 : ℝ) ^ (2 * m)) by
    simpa [mul_div_assoc] using ha).trans ?_
   gcongr
private lemma wH (k t : ℕ) :
 ((range (2 ^ k)).filter (fun y => y % 2 = 1 ∧ (y * y) % 2 ^ k = t % 2 ^ k)).card ≤ 4 := by
 set S := (range (2 ^ k)).filter (fun y => y % 2 = 1 ∧ (y * y) % 2 ^ k = t % 2 ^ k)
 by_cases hC : S.Nonempty
 · rcases hC with ⟨he, ht⟩
   rcases mfp ht with ⟨hr, hs, hl⟩; rw [mem_range] at hr; rcases le_or_gt k 2 with hk2 | hk2
   · exact (card_le_card (filter_subset _ _)).trans
      (by rw [card_range]; exact n2r hk2)
   · have h3 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
     have h8 : S ⊆ {he, 2 ^ k - he, (he + 2 ^ (k - 1)) % 2 ^ k,
      (2 ^ k - he + 2 ^ (k - 1)) % 2 ^ k} := by
      intro y hy; rcases mfp hy with ⟨hA, hB, hw⟩; rw [mem_range] at hA
      have h5 : (2 : ℤ) ^ k ∣ ((y : ℤ) - (he : ℤ)) * ((y : ℤ) + (he : ℤ)) := by
       have h1 : (y * y) % 2 ^ k = (he * he) % 2 ^ k := hw.trans hl.symm
       have hz : ((y : ℤ) * (y : ℤ)) % (2 : ℤ) ^ k = ((he : ℤ) * (he : ℤ)) % (2 : ℤ) ^ k := by
        exact_mod_cast h1
       have hd := Int.modEq_iff_dvd.mp hz.symm; convert hd using 1; ring
      have h6 : ¬ ((4 : ℤ) ∣ (y : ℤ) - (he : ℤ) ∧ (4 : ℤ) ∣ (y : ℤ) + (he : ℤ)) := by
       rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
       have : 2 * (y : ℤ) = 4 * (a + b) := by linarith
       have : (2 : ℤ) ∣ (y : ℤ) := ⟨a + b, by omega⟩; have : 2 ∣ y := by exact_mod_cast this
       omega
      have hq : (2 : ℤ) ^ (k - 1) ∣ (y : ℤ) - (he : ℤ) ∨
       (2 : ℤ) ^ (k - 1) ∣ (y : ℤ) + (he : ℤ) := by
       rcases eq_or_ne ((y : ℤ) - (he : ℤ)) 0 with h0 | hne1
       · left; simp [h0]
       · rcases eq_or_ne ((y : ℤ) + (he : ℤ)) 0 with h0 | hne2
         · right; simp [h0]
         · rcases zA hne1 with ⟨hf, ho, hv, hj⟩
           rcases zA hne2 with ⟨hg, hn, hu, hk⟩
           have h7 : ((y : ℤ) - (he : ℤ)) * ((y : ℤ) + (he : ℤ)) =
            (ho * hn) * (2 : ℤ) ^ (hf + hg) := by rw [hj, hk, pow_add]; ring
           rw [h7] at h5
           have h9 : IsCoprime ((2 : ℤ) ^ k) (ho * hn) := by
            refine IsCoprime.pow_left ?_
            rcases hv.mul hu with ⟨m, hm⟩; exact ⟨m + 1, -1, by linarith⟩
           have hG : k ≤ hf + hg := by
            have hE : 2 ^ k ∣ 2 ^ (hf + hg) := by exact_mod_cast h9.dvd_of_dvd_mul_left h5
            by_contra hlt; push Not at hlt
            have := Nat.le_of_dvd (by positivity) hE
            exact not_lt_of_ge this (Nat.pow_lt_pow_right Nat.one_lt_two hlt)
           have hx : hf ≤ 1 ∨ hg ≤ 1 := by
            by_contra hboth; push Not at hboth
            refine h6 ⟨?_, ?_⟩
            · rw [hj]; refine ⟨(2 : ℤ) ^ (hf - 2) * ho, ?_⟩
              rw [← mul_assoc, show (4 : ℤ) * (2 : ℤ) ^ (hf - 2) = (2 : ℤ) ^ hf by
               rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add,
                show 2 + (hf - 2) = hf by omega]]
            · rw [hk]; refine ⟨(2 : ℤ) ^ (hg - 2) * hn, ?_⟩
              rw [← mul_assoc, show (4 : ℤ) * (2 : ℤ) ^ (hg - 2) = (2 : ℤ) ^ hg by
               rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add,
                show 2 + (hg - 2) = hg by omega]]
           rcases hx with hv1 | hv2
           · right; rw [hk]
             exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) hn
           · left; rw [hj]
             exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) ho
      simp only [mem_insert, mem_singleton]; set Q : ℕ := 2 ^ (k - 1); have hQ : 2 ^ k = 2 * Q := h3
      rcases hq with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hF : (y : ℤ) - (he : ℤ) = (Q : ℤ) * m := by simpa [Q] using hm
        have hh : m = -1 ∨ m = 0 ∨ m = 1 := by
         have : -2 * (Q : ℤ) < (Q : ℤ) * m ∧ (Q : ℤ) * m < 2 * (Q : ℤ) := by omega
         have hD : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr (by omega)
         have h1 : -2 < m := Int.lt_of_mul_lt_mul_left (by linarith) hD.le
         have h2 : m < 2 := Int.lt_of_mul_lt_mul_left (by linarith) hD.le; omega
        rcases hh with rfl | rfl | rfl
        · right; right; left
          have hp : y + Q = he := by omega
          have : he + Q = y + 2 * Q := by omega
          rw [hQ, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · left; omega
        · right; right; left
          have hp : y = he + Q := by omega
          rw [← hp, Nat.mod_eq_of_lt hA]
      · have hF : (y : ℤ) + (he : ℤ) = (Q : ℤ) * m := by simpa [Q] using hm
        have hh : m = 1 ∨ m = 2 ∨ m = 3 := by
         have hD : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr (by omega)
         have h0 : 0 < (Q : ℤ) * m := by omega
         have h4 : (Q : ℤ) * m < 4 * (Q : ℤ) := by omega
         have h1 : 0 < m := Int.lt_of_mul_lt_mul_left (by linarith) hD.le
         have h2 : m < 4 := Int.lt_of_mul_lt_mul_left (by linarith) hD.le; omega
        rcases hh with rfl | rfl | rfl
        · right; right; right
          have : 2 * Q - he + Q = y + 2 * Q := by omega
          rw [hQ, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · right; left; omega
        · right; right; right
          have : y = 2 * Q - he + Q := by omega
          rw [hQ, ← this, Nat.mod_eq_of_lt (by omega)]
     exact (card_le_card h8).trans
      ((card_insert_le _ _).trans (Nat.succ_le_succ
       ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))))
 · rw [Finset.not_nonempty_iff_eq_empty.mp hC]; simp
private lemma wT (a u t : ℕ) (hw : 2 * u ≤ a) (hj : 2 ^ (2 * u) ∣ t) :
 ((range (2 ^ a)).filter (fun x => x % 2 ^ (u + 1) = 2 ^ u ∧ (x * x) % 2 ^ a = t)).card ≤
  4 * 2 ^ u := by
 set k := a - 2 * u
 set S := (range (2 ^ a)).filter (fun x => x % 2 ^ (u + 1) = 2 ^ u ∧ (x * x) % 2 ^ a = t)
 rcases eq_or_ne k 0 with hk0 | hkne0
 · have ha : a = 2 * u := by omega
   have h0 : S.card ≤ (range (2 ^ u)).card := by
    refine card_le_card_of_injOn (fun x => x / 2 ^ u)
     (fun x hx => ?_) (fun x hx y hy e => ?_)
    · have hs : x < 2 ^ u * 2 ^ u := by simpa [ha, two_mul, pow_add] using (mrp (mfp hx).1)
      exact mrm ((Nat.div_lt_iff_lt_mul (n2p u)).mpr hs)
    · have hq := (mfp hx).2.1
      have hu := (mfp hy).2.1
      have hp : 2 ^ u ∣ x := ⟨2 * (x / 2 ^ (u + 1)) + 1, by
       have h := Nat.div_add_mod x (2 ^ (u + 1)); rw [hq] at h
       have : 2 ^ u * (2 * (x / 2 ^ (u + 1)) + 1) =
        2 ^ (u + 1) * (x / 2 ^ (u + 1)) + 2 ^ u := by ring
       linarith⟩
      have hr : 2 ^ u ∣ y := ⟨2 * (y / 2 ^ (u + 1)) + 1, by
       have h := Nat.div_add_mod y (2 ^ (u + 1)); rw [hu] at h
       have : 2 ^ u * (2 * (y / 2 ^ (u + 1)) + 1) =
        2 ^ (u + 1) * (y / 2 ^ (u + 1)) + 2 ^ u := by ring
       linarith⟩
      dsimp only at e; rw [← Nat.mul_div_cancel' hp, ← Nat.mul_div_cancel' hr, e]
   rw [card_range] at h0; omega
 set O := (range (2 ^ k)).filter (fun y => y % 2 = 1 ∧ (y * y) % 2 ^ k = (t / 2 ^ (2 * u)) % 2 ^ k)
 have h5 : S ⊆ (O ×ˢ range (2 ^ u)).image (fun p => 2 ^ u * (p.1 + p.2 * 2 ^ k)) := by
  intro x hx; rcases mfp hx with ⟨hk, hg, hl⟩; rw [mem_range] at hk
  have ht : 2 ^ u ∣ x := ⟨2 * (x / 2 ^ (u + 1)) + 1, by
   have hv := Nat.div_add_mod x (2 ^ (u + 1)); rw [hg] at hv
   have hd : 2 ^ u * (2 * (x / 2 ^ (u + 1)) + 1) =
    2 ^ (u + 1) * (x / 2 ^ (u + 1)) + 2 ^ u := by ring
   linarith⟩
  set z := x / 2 ^ u; have hh : x = 2 ^ u * z := by rcases ht with ⟨w, rfl⟩; simp [z]
  have h1 : z % 2 = 1 := by
   have : (2 ^ u * z) % (2 ^ u * 2) = 2 ^ u * (z % 2) := Nat.mul_mod_mul_left _ _ _
   rw [← pow_succ, ← hh, hg] at this
   exact Nat.eq_of_mul_eq_mul_left (n2p u) (this.symm.trans (mul_one _).symm)
  have h6 : z < 2 ^ (k + u) := by
   have : 2 ^ a = 2 ^ u * 2 ^ (k + u) := by rw [← pow_add]; congr 1; omega
   rw [hh, this] at hk; exact Nat.lt_of_mul_lt_mul_left hk
  set y := z % 2 ^ k; set q := z / 2 ^ k
  have hn : z = y + q * 2 ^ k := by have := Nat.div_add_mod z (2 ^ k); dsimp [y, q]; linarith
  have h7 : y < 2 ^ k := Nat.mod_lt _ (n2p _)
  have h8 : q < 2 ^ u := by
   rw [Nat.div_lt_iff_lt_mul (n2p _), mul_comm, ← pow_add]; exact h6
  have h2 : y % 2 = 1 := by exact (Nat.mod_mod_of_dvd z (dvd_pow_self 2 hkne0)).trans h1
  have h9 : (y * y) % 2 ^ k = (t / 2 ^ (2 * u)) % 2 ^ k := by
   rcases hj with ⟨hf, rfl⟩
   have h3 : 2 ^ (2 * u) * hf / 2 ^ (2 * u) = hf := Nat.mul_div_right _ (by positivity); rw [h3]
   have h4 : 2 ^ a = 2 ^ (2 * u) * 2 ^ k := by rw [← pow_add]; congr 1; omega
   have ho : (2 ^ (2 * u) * (z * z)) % (2 ^ (2 * u) * 2 ^ k) = 2 ^ (2 * u) * hf := by
    rw [← h4, show 2 ^ (2 * u) * (z * z) = x * x by rw [hh, two_mul, pow_add]; ring]; exact hl
   rw [Nat.mul_mod_mul_left] at ho
   have hm : (z * z) % 2 ^ k = hf := Nat.eq_of_mul_eq_mul_left (by positivity) ho
   have hb : hf < 2 ^ k := by rw [← hm]; exact Nat.mod_lt _ (n2p _)
   rw [Nat.mod_eq_of_lt hb, ← hm, hn]
   have : (y + q * 2 ^ k) * (y + q * 2 ^ k) = y * y + (2 * y * q + q * q * 2 ^ k) * 2 ^ k := by ring
   rw [this, Nat.add_mul_mod_self_right]
  refine mem_image.mpr ⟨(y, q), mem_product.mpr
   ⟨mfm ⟨mrm h7, h2, h9⟩, mrm h8⟩, ?_⟩
  dsimp; rw [← hn, ← hh]
 calc
  S.card ≤ ((O ×ˢ range (2 ^ u)).image _).card := card_le_card h5
  _ ≤ (O ×ˢ range (2 ^ u)).card := card_image_le
  _ = O.card * 2 ^ u := by simp
  _ ≤ 4 * 2 ^ u := Nat.mul_le_mul_right _ (wH k (t / 2 ^ (2 * u)))
private lemma wf (a r : ℕ) (hr : 1 ≤ r) (hP : 3 * r ≤ a) :
 ((range (2 ^ a)).filter (fun x =>
  (x * x) % 2 ^ a < 2 ^ (a - r) ∨ 2 ^ a - 2 ^ (a - r) ≤ (x * x) % 2 ^ a)).card ≤
  17 * 2 ^ (a - r) := by
 have hf : r ≤ a := by omega
 set B := (range (2 ^ a)).filter (fun x =>
  (x * x) % 2 ^ a < 2 ^ (a - r) ∨ 2 ^ a - 2 ^ (a - r) ≤ (x * x) % 2 ^ a)
 set hl := B.filter (fun x => 2 ^ r ∣ x)
 have h6 : hl.card ≤ 2 ^ (a - r) := by
  have hg : hl ⊆ (range (2 ^ (a - r))).image (fun q => q * 2 ^ r) := by
   intro x hx; rcases mfp hx with ⟨hB, ⟨q, rfl⟩⟩; have hO := mrp (mfp hB).1
   refine mem_image.mpr ⟨q, mrm ?_, mul_comm q _⟩
   by_contra hge; push Not at hge
   have : 2 ^ a ≤ 2 ^ r * q := by
    refine (show _ = 2 ^ r * 2 ^ (a - r) by rw [← pow_add, Nat.add_sub_cancel' hf]).trans_le ?_
    exact Nat.mul_le_mul_left _ hge
   omega
  exact (card_le_card hg).trans (card_image_le.trans (by simp))
 have h7 : B ⊆ hl ∪ (range r).biUnion
  (fun u => B.filter (fun x => x % 2 ^ (u + 1) = 2 ^ u)) := by
  intro x hx; rw [mem_union]
  by_cases hd : 2 ^ r ∣ x
  · exact Or.inl (mfm ⟨hx, hd⟩)
  · right
    have hC : x ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
    rcases zA (Int.natCast_ne_zero.mpr hC) with ⟨u, H, hH, hs⟩
    have h8 : 0 < H := by
     have : (0 : ℤ) < (2 : ℤ) ^ u * H := by rw [← hs]; exact_mod_cast Nat.pos_of_ne_zero hC
     exact (mul_pos_iff_of_pos_left (pow_pos zero_lt_two u)).mp this
    set w := H.toNat; have hF : (w : ℤ) = H := Int.toNat_of_nonneg h8.le
    have hD : x = 2 ^ u * w := by
     have : (x : ℤ) = ((2 ^ u * w : ℕ) : ℤ) := by push_cast; rw [hF]; exact hs
     exact_mod_cast this
    have hz : u < r := by
     by_contra hge; push Not at hge
     exact hd (by rw [hD]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hge) w)
    have h9 : w % 2 = 1 := by rcases hH with ⟨m, hm⟩; exact_mod_cast (show (w : ℤ) % 2 = 1 by omega)
    refine Finset.mem_biUnion.mpr ⟨u, mrm hz, mfm ⟨hx, ?_⟩⟩
    rw [hD, pow_succ, Nat.mul_mod_mul_left, h9, mul_one]
 have h4 : ∀ u ∈ range r,
  (B.filter (fun x => x % 2 ^ (u + 1) = 2 ^ u)).card ≤ 8 * 2 ^ (a - r - u) := by
  intro u hu; have hz : u < r := mrp hu; have hw : 2 * u ≤ a - r := by omega
  have hy : 2 * u ≤ a := by omega
  set hk := (range (2 ^ a)).filter (fun t =>
   (t < 2 ^ (a - r) ∨ 2 ^ a - 2 ^ (a - r) ≤ t) ∧ 2 ^ (2 * u) ∣ t)
  have ha : ∀ x ∈ B.filter (fun x => x % 2 ^ (u + 1) = 2 ^ u), (x * x) % 2 ^ a ∈ hk := by
   intro x hx; rcases mfp hx with ⟨hB, hn⟩; have hq := (mfp hB).2
   have hG : 2 ^ u ∣ x := ⟨2 * (x / 2 ^ (u + 1)) + 1, by
    have hJ := Nat.div_add_mod x (2 ^ (u + 1)); rw [hn] at hJ
    have hh : 2 ^ u * (2 * (x / 2 ^ (u + 1)) + 1) =
     2 ^ (u + 1) * (x / 2 ^ (u + 1)) + 2 ^ u := by ring
    linarith⟩
   rcases hG with ⟨w, rfl⟩
   exact mfm ⟨mrm (Nat.mod_lt _ (n2p _)), hq,
    (Nat.dvd_mod_iff (pow_dvd_pow 2 hy)).mpr ⟨w * w, by rw [two_mul, pow_add]; ring⟩⟩
  have h5 : hk.card ≤ 2 * 2 ^ (a - r - 2 * u) := by
   set ho := (range (2 ^ (a - r))).filter (fun t => 2 ^ (2 * u) ∣ t)
   set hp := (fO (2 ^ a - 2 ^ (a - r)) (2 ^ a)).filter (fun t => 2 ^ (2 * u) ∣ t)
   have hb : hk ⊆ ho ∪ hp := by
    intro t ht; rcases mfp ht with ⟨hv, h1 | h2, hd⟩
    · exact Finset.mem_union_left _ (mfm ⟨mrm h1, hd⟩)
    · exact Finset.mem_union_right _ (mfm ⟨mem_Ico.mpr ⟨h2, mrp hv⟩, hd⟩)
   have hN : ho.card ≤ 2 ^ (a - r - 2 * u) := by
    have hL : ho ⊆ (range (2 ^ (a - r - 2 * u))).image (fun q => q * 2 ^ (2 * u)) := by
     intro t ht; rcases mfp ht with ⟨hv, ⟨q, rfl⟩⟩; rw [mem_range] at hv
     refine mem_image.mpr ⟨q, mrm ?_, mul_comm q _⟩
     by_contra hge; push Not at hge
     have : 2 ^ (a - r) ≤ 2 ^ (2 * u) * q := by
      refine (show _ = 2 ^ (2 * u) * 2 ^ (a - r - 2 * u) by
       rw [← pow_add, Nat.add_sub_cancel' hw]).trans_le ?_
      exact Nat.mul_le_mul_left _ hge
     omega
    exact (card_le_card hL).trans (card_image_le.trans (by simp))
   have hQ : hp.card ≤ 2 ^ (a - r - 2 * u) := by
    rcases Nat.dvd_sub (pow_dvd_pow 2 hy) (pow_dvd_pow 2 hw) with ⟨hj, hA⟩
    have hK : hp ⊆ (range (2 ^ (a - r - 2 * u))).image
     (fun q => (hj + q) * 2 ^ (2 * u)) := by
     intro t ht; rcases mfp ht with ⟨hI, ⟨q, rfl⟩⟩; rw [mem_Ico] at hI
     have he : hj ≤ q := by
      by_contra hlt; push Not at hlt
      have := Nat.mul_lt_mul_of_pos_left hlt (n2p (2 * u)); omega
     refine mem_image.mpr ⟨q - hj, mrm ?_, by
      rw [Nat.add_sub_cancel' he, mul_comm]⟩
     by_contra hge; push Not at hge
     have h1 : 2 ^ (a - r) ≤ 2 ^ (2 * u) * (q - hj) := by
      refine (show _ = 2 ^ (2 * u) * 2 ^ (a - r - 2 * u) by
       rw [← pow_add, Nat.add_sub_cancel' hw]).trans_le ?_
      exact Nat.mul_le_mul_left _ hge
     have h2 : 2 ^ (2 * u) * q = 2 ^ (2 * u) * hj + 2 ^ (2 * u) * (q - hj) := by
      rw [← mul_add, Nat.add_sub_cancel' he]
     have h3 : 2 ^ (a - r) ≤ 2 ^ a := n2r (by omega); omega
    exact (card_le_card hK).trans (card_image_le.trans (by simp))
   exact (card_le_card hb).trans ((card_union_le _ _).trans (by omega))
  calc
   (B.filter (fun x => x % 2 ^ (u + 1) = 2 ^ u)).card =
    ∑ t ∈ hk, ((B.filter (fun x => x % 2 ^ (u + 1) = 2 ^ u)).filter
     (fun x => (x * x) % 2 ^ a = t)).card := card_eq_sum_card_fiberwise ha
   _ ≤ ∑ _t ∈ hk, 4 * 2 ^ u := sls fun t ht =>
    (card_le_card fun x hx => by
     rcases mfp hx with ⟨hE, hs⟩; rcases mfp hE with ⟨hB, hn⟩; exact mfm ⟨(mfp hB).1, hn, hs⟩).trans
    (wT a u t hy (mfp ht).2.2)
   _ = hk.card * (4 * 2 ^ u) := by simp
   _ ≤ (2 * 2 ^ (a - r - 2 * u)) * (4 * 2 ^ u) := Nat.mul_le_mul_right _ h5
   _ = 8 * 2 ^ (a - r - u) := by
    have : 2 ^ (a - r - 2 * u) * 2 ^ u = 2 ^ (a - r - u) := by rw [← pow_add]; congr 1; omega
    linarith
 have h0 : ∀ K N : ℕ, K ≤ N → ∑ u ∈ range K, 2 ^ (N - u) ≤ 2 * 2 ^ N := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
   intro N hM; rcases N with _ | N
   · omega
   · rw [sum_range_succ']
     simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; have := ih N (by omega); rw [pow_succ']
     omega
 calc
  B.card ≤ (hl ∪ (range r).biUnion _).card := card_le_card h7
  _ ≤ hl.card + ∑ u ∈ range r, (B.filter (fun x => x % 2 ^ (u + 1) = 2 ^ u)).card :=
   (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  _ ≤ 2 ^ (a - r) + ∑ u ∈ range r, 8 * 2 ^ (a - r - u) := Nat.add_le_add h6 (sls h4)
  _ = 2 ^ (a - r) + 8 * ∑ u ∈ range r, 2 ^ (a - r - u) := by rw [← mul_sum]
  _ ≤ 2 ^ (a - r) + 8 * (2 * 2 ^ (a - r)) :=
   Nat.add_le_add_left (Nat.mul_le_mul_left 8 (h0 r (a - r) (by omega))) _
  _ = 17 * 2 ^ (a - r) := by ring
private lemma zr (n a r : ℕ) (h6 : r ≤ a)
 (h : z0 ((n : ℝ) / (2 : ℝ) ^ a) < ((2 : ℝ) ^ r)⁻¹) :
 n % 2 ^ a < 2 ^ (a - r) ∨ 2 ^ a - 2 ^ (a - r) ≤ n % 2 ^ a := by
 set q := n / 2 ^ a; set s := n % 2 ^ a
 have h0 : (n : ℝ) / (2 : ℝ) ^ a = (s : ℝ) / (2 : ℝ) ^ a + ((q : ℤ) : ℝ) := by
  have hn : n = 2 ^ a * q + s := (Nat.div_add_mod n (2 ^ a)).symm
  conv_lhs => rw [hn]
  push_cast; field_simp; ring
 rw [h0, zE] at h; have h2 : s < 2 ^ a := Nat.mod_lt _ (n2p _)
 have h1 : (2 : ℝ) ^ a * ((2 : ℝ) ^ r)⁻¹ = (2 : ℝ) ^ (a - r) := by
  have : (2 : ℝ) ^ a = (2 : ℝ) ^ (a - r) * (2 : ℝ) ^ r := by rw [← pow_add, nsc h6]
  rw [this]; field_simp
 by_cases h3 : 2 * s ≤ 2 ^ a
 · left
   have h4 : |(s : ℝ) / (2 : ℝ) ^ a| ≤ 1 / 2 := by
    rw [aon (by positivity), div_le_iff₀ (by positivity)]
    have : (2 : ℝ) * (s : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast h3
    linarith
   rw [zp _ h4, aon (dvn (ncn _) (p2n _)), div_lt_iff₀ (p2p _), mul_comm, h1] at h
   exact_mod_cast h
 · right
   have h5 : (s : ℝ) / (2 : ℝ) ^ a = -(((2 ^ a - s : ℕ) : ℝ) / (2 : ℝ) ^ a) + ((1 : ℤ) : ℝ) := by
    rw [Nat.cast_sub h2.le]; push_cast; field_simp; ring
   rw [h5, zE, wE] at h
   have h4 : |((2 ^ a - s : ℕ) : ℝ) / (2 : ℝ) ^ a| ≤ 1 / 2 := by
    rw [aon (by positivity), div_le_iff₀ (by positivity)]
    have : (2 : ℝ) * ((2 ^ a - s : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
     exact_mod_cast (show 2 * (2 ^ a - s) ≤ 2 ^ a by omega)
    linarith
   rw [zp _ h4, aon (dvn (ncn _) (p2n _)), div_lt_iff₀ (p2p _), mul_comm, h1] at h
   have : 2 ^ a - s < 2 ^ (a - r) := by exact_mod_cast h
   omega
private lemma zY (m a r c : ℕ) (hr : 1 ≤ r) (hx : 3 * r ≤ a)
 (hv : a ≤ m) :
 ((range (2 ^ m)).filter (fun k =>
  z0 ((((k + c) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a) < ((2 : ℝ) ^ r)⁻¹)).card ≤ 17 * 2 ^ (m - r) := by
 set p : ℕ → Prop := fun x =>
  (x * x) % 2 ^ a < 2 ^ (a - r) ∨ 2 ^ a - 2 ^ (a - r) ≤ (x * x) % 2 ^ a
 have h8 : ∀ k : ℕ, z0 ((((k + c) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a) < ((2 : ℝ) ^ r)⁻¹ →
  p ((k + c) % 2 ^ a) := by
  intro k hk; have h1 := zr ((k + c) ^ 2) a r (by omega) hk
  have he : (((k + c) % 2 ^ a) * ((k + c) % 2 ^ a)) % 2 ^ a = ((k + c) ^ 2) % 2 ^ a := by
   rw [sq, ← Nat.mul_mod]
  simpa [p, he] using h1
 have h0 : ∀ h9 : ℕ, ((range (2 ^ a)).filter (fun u => ((h9 + u) * (h9 + u)) % 2 ^ a < 2 ^ (a - r) ∨
   2 ^ a - 2 ^ (a - r) ≤ ((h9 + u) * (h9 + u)) % 2 ^ a)).card ≤ 17 * 2 ^ (a - r) := by
  intro h9
  set hm := (range (2 ^ a)).filter (fun u => ((h9 + u) * (h9 + u)) % 2 ^ a < 2 ^ (a - r) ∨
   2 ^ a - 2 ^ (a - r) ≤ ((h9 + u) * (h9 + u)) % 2 ^ a)
  set hl := (range (2 ^ a)).filter (fun x =>
   (x * x) % 2 ^ a < 2 ^ (a - r) ∨ 2 ^ a - 2 ^ (a - r) ≤ (x * x) % 2 ^ a)
  have h6 : hm.card ≤ hl.card := by
   refine card_le_card_of_injOn (fun u => (h9 + u) % 2 ^ a) ?_ ?_
   · intro u hu
     rcases mfp hu with ⟨_, hf⟩
     have he : (((h9 + u) % 2 ^ a) * ((h9 + u) % 2 ^ a)) % 2 ^ a =
      ((h9 + u) * (h9 + u)) % 2 ^ a := by rw [← Nat.mul_mod]
     exact mfm ⟨mrm (Nat.mod_lt _ (n2p _)), by simpa [he] using hf⟩
   · intro hb hj ha hh hs
     have h1 : hb < 2 ^ a := mrp (mfp hj).1; have h2 : ha < 2 ^ a := mrp (mfp hh).1
     have hz : ((h9 + hb : ℕ) : ℤ) % (2 : ℤ) ^ a = ((h9 + ha : ℕ) : ℤ) % (2 : ℤ) ^ a := by
      exact_mod_cast hs
     rcases Int.modEq_iff_dvd.mp hz.symm with ⟨t, ht⟩
     have hq : (hb : ℤ) - (ha : ℤ) = (2 : ℤ) ^ a * t := by push_cast at ht; linarith
     have hy : t = 0 := by
      by_contra htn
      have h5 : (0 : ℤ) < (2 : ℤ) ^ a := pow_pos zero_lt_two _
      have ho : (2 : ℤ) ^ a ≤ |(2 : ℤ) ^ a * t| := by
       rw [abs_mul, abs_of_pos h5]; exact le_mul_of_one_le_right h5.le (Int.one_le_abs htn)
      have hB : (hb : ℤ) < (2 : ℤ) ^ a := by
       have : (hb : ℤ) < ((2 ^ a : ℕ) : ℤ) := Int.ofNat_lt.mpr h1; simpa using this
      have hA : (ha : ℤ) < (2 : ℤ) ^ a := by
       have : (ha : ℤ) < ((2 ^ a : ℕ) : ℤ) := Int.ofNat_lt.mpr h2; simpa using this
      rw [← hq] at ho; rcases le_total ((hb : ℤ) - (ha : ℤ)) 0 with hn | hp
      · rw [abs_of_nonpos hn] at ho; omega
      · rw [abs_of_nonneg hp] at ho; omega
     rw [hy, mul_zero] at hq; omega
  exact h6.trans (wf a r hr hx)
 have h7 : (range (2 ^ m)).filter (fun k =>
  z0 ((((k + c) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a) < ((2 : ℝ) ^ r)⁻¹) ⊆
  (range (2 ^ m)).filter (fun k => ((c + k) * (c + k)) % 2 ^ a < 2 ^ (a - r) ∨
   2 ^ a - 2 ^ (a - r) ≤ ((c + k) * (c + k)) % 2 ^ a) := by
  intro k hk; rcases mfp hk with ⟨hw, hg⟩; have := zr ((k + c) ^ 2) a r (by omega) hg
  exact mfm ⟨hw, by simpa [sq, add_comm] using this⟩
 have h4 : 2 ^ m = 2 ^ (m - a) * 2 ^ a := by rw [← pow_add, nsc hv]
 have h3 : ∀ Q : ℕ, ((range (Q * 2 ^ a)).filter (fun k =>
  ((c + k) * (c + k)) % 2 ^ a < 2 ^ (a - r) ∨
   2 ^ a - 2 ^ (a - r) ≤ ((c + k) * (c + k)) % 2 ^ a)).card ≤ Q * (17 * 2 ^ (a - r)) := by
  intro Q
  induction Q with
  | zero => simp
  | succ Q ih =>
   rw [Nat.succ_mul, card_filter, sum_range_add, ← card_filter, Nat.succ_mul]
   refine Nat.add_le_add ih ?_
   simpa [← card_filter, add_assoc] using h0 (c + Q * 2 ^ a)
 calc
  _ ≤ ((range (2 ^ m)).filter (fun k => ((c + k) * (c + k)) % 2 ^ a < 2 ^ (a - r) ∨
   2 ^ a - 2 ^ (a - r) ≤ ((c + k) * (c + k)) % 2 ^ a)).card := card_le_card h7
  _ ≤ 2 ^ (m - a) * (17 * 2 ^ (a - r)) := by rw [h4]; exact h3 (2 ^ (m - a))
  _ = 17 * 2 ^ (m - r) := by
   have : 2 ^ (m - a) * 2 ^ (a - r) = 2 ^ (m - r) := by rw [← pow_add]; congr 1; omega
   linarith
private lemma y1 (h6 h8 B hb Δ : ℕ) (hk : 1 ≤ h6) (hB : 1 ≤ B) :
 ((fO h6 h8).filter (fun x => hb ≤ (x * x) % B ∧ (x * x) % B < hb + Δ)).card ≤
  ((h8 * h8 - h6 * h6) / B + 2) * (Δ / (2 * h6) + 1) := by
 by_cases hp : h6 < h8
 · set S := (fO h6 h8).filter (fun x => hb ≤ (x * x) % B ∧ (x * x) % B < hb + Δ)
   set h9 := (h6 * h6) / B; set Q := (h8 * h8 - h6 * h6) / B + 2
   have h0 : ∀ x ∈ S, (x * x) / B ∈ fO h9 (h9 + Q) := by
    intro x hx; have hh := mem_Ico.mp (mfp hx).1
    have hn : h6 * h6 ≤ x * x := Nat.mul_le_mul hh.1 hh.1
    have hs : x * x < h8 * h8 := Nat.mul_lt_mul_of_lt_of_lt hh.2 hh.2; rw [mem_Ico]
    refine ⟨Nat.div_le_div_right hn, (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_⟩
    have ea := (Nat.div_add_mod (h6 * h6) B).symm
    have ma := Nat.mod_lt (h6 * h6) (show 0 < B by omega)
    have eb := (Nat.div_add_mod (h8 * h8 - h6 * h6) B).symm
    have mb := Nat.mod_lt (h8 * h8 - h6 * h6) (show 0 < B by omega)
    have ho : Q * B = ((h8 * h8 - h6 * h6) / B) * B + 2 * B := by dsimp [Q]; ring
    have h4 : 0 < B := by omega
    rw [Nat.add_mul, ho]; dsimp only [h9]; rw [mul_comm B] at ea eb; omega
   have h3 : ∀ q ∈ fO h9 (h9 + Q),
    (S.filter (fun x => (x * x) / B = q)).card ≤ Δ / (2 * h6) + 1 := by
    intro q _; set F := S.filter (fun x => (x * x) / B = q)
    by_cases hF : F.Nonempty
    · set h7 := F.min' hF
      have hf : h7 ∈ F := min'_mem F hF
      have h1 : F ⊆ fI h7 (h7 + Δ / (2 * h6)) := by
       intro x hx; have hg : h7 ≤ x := min'_le F x hx; refine mem_Icc.mpr ⟨hg, ?_⟩
       rcases mfp hx with ⟨hl, hm⟩; rcases mfp hf with ⟨ha, he⟩
       have hL : h6 ≤ h7 := (mem_Ico.mp (mfp ha).1).1; have hr := (mfp hl).2; have hj := (mfp ha).2
       have h2 : x * x - h7 * h7 < Δ := by
        have e1 := (Nat.div_add_mod (x * x) B).symm
        have e2 := (Nat.div_add_mod (h7 * h7) B).symm; rw [hm] at e1; rw [he] at e2; omega
       have h5 : (x - h7) * (2 * h6) ≤ x * x - h7 * h7 := by
        have : x * x - h7 * h7 = (x - h7) * (x + h7) := by
         zify [hg, show h7 * h7 ≤ x * x from Nat.mul_le_mul hg hg]; ring
        rw [this]; exact Nat.mul_le_mul_left _ (by omega)
       have : x - h7 ≤ Δ / (2 * h6) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega
      refine (card_le_card h1).trans ?_
      generalize Δ / (2 * h6) = hq; rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp
   calc
    S.card = ∑ q ∈ fO h9 (h9 + Q), (S.filter (fun x => (x * x) / B = q)).card :=
     card_eq_sum_card_fiberwise h0
    _ ≤ ∑ _q ∈ fO h9 (h9 + Q), (Δ / (2 * h6) + 1) := sls h3
    _ = Q * (Δ / (2 * h6) + 1) := by simp
 · simp [Finset.Ico_eq_empty hp]
private lemma yE (m L r P c hf : ℕ) (hr : 4 ≤ r) (hI : r ≤ L)
 (hm : 4 * r ≤ m) (hP : P < 2 ^ L) (hc : c < 2 ^ m) (hp : hf < 2 ^ r) :
 ((range (2 ^ m)).filter (fun k => ((P * 2 ^ m + k + c + hf) ^ 2) / 2 ^ (m + L + 3 * r) ≠
  ((P * 2 ^ m + k + c) ^ 2) / 2 ^ (m + L + 3 * r))).card ≤ 96 * 2 ^ (m - r) := by
 set b := m + L + 3 * r; set B := 2 ^ b; have h3 : 1 ≤ B := n1p
 have h0 : ∀ x Δ : ℕ, Δ ≤ B → (x + hf) ^ 2 - x ^ 2 ≤ Δ →
  (x + hf) ^ 2 / B ≠ x ^ 2 / B → B - Δ ≤ (x * x) % B := by
  intro x Δ hΔ hH hu
  by_contra hlt; push Not at hlt
  have hx : x ^ 2 ≤ (x + hf) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h6 : (x + hf) ^ 2 < (x ^ 2 / B + 1) * B := by
   have hC := (Nat.div_add_mod (x ^ 2) B).symm; rw [mul_comm B] at hC
   have hz : x * x = x ^ 2 := (sq x).symm; rw [hz] at hlt; rw [Nat.add_one_mul]; omega
  have h1 : x ^ 2 / B ≤ (x + hf) ^ 2 / B := Nat.div_le_div_right hx
  have h2 : (x + hf) ^ 2 / B < x ^ 2 / B + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h6
  exact hu (by omega)
 rcases eq_or_ne P 0 with rfl | hPne
 · set S := (range (2 ^ m)).filter (fun k => ((k + c + hf) ^ 2) / B ≠ ((k + c) ^ 2) / B)
   set ht := S.filter (fun k => k + c < 2 ^ (m - r))
   set hq := S.filter (fun k => 2 ^ (m - r) ≤ k + c)
   have hF : ht.card ≤ 2 ^ (m - r) := (card_le_card fun k hk => mrm
    (lt_of_le_of_lt (Nat.le_add_right k c) (mfp hk).2)).trans
    (by rw [card_range])
   set Δ := 2 ^ (m + r + 3); have hΔB : Δ ≤ B := n2r (by dsimp [b]; omega)
   have h4 : hq.card ≤ ((fO (2 ^ (m - r)) (2 ^ (m + 1))).filter
    (fun x => B - Δ ≤ (x * x) % B ∧ (x * x) % B < B - Δ + Δ)).card := by
    refine card_le_card_of_injOn (fun k => k + c) ?_
     (fun a _ b _ e => Nat.add_right_cancel e)
    intro k hk; rcases mfp hk with ⟨hS, hx⟩; rcases mfp hS with ⟨hv, hu⟩
    have hw : k < 2 ^ m := mrp hv; have h7 : k + c < 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hs : (k + c + hf) ^ 2 - (k + c) ^ 2 ≤ Δ := by
     have h1 : (k + c + hf) ^ 2 - (k + c) ^ 2 = hf * (2 * (k + c) + hf) := by
      have : (k + c + hf) ^ 2 = (k + c) ^ 2 + hf * (2 * (k + c) + hf) := by ring
      omega
     have h2 : 2 * (k + c) + hf ≤ 2 ^ (m + 3) := by
      have : 2 ^ r ≤ 2 ^ m := n2r (by omega); have : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
      omega
     rw [h1]; refine (show _ ≤ 2 ^ r * 2 ^ (m + 3) from Nat.mul_le_mul hp.le h2).trans_eq ?_
     dsimp [Δ]; rw [← pow_add]; congr 1; ring
    have h8 := h0 (k + c) Δ hΔB hs hu
    exact mfm ⟨mem_Ico.mpr ⟨hx, h7⟩, h8, by rw [nsc hΔB]; exact Nat.mod_lt _ (by omega)⟩
   have hn := y1 (2 ^ (m - r)) (2 ^ (m + 1)) B (B - Δ) Δ
    n1p h3
   have ho : (2 ^ (m + 1) * 2 ^ (m + 1) - 2 ^ (m - r) * 2 ^ (m - r)) / B + 2 ≤
    4 * 2 ^ (m - 4 * r) + 2 := by
    have h1 : (2 ^ (m + 1) * 2 ^ (m + 1) - 2 ^ (m - r) * 2 ^ (m - r)) / B ≤
     (4 * 2 ^ (2 * m)) / B := by
     apply Nat.div_le_div_right
     have : 2 ^ (m + 1) * 2 ^ (m + 1) = 4 * 2 ^ (2 * m) := by rw [pow_succ, two_mul, pow_add]; ring
     omega
    have h2 : (4 * 2 ^ (2 * m)) / B ≤ 4 * 2 ^ (m - 4 * r) := Nat.div_le_of_le_mul (by
     have h2b : 2 ^ (2 * m) ≤ B * 2 ^ (m - 4 * r) := by
      dsimp only [B, b]; rw [← pow_add]; exact n2r (by omega)
     simpa only [Nat.mul_left_comm 4 B] using Nat.mul_le_mul_left 4 h2b)
    omega
   have hl : Δ / (2 * 2 ^ (m - r)) + 1 ≤ 5 * 2 ^ (2 * r) := by
    have : Δ = (2 * 2 ^ (m - r)) * (4 * 2 ^ (2 * r)) := by
     dsimp [Δ]
     refine (show _ = 8 * 2 ^ (m - r + 2 * r) by
      rw [show m + r + 3 = (m - r + 2 * r) + 3 by omega, pow_add]; ring).trans ?_
     rw [pow_add]; ring
    rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos zero_lt_two (n2p _))]
    have := n2p (2 * r); omega
   have hj : (4 * 2 ^ (m - 4 * r) + 2) * (5 * 2 ^ (2 * r)) ≤ 30 * 2 ^ (m - r) := by
    have h1 : 2 ^ (m - 4 * r) * 2 ^ (2 * r) ≤ 2 ^ (m - r) := by
     rw [← pow_add]; exact n2r (by omega)
    have h2 : 2 ^ (2 * r) ≤ 2 ^ (m - r) := n2r (by omega)
    have : (4 * 2 ^ (m - 4 * r) + 2) * (5 * 2 ^ (2 * r)) =
     20 * (2 ^ (m - 4 * r) * 2 ^ (2 * r)) + 10 * 2 ^ (2 * r) := by ring
    omega
   have hS : S.card ≤ ht.card + hq.card := by
    rw [← card_filter_add_card_filter_not (fun k => k + c < 2 ^ (m - r)) (s := S)]
    exact Nat.add_le_add_left (card_le_card fun k hk => by
     rcases mfp hk with ⟨h1, h2⟩; exact mfm ⟨h1, by omega⟩) _
   have hG : hq.card ≤ 30 * 2 ^ (m - r) := h4.trans (hn.trans ((Nat.mul_le_mul ho hl).trans hj))
   have h9 : S.card ≤ 96 * 2 ^ (m - r) := by omega
   simpa only [S, zero_mul, zero_add] using h9
 · have hD : 1 ≤ P := by omega
   set Δ := P * 2 ^ (m + r + 3)
   have hΔB : Δ ≤ B := by
    dsimp [Δ, B, b]
    refine (show _ ≤ 2 ^ L * 2 ^ (m + r + 3) from Nat.mul_le_mul_right _ hP.le).trans ?_
    refine (show _ = 2 ^ (m + L + r + 3) by rw [← pow_add]; congr 1; ring).trans_le ?_
    exact n2r (by omega)
   set hg := P * 2 ^ m; set hh := (P + 2) * 2 ^ m; have ha : ((range (2 ^ m)).filter (fun k =>
    ((P * 2 ^ m + k + c + hf) ^ 2) / B ≠ ((P * 2 ^ m + k + c) ^ 2) / B)).card ≤
    ((fO hg hh).filter (fun x => B - Δ ≤ (x * x) % B ∧ (x * x) % B < B - Δ + Δ)).card := by
    refine card_le_card_of_injOn (fun k => P * 2 ^ m + k + c) ?_
     (fun a _ b _ e => by dsimp only at e; omega)
    intro k hk; rcases mfp hk with ⟨hv, hu⟩; have hw : k < 2 ^ m := mrp hv
    have hb : P * 2 ^ m + k + c < hh := by dsimp [hh]; rw [Nat.add_mul]; omega
    have hs : (P * 2 ^ m + k + c + hf) ^ 2 - (P * 2 ^ m + k + c) ^ 2 ≤ Δ := by
     set x := P * 2 ^ m + k + c
     have h1 : (x + hf) ^ 2 - x ^ 2 = hf * (2 * x + hf) := by
      have : (x + hf) ^ 2 = x ^ 2 + hf * (2 * x + hf) := by ring
      omega
     have h2 : 2 * x + hf ≤ P * 2 ^ (m + 3) := by
      have hd : 2 ^ r ≤ 2 ^ m := n2r (by omega)
      have hB : P * 2 ^ (m + 3) = P * (8 * 2 ^ m) := by ring
      have hD : 1 * 2 ^ m ≤ P * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
      rw [hB]; dsimp only [x]; linarith
     rw [h1]; refine (show _ ≤ 2 ^ r * (P * 2 ^ (m + 3)) from Nat.mul_le_mul hp.le h2).trans_eq ?_
     dsimp [Δ]; rw [← mul_assoc, mul_comm (2 ^ r), mul_assoc, ← pow_add]; congr 2; ring
    exact mfm ⟨mem_Ico.mpr ⟨by dsimp [hg]; omega, hb⟩, h0 _ Δ hΔB hs hu,
     by rw [nsc hΔB]; exact Nat.mod_lt _ (by omega)⟩
   have hE : 1 ≤ hg := Nat.mul_pos (by omega) (n2p m); have hn := y1 hg hh B (B - Δ) Δ hE h3
   have ho : (hh * hh - hg * hg) / B + 2 ≤ 8 * 2 ^ (m - 3 * r) + 2 := by
    have h5 : hh * hh - hg * hg ≤ 8 * P * 2 ^ (2 * m) := by
     have : hh * hh = hg * hg + (4 * P + 4) * 2 ^ (2 * m) := by
      have hy : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
      dsimp only [hh, hg]; rw [hy]; ring
     have hA : 4 * P + 4 ≤ 8 * P := by omega
     have he : (4 * P + 4) * 2 ^ (2 * m) ≤ (8 * P) * 2 ^ (2 * m) := Nat.mul_le_mul_right _ hA; omega
    have h1 : (hh * hh - hg * hg) / B ≤ (8 * 2 ^ L * 2 ^ (2 * m)) / B :=
     Nat.div_le_div_right (h5.trans (by gcongr))
    have h2 : (8 * 2 ^ L * 2 ^ (2 * m)) / B = 8 * 2 ^ (m - 3 * r) := by
     have : 8 * 2 ^ L * 2 ^ (2 * m) = B * (8 * 2 ^ (m - 3 * r)) := by
      dsimp [B, b]; refine (show _ = 8 * 2 ^ (L + 2 * m) by rw [mul_assoc, ← pow_add]).trans ?_
      refine (show _ = 8 * 2 ^ (m + L + 3 * r + (m - 3 * r)) by congr 2; omega).trans ?_
      rw [pow_add]; ring
     rw [this, Nat.mul_div_cancel_left _ (by omega)]
    omega
   have hl : Δ / (2 * hg) + 1 ≤ 5 * 2 ^ r := by
    have : Δ = (2 * hg) * (4 * 2 ^ r) := by
     dsimp [Δ, hg]
     rw [show m + r + 3 = m + r + 3 from rfl, pow_add (2 : ℕ) (m + r) 3, pow_add 2 m r]; ring
    rw [this, Nat.mul_div_cancel_left _ (by dsimp [hg]; positivity)]; have : 1 ≤ 2 ^ r := n1p; omega
   have hj : (8 * 2 ^ (m - 3 * r) + 2) * (5 * 2 ^ r) ≤ 96 * 2 ^ (m - r) := by
    have h1 : 2 ^ (m - 3 * r) * 2 ^ r ≤ 2 ^ (m - r) := by
     rw [← pow_add]; exact n2r (by omega)
    have h2 : 2 ^ r ≤ 2 ^ (m - r) := n2r (by omega)
    rw [show (8 * 2 ^ (m - 3 * r) + 2) * (5 * 2 ^ r) =
     40 * (2 ^ (m - 3 * r) * 2 ^ r) + 10 * 2 ^ r by ring]; omega
   exact ha.trans (hn.trans ((Nat.mul_le_mul ho hl).trans hj))
private lemma yP (h3 h4 B Δ : ℕ) (h5 : 1 ≤ h3) (h8 : 1 ≤ B) (hΔB : Δ ≤ B) :
 ((fO h3 h4).filter (fun x => (x * x) % B < Δ ∨ B - Δ ≤ (x * x) % B)).card ≤
  2 * (((h4 * h4 - h3 * h3) / B + 2) * (Δ / (2 * h3) + 1)) := by
 set h7 := (fO h3 h4).filter (fun x => 0 ≤ (x * x) % B ∧ (x * x) % B < 0 + Δ)
 set h6 := (fO h3 h4).filter (fun x => B - Δ ≤ (x * x) % B ∧ (x * x) % B < B - Δ + Δ)
 have h0 : (fO h3 h4).filter (fun x => (x * x) % B < Δ ∨ B - Δ ≤ (x * x) % B) ⊆
  h7 ∪ h6 := by
  intro x hx; rcases mfp hx with ⟨hI, h1 | h2⟩
  · exact Finset.mem_union_left _
     (mfm ⟨hI, Nat.zero_le _, by simpa using h1⟩)
  · exact Finset.mem_union_right _ (mfm ⟨hI, h2, by rw [nsc hΔB]; exact Nat.mod_lt _ (by omega)⟩)
 have c1 := y1 h3 h4 B 0 Δ h5 h8; have c2 := y1 h3 h4 B (B - Δ) Δ h5 h8
 have h9 : h7.card + h6.card ≤ 2 * (((h4 * h4 - h3 * h3) / B + 2) * (Δ / (2 * h3) + 1)) := by
  rw [two_mul]; exact Nat.add_le_add c1 c2
 exact (card_le_card h0).trans ((card_union_le _ _).trans h9)
private lemma yd : ∀ K N : ℕ, K ≤ N → ∑ u ∈ range K, 2 ^ (N - u) ≤ 2 * 2 ^ N
 | 0, _, _ => by simp
 | _ + 1, 0, h => by omega
 | K + 1, N + 1, h => by
  rw [sum_range_succ']; simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  have ih := yd K N (by omega); have hp : 2 ^ (N + 1) = 2 * 2 ^ N := by ring
  omega
private lemma yH (m j g r : ℕ) (hr : 1 ≤ r)
 (hz : m + g ≤ j) (hG : j + g ≤ 2 * m) (hg : 2 * r + 2 ≤ g) :
 ((range (2 ^ m)).filter (fun k => z0 (((k ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ j) < ((2 : ℝ) ^ r)⁻¹)).card ≤
  48 * 2 ^ (m - r) := by
 have hq : r ≤ j := by omega
 have hF : r ≤ m := by omega
 set B := 2 ^ j; set Δ := 2 ^ (j - r); have h0 : ∀ h9 hf : ℕ, 1 ≤ h9 → ((fO h9 hf).filter (fun x =>
  (x * x) % B < Δ ∨ B - Δ ≤ (x * x) % B)).card ≤
  2 * (((hf * hf - h9 * h9) / B + 2) * (Δ / (2 * h9) + 1)) := fun h9 hf hL₀ =>
  yP h9 hf B Δ hL₀ Nat.one_le_two_pow (n2r (by omega))
 have hA : 1 ≤ B := n1p; have hI : 1 ≤ 2 ^ (m - r) := n1p
 set S := (range (2 ^ m)).filter (fun k => z0 (((k ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ j) < ((2 : ℝ) ^ r)⁻¹)
 have h6 : S ⊆ range (2 ^ (m - r)) ∪ (range r).biUnion (fun u =>
  (fO (2 ^ (m - u - 1)) (2 ^ (m - u))).filter
   (fun x => (x * x) % B < Δ ∨ B - Δ ≤ (x * x) % B)) := by
  intro k hk; rcases mfp hk with ⟨ht, hj⟩; have ho : k < 2 ^ m := mrp ht
  have h4 : (k * k) % B < Δ ∨ B - Δ ≤ (k * k) % B := by rw [← sq]; exact zr (k ^ 2) j r hq hj
  rw [mem_union]
  by_cases hn : k < 2 ^ (m - r)
  · exact Or.inl (mrm hn)
  · right
    push Not at hn
    set l := Nat.log 2 k; have hs : 2 ^ l ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hv : k < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self one_lt_two k
    have hD : l < m := by
     by_contra hge; push Not at hge
     exact not_le_of_gt ho ((n2r hge).trans hs)
    have hw : m - r ≤ l := by
     by_contra hlt; push Not at hlt
     have : l + 1 ≤ m - r := by omega
     exact not_lt_of_ge hn (hv.trans_le (n2r this))
    set u := m - 1 - l
    refine Finset.mem_biUnion.mpr ⟨u, mrm (by dsimp only [u]; omega),
     mfm ⟨mem_Ico.mpr ⟨?_, ?_⟩, by simpa [sq] using h4⟩⟩
    · rwa [show m - u - 1 = l by dsimp only [u]; omega]
    · rwa [show m - u = l + 1 by dsimp only [u]; omega]
 have h5 : ∀ u ∈ range r, ((fO (2 ^ (m - u - 1)) (2 ^ (m - u))).filter
  (fun x => (x * x) % B < Δ ∨ B - Δ ≤ (x * x) % B)).card ≤
  2 * (2 ^ (m - r - u) + 2 * 2 ^ (m - g) + 2 ^ (m - g - u) + 2) := by
  intro u hu; have hB : u < r := mrp hu; have hb := h0 (2 ^ (m - u - 1)) (2 ^ (m - u)) n1p
  set h8 := (2 ^ (m - u) * 2 ^ (m - u) - 2 ^ (m - u - 1) * 2 ^ (m - u - 1)) / B
  set ha := Δ / (2 * 2 ^ (m - u - 1))
  have hx : h8 * ha ≤ 2 ^ (m - r - u) := by
   by_cases hp : j ≤ 2 * (m - u)
   · have he : h8 ≤ 2 ^ (2 * (m - u) - j) := by
      have h1 : 2 ^ (m - u) * 2 ^ (m - u) = B * 2 ^ (2 * (m - u) - j) := by
       dsimp [B]; rw [← pow_add, ← pow_add]; congr 1; omega
      refine (Nat.div_le_div_right (Nat.sub_le _ _)).trans_eq ?_
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]
     have hm : ha ≤ 2 ^ (j - r - (m - u)) := by
      have h1 : 2 * 2 ^ (m - u - 1) = 2 ^ (m - u) := by rw [← pow_succ']; congr 1; omega
      have h2 : Δ = 2 ^ (m - u) * 2 ^ (j - r - (m - u)) := by
       dsimp only [Δ]; rw [← pow_add]; congr 1; omega
      dsimp only [ha]; rw [h1, h2, Nat.mul_div_cancel_left _ (n2p _)]
     refine (Nat.mul_le_mul he hm).trans_eq ?_
     rw [← pow_add]; congr 1; omega
   · have he : h8 = 0 := Nat.div_eq_of_lt (by
      have : 2 ^ (m - u) * 2 ^ (m - u) < B := by
       dsimp [B]; rw [← pow_add]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      omega)
     simp [he]
  have hl : h8 ≤ 2 ^ (m - g - u) := by
   refine (Nat.div_le_div_right (Nat.sub_le _ _)).trans ?_
   exact Nat.div_le_of_le_mul (by
    dsimp only [B]; rw [← pow_add, ← pow_add]; exact n2r (by omega))
  have hh : ha ≤ 2 ^ (m - g) := by
   have h1 : 2 * 2 ^ (m - u - 1) = 2 ^ (m - u) := by rw [← pow_succ']; congr 1; omega
   dsimp only [ha]; rw [h1]
   exact Nat.div_le_of_le_mul (by dsimp only [Δ]; rw [← pow_add]; exact n2r (by omega))
  refine hb.trans (Nat.mul_le_mul_left 2 ?_)
  rw [show (h8 + 2) * (ha + 1) = h8 * ha + 2 * ha + h8 + 2 by ring]; omega
 have h3 : ∑ u ∈ range r, 2 * (2 ^ (m - r - u) + 2 * 2 ^ (m - g) + 2 ^ (m - g - u) + 2) ≤
  20 * 2 ^ (m - r) := by
  have hH : ∑ u ∈ range r, 2 ^ (m - r - u) ≤ 2 * 2 ^ (m - r) := yd r (m - r) (by omega)
  have hE : ∑ u ∈ range r, 2 ^ (m - g - u) ≤ 2 * 2 ^ (m - g) := yd r (m - g) (by omega)
  have hC : r * 2 ^ (m - g) ≤ 2 ^ (m - r) := by
   refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le).trans ?_
   refine (show _ = 2 ^ (m - g + r) by rw [← pow_add, add_comm]).trans_le ?_; exact n2r (by omega)
  have hy : r ≤ 2 ^ (m - r) := by
   refine (show _ ≤ 2 ^ r from Nat.lt_two_pow_self.le).trans ?_
   exact n2r (by omega)
  have h7 : 2 ^ (m - g) ≤ 2 ^ (m - r) := n2r (by omega)
  simp_rw [← mul_sum, sum_add_distrib, sum_const, card_range, smul_eq_mul]; linarith
 calc
  S.card ≤ (range (2 ^ (m - r))).card + ∑ u ∈ range r, ((fO (2 ^ (m - u - 1)) (2 ^ (m - u))).filter
    (fun x => (x * x) % B < Δ ∨ B - Δ ≤ (x * x) % B)).card := (card_le_card h6).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  _ ≤ 2 ^ (m - r) + 20 * 2 ^ (m - r) := Nat.add_le_add (by simp) ((sls h5).trans h3)
  _ ≤ 48 * 2 ^ (m - r) := by omega
private lemma wo (m j g r K P : ℕ) (hr : 1 ≤ r)
 (hu : m + g ≤ j) (hy : j + g ≤ 2 * m) (hg : 2 * r + K + 2 ≤ g) (hP : P < 2 ^ K) :
 ((range (2 ^ m)).filter (fun k =>
  z0 ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ j) < ((2 : ℝ) ^ r)⁻¹)).card ≤
  48 * 2 ^ (m - r) := by
 rcases eq_or_ne P 0 with rfl | hPne
 · simpa only [zero_mul, zero_add] using
    yH m j g r hr hu hy (by omega)
 · have ho : r ≤ j := by omega
   have hB : r ≤ m := by omega
   set B := 2 ^ j; set Δ := 2 ^ (j - r); have hw : 1 ≤ B := n1p
   have h0 : ∀ he hf : ℕ, 1 ≤ he → ((fO he hf).filter (fun x =>
    (x * x) % B < Δ ∨ B - Δ ≤ (x * x) % B)).card ≤
    2 * (((hf * hf - he * he) / B + 2) * (Δ / (2 * he) + 1)) := fun he hf hL₀ =>
    yP he hf B Δ hL₀ Nat.one_le_two_pow
     (n2r (by omega))
   set S := (range (2 ^ m)).filter (fun k =>
    z0 ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ j) < ((2 : ℝ) ^ r)⁻¹)
   have hA : 1 ≤ P := by omega
   have hΔ1 : 1 ≤ Δ := n1p; set he := P * 2 ^ m; set hf := (P + 1) * 2 ^ m
   have h6 : S.card ≤ ((fO he hf).filter
    (fun x => (x * x) % B < Δ ∨ B - Δ ≤ (x * x) % B)).card := by
    refine card_le_card_of_injOn (fun k => P * 2 ^ m + k) ?_
     (fun a _ b _ e => Nat.add_left_cancel e)
    intro k hk; rcases mfp hk with ⟨hv, hl⟩; have hx := mrp hv
    have h5 : ((P * 2 ^ m + k) * (P * 2 ^ m + k)) % B < Δ ∨
     B - Δ ≤ ((P * 2 ^ m + k) * (P * 2 ^ m + k)) % B := by
     rw [← sq]; exact zr ((P * 2 ^ m + k) ^ 2) j r ho hl
    refine mfm ⟨mem_Ico.mpr ⟨by dsimp [he]; omega, ?_⟩, by simpa [sq] using h5⟩
    dsimp [hf]; rw [Nat.add_mul, one_mul]; omega
   have hb := h0 he hf
    (by dsimp [he]; exact Nat.mul_pos (by omega) (n2p m))
   set hh := (hf * hf - he * he) / B; set hj := Δ / (2 * he)
   have h4 : hf * hf - he * he ≤ 3 * P * 2 ^ (2 * m) := by
    have h9 : hf * hf = he * he + (2 * P + 1) * 2 ^ (2 * m) := by
     have hs : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
     dsimp only [hf, he]; rw [hs]; ring
    have ha : (2 * P + 1) * 2 ^ (2 * m) ≤ (3 * P) * 2 ^ (2 * m) := Nat.mul_le_mul_right _ (by omega)
    omega
   have hz : hh * hj ≤ 3 * 2 ^ (m - r) := by
    have h1 : (hh * B) * (hj * (2 * he)) ≤ (3 * P * 2 ^ (2 * m)) * Δ :=
     Nat.mul_le_mul ((Nat.div_mul_le_self _ B).trans h4) (Nat.div_mul_le_self _ _)
    have h3 : (hh * hj) * (B * (2 * he)) ≤ (3 * 2 ^ (m - r)) * (B * (2 * he)) := by
     have h7 : (3 * P * 2 ^ (2 * m)) * Δ ≤ (3 * 2 ^ (m - r)) * (B * (2 * he)) := by
      dsimp only [Δ, B, he]
      have hp : 2 ^ (2 * m) * 2 ^ (j - r) = 2 ^ (m - r) * (2 ^ j * 2 ^ m) := by
       rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hq : (3 * P * 2 ^ (2 * m)) * 2 ^ (j - r) =
       1 * (3 * 2 ^ (m - r) * (2 ^ j * (P * 2 ^ m))) := by
       refine (show _ = 3 * P * (2 ^ (2 * m) * 2 ^ (j - r)) by ring).trans ?_
       refine (show _ = 3 * P * (2 ^ (m - r) * (2 ^ j * 2 ^ m)) by rw [hp]).trans ?_; ring
      have ht : (3 * 2 ^ (m - r)) * (2 ^ j * (2 * (P * 2 ^ m))) =
       2 * (3 * 2 ^ (m - r) * (2 ^ j * (P * 2 ^ m))) := by ring
      rw [hq, ht]; exact Nat.mul_le_mul_right _ (by omega)
     refine (show _ = (hh * B) * (hj * (2 * he)) by ring).trans_le ?_
     refine (show _ ≤ (3 * P * 2 ^ (2 * m)) * Δ from h1).trans ?_
     exact h7
    exact Nat.le_of_mul_le_mul_right h3 (by dsimp [he]; positivity)
   have hm : hh ≤ 3 * 2 ^ (m - r) := by
    refine (show _ ≤ (3 * P * 2 ^ (2 * m)) / B from Nat.div_le_div_right h4).trans ?_
    refine (show _ ≤ (3 * 2 ^ K * 2 ^ (2 * m)) / B from Nat.div_le_div_right (by gcongr)).trans ?_
    exact Nat.div_le_of_le_mul (by
     have h2b : 2 ^ K * 2 ^ (2 * m) ≤ B * 2 ^ (m - r) := by
      dsimp only [B]; rw [← pow_add, ← pow_add]; exact n2r (by omega)
     have h3m := Nat.mul_le_mul_left 3 h2b
     exact (show 3 * 2 ^ K * 2 ^ (2 * m) = 3 * (2 ^ K * 2 ^ (2 * m)) by ring).trans_le
      (h3m.trans_eq (by ring)))
   have hn : hj ≤ 2 ^ (m - r) := by
    dsimp [hj]; rw [Nat.div_le_iff_le_mul_add_pred (by dsimp [he]; positivity)]
    have h1 : Δ ≤ 2 ^ (m - r) * 2 ^ m := by
     dsimp [Δ]; rw [← pow_add]; exact n2r (by omega)
    have h2 : 2 ^ m ≤ 2 * he := by
     dsimp [he]; have := Nat.le_mul_of_pos_left (2 ^ m) (show 0 < P by omega); omega
    have h3 : 2 ^ (m - r) * 2 ^ m ≤ 2 ^ (m - r) * (2 * he) := Nat.mul_le_mul_left _ h2
    have h8 : 1 ≤ 2 * he := by have : 1 ≤ 2 ^ m := n1p; omega
    linarith
   refine h6.trans (hb.trans ?_)
   change 2 * ((hh + 2) * (hj + 1)) ≤ 48 * 2 ^ (m - r); have : 1 ≤ 2 ^ (m - r) := n1p
   rw [show 2 * ((hh + 2) * (hj + 1)) = 2 * (hh * hj) + 2 * hh + 4 * hj + 4 by ring]; omega

end DigitsAndCharacters

section UniformExponentialSum
open Filter MeasureTheory Real
open Set (Icc Ico Ioc Ioo Ici Ioi)
open Finset hiding Icc Ico Ioc Ioo Ici Ioi mem_univ
open intervalIntegral (integral_add_adjacent_intervals norm_integral_le_integral_norm
 integral_comp_add_right integral_comp_mul_add integral_comp_mul_left integral_comp_mul_right
 integral_comp_neg integral_eq_sub_of_hasDerivAt integral_finsetSum integral_mono_on
 integral_nonneg integral_ofReal integral_symm)
private lemma w3 (N d : ℕ) (hN : 1 ≤ N) (F : ℕ → ℂ) (hF : ∀ k : ℕ, ‖F k‖ ≤ 1) :
 ‖((N : ℂ)⁻¹) * (∑ k ∈ range N, F (k + d)) - ((N : ℂ)⁻¹) * (∑ k ∈ range N, F k)‖ ≤
  2 * (d : ℝ) / (N : ℝ) := by
 have h4 : (0 : ℝ) < (N : ℝ) := ncp (by omega)
 rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
 suffices hsum : ‖(∑ k ∈ range N, F (k + d)) - ∑ k ∈ range N, F k‖ ≤ 2 * (d : ℝ) by
  refine (show _ ≤ (N : ℝ)⁻¹ * (2 * (d : ℝ)) from mll hsum (by positivity)).trans_eq ?_
  ring
 by_cases hd : d ≤ N
 · have h1 : ∑ k ∈ range N, F (k + d) =
    (∑ k ∈ range (N - d), F (k + d)) + ∑ j ∈ range d, F (N - d + j + d) := by
    have h5 : N = (N - d) + d := by omega
    conv_lhs => rw [h5, sum_range_add]
   have h2 : ∑ k ∈ range N, F k = (∑ j ∈ range d, F j) + ∑ k ∈ range (N - d), F (d + k) := by
    have h5 : N = d + (N - d) := by omega
    conv_lhs => rw [h5, sum_range_add]
   have h0 : ∑ k ∈ range (N - d), F (d + k) = ∑ k ∈ range (N - d), F (k + d) :=
    scg rfl fun k _ => by rw [add_comm]
   rw [h1, h2, h0]
   have h3 : ((∑ k ∈ range (N - d), F (k + d)) + ∑ j ∈ range d, F (N - d + j + d)) -
    ((∑ j ∈ range d, F j) + ∑ k ∈ range (N - d), F (k + d)) =
    (∑ j ∈ range d, F (N - d + j + d)) - ∑ j ∈ range d, F j := by ring
   rw [h3]
   have h8 : ‖∑ j ∈ range d, F (N - d + j + d)‖ ≤ (d : ℝ) :=
    (nsl _ _).trans ((sls fun j _ => hF _).trans (by simp))
   have h6 : ‖∑ j ∈ range d, F j‖ ≤ (d : ℝ) :=
    (nsl _ _).trans ((sls fun j _ => hF _).trans (by simp))
   exact (norm_sub_le _ _).trans (by linarith)
 · have h7 : N < d := by omega
   have h8 : ‖∑ k ∈ range N, F (k + d)‖ ≤ (N : ℝ) :=
    (nsl _ _).trans ((sls fun k _ => hF _).trans (by simp))
   have h6 : ‖∑ k ∈ range N, F k‖ ≤ (N : ℝ) :=
    (nsl _ _).trans ((sls fun k _ => hF _).trans (by simp))
   have h9 : (N : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr h7.le; exact (norm_sub_le _ _).trans (by linarith)
private lemma yQ {ι : Type*} (s : Finset ι) (R : ℝ) (hR : 0 < R)
 (h1 : (s.card : ℝ) ≤ R) (x : ι → ℝ) :
 (R⁻¹ * ∑ i ∈ s, x i) ^ 2 ≤ R⁻¹ * ∑ i ∈ s, x i ^ 2 := by
 have h2 : (∑ i ∈ s, x i * 1) ^ 2 ≤ (∑ i ∈ s, x i ^ 2) * ∑ _i ∈ s, (1 : ℝ) ^ 2 :=
  sum_mul_sq_le_sq_mul_sq s x (fun _ => 1)
 simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at h2
 have h0 : 0 ≤ ∑ i ∈ s, x i ^ 2 := sno fun _ _ => sq_nonneg _
 have h3 : (∑ i ∈ s, x i) ^ 2 ≤ R * ∑ i ∈ s, x i ^ 2 := h2.trans (by rw [mul_comm]; exact mlr h1 h0)
 rw [mul_pow, inv_pow]
 refine (show _ ≤ (R ^ 2)⁻¹ * (R * ∑ i ∈ s, x i ^ 2) from mll h3 (by positivity)).trans_eq ?_
 field_simp [hR.ne']
private lemma w8 (R : ℕ) (hR : 1 ≤ R) (z : ℕ → ℂ)
 (hz : ∀ s : ℕ, ‖z s‖ ≤ 1) :
 ‖((R : ℂ)⁻¹) * ∑ s ∈ range R, z s‖ ^ 2 ≤ (R : ℝ)⁻¹ + 2 * ((R : ℝ)⁻¹) ^ 2 * ∑ h7 ∈ fI 1 (R - 1),
   ∑ s ∈ range (R - h7), (z (s + h7) * star (z s)).re := by
 have h3 : (0 : ℝ) < (R : ℝ) := ncp (by omega)
 have hh : ‖∑ s ∈ range R, z s‖ ^ 2 = (∑ s ∈ range R, ‖z s‖ ^ 2) + 2 * ∑ h7 ∈ fI 1 (R - 1),
   ∑ s ∈ range (R - h7), (z (s + h7) * star (z s)).re := by
  have h1 : ‖∑ s ∈ range R, z s‖ ^ 2 = ∑ p ∈ range R ×ˢ range R, (z p.1 * star (z p.2)).re := by
   have hc : ((‖∑ s ∈ range R, z s‖ ^ 2 : ℝ) : ℂ) =
    ∑ p ∈ range R ×ˢ range R, z p.1 * star (z p.2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    simp_rw [mul_sum, Complex.star_def]; rw [sum_product]
   simpa only [Complex.ofReal_re, Complex.re_sum] using congr_arg Complex.re hc
  rw [h1]; set h9 := (range R ×ˢ range R).filter (fun p => p.1 = p.2)
  set h8 := (range R ×ˢ range R).filter (fun p => p.2 < p.1)
  set he := (range R ×ˢ range R).filter (fun p => p.1 < p.2)
  have h0 : range R ×ˢ range R = h9 ∪ h8 ∪ he := by
   ext ⟨u, v⟩; simp only [h9, h8, he, mem_union, mem_filter, mem_product]
   by_cases h1 : u < R <;> by_cases h2 : v < R <;> (simp [h1, h2]; try omega)
  have h5 : Disjoint h9 h8 := by
   rw [disjoint_left]; intro p a b; have := (mfp a).2; have := (mfp b).2; omega
  have h4 : Disjoint (h9 ∪ h8) he := by
   rw [disjoint_left]; intro p a b; have hb := (mfp b).2
   rcases mem_union.mp a with ha | ha <;>
    (have := (mfp ha).2; omega)
  rw [h0, sum_union h4, sum_union h5]
  have hk : ∑ p ∈ h9, (z p.1 * star (z p.2)).re = ∑ s ∈ range R, ‖z s‖ ^ 2 := by
   refine sum_bij (fun p _ => p.1)
    (fun p hp => (mpp (mfp hp).1).1)
    (fun a ha b hb e => by
     have := (mfp ha).2; have := (mfp hb).2; exact Prod.ext e (by omega))
    (fun s hs => ⟨(s, s), mfm ⟨mem_product.mpr ⟨hs, hs⟩, rfl⟩, rfl⟩)
    fun p hp => ?_
   rw [(mfp hp).2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hm : ∑ p ∈ h8, (z p.1 * star (z p.2)).re =
   ∑ h7 ∈ fI 1 (R - 1), ∑ s ∈ range (R - h7), (z (s + h7) * star (z s)).re := by
   conv_rhs => rw [sum_sigma']
   refine sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
   · intro p hp
     rcases mfp hp with ⟨hf, hg⟩; rcases mpp hf with ⟨ha, hb⟩
     rw [mem_range] at ha hb; simp only [Finset.mem_sigma, mem_Icc, mem_range]; omega
   · intro a ha b hb e
     rcases Sigma.mk.inj_iff.mp e with ⟨e1, e2⟩; have h2 : a.2 = b.2 := eq_of_heq e2
     have := (mfp ha).2; have := (mfp hb).2; exact Prod.ext (by omega) h2
   · intro x hx
     simp only [Finset.mem_sigma, mem_Icc, mem_range] at hx
     exact ⟨(x.2 + x.1, x.2), mfm ⟨mem_product.mpr
      ⟨mrm (by omega), mrm (by omega)⟩, by omega⟩,
      by ext <;> simp⟩
   · intro p hp
     have hg := (mfp hp).2; simp [show p.2 + (p.1 - p.2) = p.1 by omega]
  have hj : ∑ p ∈ he, (z p.1 * star (z p.2)).re = ∑ p ∈ h8, (z p.1 * star (z p.2)).re := by
   refine sum_bij (fun p _ => (p.2, p.1))
    (fun p hp => by
     rcases mfp hp with ⟨hf, hg⟩; rcases mpp hf with ⟨ha, hb⟩
     exact mfm ⟨mem_product.mpr ⟨hb, ha⟩, hg⟩)
    (fun a _ b _ e => by rcases Prod.mk.inj e with ⟨e1, e2⟩; exact Prod.ext e2 e1)
    (fun p hp => ⟨(p.2, p.1), by
     rcases mfp hp with ⟨hf, hg⟩; rcases mpp hf with ⟨ha, hb⟩
     exact mfm ⟨mem_product.mpr ⟨hb, ha⟩, hg⟩, by simp⟩)
    fun p _ => ?_
   have hl : z p.1 * star (z p.2) = star (z p.2 * star (z p.1)) := by simp [mul_comm]
   rw [hl, Complex.star_def, Complex.conj_re]
  rw [hk, hj, hm]; ring
 have h6 : ∑ s ∈ range R, ‖z s‖ ^ 2 ≤ (R : ℝ) := (sls (g := fun _ => (1 : ℝ)) fun s _ =>
  mul_le_one₀ (hz s) (norm_nonneg _) (hz s) |> fun h => by rwa [sq]).trans (by simp)
 rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, hh]
 refine (show _ ≤ ((R : ℝ)⁻¹) ^ 2 * ((R : ℝ) + 2 * ∑ h7 ∈ fI 1 (R - 1), ∑ s ∈ range (R - h7), (z (s
  + h7) * star (z s)).re) from mll (by linarith) (sq_nonneg _)).trans_eq ?_
 field_simp [h3.ne']
private lemma yR (Q N R d : ℕ) (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hR : 1 ≤ R)
 (F : ℕ → ℕ → ℂ) (hF : ∀ q k : ℕ, ‖F q k‖ ≤ 1) :
 ((Q : ℝ)⁻¹ * ∑ q ∈ range Q, ‖((N : ℂ)⁻¹) * ∑ k ∈ range N, F q k‖) ^ 2 ≤
  2 * (R : ℝ)⁻¹ + 16 * ((R : ℝ) * (d : ℝ) / (N : ℝ)) + 4 * (R : ℝ)⁻¹ * ∑ hn ∈ fI 1 (R - 1),
    ‖((Q : ℂ)⁻¹) * ∑ q ∈ range Q, ((N : ℂ)⁻¹) * ∑ k ∈ range N,
     F q (k + hn * d) * star (F q k)‖ := by
 have h4 : (0 : ℝ) < (Q : ℝ) := ncp (by omega); have h3 : (0 : ℝ) < (N : ℝ) := ncp (by omega)
 have h5 : (0 : ℝ) < (R : ℝ) := ncp (by omega)
 set B : ℕ → ℂ := fun q => ((N : ℂ)⁻¹) * ∑ k ∈ range N, F q k
 set A : ℕ → ℂ := fun q =>
  ((N : ℂ)⁻¹) * ∑ k ∈ range N, ((R : ℂ)⁻¹) * ∑ s ∈ range R, F q (k + s * d)
 have hr : ∀ q : ℕ, ‖B q - A q‖ ^ 2 ≤ 4 * ((R : ℝ) * (d : ℝ) / (N : ℝ)) := by
  intro q
  have ha : A q - B q = ((R : ℂ)⁻¹) * ∑ s ∈ range R,
   (((N : ℂ)⁻¹) * (∑ k ∈ range N, F q (k + s * d)) - ((N : ℂ)⁻¹) * ∑ k ∈ range N, F q k) := by
   simp only [A, B, sum_sub_distrib, mul_sub]; congr 1
   · simp_rw [mul_sum]
     rw [sum_comm]; exact scg rfl fun _ _ => scg rfl fun _ _ => by ring
   · rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have h1 : ‖A q - B q‖ ≤ 2 * ((R : ℝ) * (d : ℝ) / (N : ℝ)) := by
   rw [ha, norm_mul, norm_inv, Complex.norm_natCast]
   refine (show _ ≤ (R : ℝ)⁻¹ * ∑ _s ∈ range R, (2 * ((R : ℝ) * (d : ℝ)) / (N : ℝ)) by
    refine mll
     ((nsl _ _).trans (sls fun s hs => ?_)) (ivn (ncn R))
    refine (w3 N (s * d) hN (F q) (hF q)).trans ?_
    have ho : (s : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (mrp hs).le; rw [Nat.cast_mul]; exact dlr
     (mll (mlr ho (ncn d)) zero_le_two) h3.le).trans_eq ?_
   rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ h5.ne', one_mul, mul_div_assoc]
  have hv : ‖B q‖ ≤ 1 := by
   simp only [B]; rw [norm_mul, norm_inv, Complex.norm_natCast]
   exact (mll ((nsl _ _).trans ((sls fun k _ => hF q k).trans (by simp))) (ivn h3.le)).trans_eq
    (inv_mul_cancel₀ h3.ne')
  have ht : ‖A q‖ ≤ 1 := by
   simp only [A]; rw [norm_mul, norm_inv, Complex.norm_natCast]
   refine (mll ((nsl _ _).trans ((sls (g := fun _ => (1 : ℝ)) fun k _ => ?_).trans (by simp)))
    (ivn h3.le)).trans_eq (inv_mul_cancel₀ h3.ne')
   rw [norm_mul, norm_inv, Complex.norm_natCast]
   exact (mll ((nsl _ _).trans ((sls fun s _ => hF q _).trans (by simp))) (ivn (ncn R))).trans_eq
    (inv_mul_cancel₀ h5.ne')
  have h2 : ‖B q - A q‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith); rw [norm_sub_rev] at h1
  rw [sq]; exact (mul_le_mul h2 h1 (norm_nonneg _) zero_le_two).trans_eq (by ring)
 have hb : ∀ q : ℕ, ‖B q‖ ^ 2 ≤ 2 * ‖A q‖ ^ 2 + 8 * ((R : ℝ) * (d : ℝ) / (N : ℝ)) := by
  intro q; have hw : ‖B q‖ ≤ ‖A q‖ + ‖B q - A q‖ := by simpa using norm_add_le (A q) (B q - A q)
  linarith only [ppl (norm_nonneg _) hw 2, hr q, sq_nonneg (‖A q‖ - ‖B q - A q‖)]
 have hd : ∀ q : ℕ, ‖A q‖ ^ 2 ≤ (R : ℝ)⁻¹ + 2 * ((R : ℝ)⁻¹) ^ 2 *
  ∑ hn ∈ fI 1 (R - 1), ∑ _s ∈ range (R - hn), ((((N : ℂ)⁻¹) * ∑ k ∈ range N,
   F q (k + hn * d) * star (F q k)).re + 2 * ((R : ℝ) * (d : ℝ) / (N : ℝ))) := by
  intro q
  have he : ‖A q‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ k ∈ range N,
   ‖((R : ℂ)⁻¹) * ∑ s ∈ range R, F q (k + s * d)‖ ^ 2 := by
   have h0 : ‖A q‖ ≤ (N : ℝ)⁻¹ * ∑ k ∈ range N, ‖((R : ℂ)⁻¹) * ∑ s ∈ range R, F q (k + s * d)‖ := by
    simp only [A]; rw [norm_mul, norm_inv, Complex.norm_natCast]; exact mll (nsl _ _) (ivn h3.le)
   exact (ppl (norm_nonneg _) h0 2).trans
    (yQ (range N) (N : ℝ) h3 (by simp) _)
  have hf : ∀ k ∈ range N, ‖((R : ℂ)⁻¹) * ∑ s ∈ range R, F q (k + s * d)‖ ^ 2 ≤
   (R : ℝ)⁻¹ + 2 * ((R : ℝ)⁻¹) ^ 2 * ∑ hn ∈ fI 1 (R - 1), ∑ s ∈ range (R - hn),
    (F q (k + (s + hn) * d) * star (F q (k + s * d))).re := fun k _ =>
   w8 R hR (fun s => F q (k + s * d)) (fun _ => hF q _)
  have hg : (N : ℝ)⁻¹ * ∑ k ∈ range N, ‖((R : ℂ)⁻¹) * ∑ s ∈ range R, F q (k + s * d)‖ ^ 2 ≤
   (R : ℝ)⁻¹ + 2 * ((R : ℝ)⁻¹) ^ 2 * ∑ hn ∈ fI 1 (R - 1), ∑ s ∈ range (R - hn),
    (N : ℝ)⁻¹ * ∑ k ∈ range N, (F q (k + s * d + hn * d) * star (F q (k + s * d))).re := by
   refine (mll (sls hf) (ivn h3.le)).trans_eq ?_
   rw [sum_add_distrib, mul_add, sum_const, card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ h3.ne', one_mul, ← mul_sum]
   congr 1; rw [← mul_assoc, mul_comm (N : ℝ)⁻¹, mul_assoc]; congr 1
   rw [sum_comm, mul_sum]; refine scg rfl fun hn _ => ?_
   rw [sum_comm, mul_sum]; refine scg rfl fun s _ => ?_
   congr 1; refine scg rfl fun k _ => ?_
   rw [show k + (s + hn) * d = k + s * d + hn * d by ring]
  refine he.trans (hg.trans ?_)
  have h6 : (0 : ℝ) ≤ 2 * ((R : ℝ)⁻¹) ^ 2 := mul_nonneg zero_le_two (sq_nonneg _)
  refine add_le_add_right (mll (sum_le_sum fun hn _ => sum_le_sum fun s hs => ?_) h6) (R : ℝ)⁻¹
  set G : ℕ → ℂ := fun k => F q (k + hn * d) * star (F q k)
  have hG : ∀ k : ℕ, ‖G k‖ ≤ 1 := fun k => by
   simp only [G, norm_mul, norm_star]; exact mul_le_one₀ (hF q _) (norm_nonneg _) (hF q _)
  have hq := w3 N (s * d) hN G hG
  have hh : (N : ℝ)⁻¹ * (∑ k ∈ range N, (G (k + s * d)).re) =
   (((N : ℂ)⁻¹) * ∑ k ∈ range N, G (k + s * d)).re := by
   have hc : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
   rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
  have hk : (((N : ℂ)⁻¹) * ∑ k ∈ range N, G (k + s * d)).re -
   (((N : ℂ)⁻¹) * ∑ k ∈ range N, G k).re ≤ 2 * ((R : ℝ) * (d : ℝ) / (N : ℝ)) := by
   rw [← Complex.sub_re]; refine (Complex.re_le_norm _).trans (hq.trans ?_)
   have ho : (s : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by have := mrp hs; omega)
   rw [Nat.cast_mul, ← mul_div_assoc]; exact dlr
    (mll (mlr ho (ncn d)) zero_le_two) h3.le
  change (N : ℝ)⁻¹ * (∑ k ∈ range N, (G (k + s * d)).re) ≤ _; rw [hh]; linarith
 refine (yQ (range Q) (Q : ℝ) h4 (by simp) (fun q => ‖B q‖)).trans ?_
 have hi : (Q : ℝ)⁻¹ * ∑ q ∈ range Q, ‖B q‖ ^ 2 ≤
  2 * ((Q : ℝ)⁻¹ * ∑ q ∈ range Q, ‖A q‖ ^ 2) + 8 * ((R : ℝ) * (d : ℝ) / (N : ℝ)) := by
  refine (show _ ≤ (Q : ℝ)⁻¹ * ∑ q ∈ range Q, (2 * ‖A q‖ ^ 2 + 8 * ((R : ℝ) * (d : ℝ) / (N : ℝ)))
   from mll (sls fun q _ => hb q) (ivn h4.le)).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_add,
   mul_left_comm (Q : ℝ)⁻¹, inv_mul_cancel_left₀ h4.ne']
 have hj : (Q : ℝ)⁻¹ * ∑ q ∈ range Q, ‖A q‖ ^ 2 ≤
  (R : ℝ)⁻¹ + 4 * ((R : ℝ) * (d : ℝ) / (N : ℝ)) + 2 * (R : ℝ)⁻¹ * ∑ hn ∈ fI 1 (R - 1),
   ‖((Q : ℂ)⁻¹) * ∑ q ∈ range Q, ((N : ℂ)⁻¹) * ∑ k ∈ range N, F q (k + hn * d) * star (F q k)‖ := by
  have h7 : (Q : ℝ)⁻¹ * ∑ q ∈ range Q, ‖A q‖ ^ 2 ≤
   (R : ℝ)⁻¹ + 2 * ((R : ℝ)⁻¹) ^ 2 * ∑ hn ∈ fI 1 (R - 1), ∑ _s ∈ range (R - hn),
    ((((Q : ℂ)⁻¹) * ∑ q ∈ range Q, ((N : ℂ)⁻¹) * ∑ k ∈ range N,
     F q (k + hn * d) * star (F q k)).re + 2 * ((R : ℝ) * (d : ℝ) / (N : ℝ))) := by
   refine (mll (sls fun q _ => hd q) (ivn h4.le)).trans_eq ?_
   rw [sum_add_distrib, mul_add, sum_const, card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ h4.ne', one_mul, ← mul_sum]
   congr 1; rw [← mul_assoc, mul_comm (Q : ℝ)⁻¹, mul_assoc]; congr 1
   rw [sum_comm, mul_sum]; refine scg rfl fun hn _ => ?_
   rw [sum_comm, mul_sum]; refine scg rfl fun _ _ => ?_
   rw [sum_add_distrib, mul_add, sum_const, card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ h4.ne', one_mul]
   congr 1
   have hc : ((Q : ℂ)⁻¹) = (((Q : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
   rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
  refine h7.trans ?_
  set W : ℕ → ℂ := fun hn =>
   ((Q : ℂ)⁻¹) * ∑ q ∈ range Q, ((N : ℂ)⁻¹) * ∑ k ∈ range N, F q (k + hn * d) * star (F q k)
  have h8 : ∑ hn ∈ fI 1 (R - 1), ∑ _s ∈ range (R - hn),
   ((W hn).re + 2 * ((R : ℝ) * (d : ℝ) / (N : ℝ))) ≤
   (R : ℝ) * (∑ hn ∈ fI 1 (R - 1), ‖W hn‖) + (R : ℝ) ^ 2 * (2 * ((R : ℝ) * (d : ℝ) / (N : ℝ))) := by
   have h1 : ∀ hn ∈ fI 1 (R - 1),
    ∑ _s ∈ range (R - hn), ((W hn).re + 2 * ((R : ℝ) * (d : ℝ) / (N : ℝ))) ≤
     (R : ℝ) * ‖W hn‖ + (R : ℝ) * (2 * ((R : ℝ) * (d : ℝ) / (N : ℝ))) := by
    intro hn _; rw [sum_const, card_range, nsmul_eq_mul, mul_add]
    have h9 : ((R - hn : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (Nat.sub_le R hn)
    refine add_le_add ?_ (mlr h9 (mul_nonneg zero_le_two (dvn (mul_nonneg (ncn R) (ncn d)) h3.le)))
    exact (mll (Complex.re_le_norm _) (ncn _)).trans
     (mlr h9 (norm_nonneg _))
   refine (sls h1).trans ?_
   rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
   have hp : ((R - 1 + 1 - 1 : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by omega)
   have hu : ((R - 1 + 1 - 1 : ℕ) : ℝ) * ((R : ℝ) * (2 * ((R : ℝ) * (d : ℝ) / (N : ℝ)))) ≤
    (R : ℝ) ^ 2 * (2 * ((R : ℝ) * (d : ℝ) / (N : ℝ))) := by
    refine (show _ ≤ (R : ℝ) * ((R : ℝ) * (2 * ((R : ℝ) * (d : ℝ) / (N : ℝ)))) from
     mlr hp (mul_nonneg (ncn R) (mul_nonneg zero_le_two
      (dvn (mul_nonneg (ncn R) (ncn d)) h3.le)))).trans_eq (by ring)
   linarith only [hu]
  have hl := mll h8 (mul_nonneg zero_le_two (sq_nonneg (R : ℝ)⁻¹))
  have hm : 2 * ((R : ℝ)⁻¹) ^ 2 * ((R : ℝ) * (∑ hn ∈ fI 1 (R - 1), ‖W hn‖) +
   (R : ℝ) ^ 2 * (2 * ((R : ℝ) * (d : ℝ) / (N : ℝ)))) =
   4 * ((R : ℝ) * (d : ℝ) / (N : ℝ)) + 2 * (R : ℝ)⁻¹ * ∑ hn ∈ fI 1 (R - 1), ‖W hn‖ := by
   field_simp [h5.ne']; ring
  linarith
 linarith
private noncomputable def zu (m P a : ℕ) (θ₂ : ℝ) (h0 k : ℕ) : ℂ :=
 uC (θ₂ * ((pC (((P * 2 ^ m + k + h0 * 2 ^ a) ^ 2) / 2 ^ a) : ℝ) -
  (pC (((P * 2 ^ m + k) ^ 2) / 2 ^ a) : ℝ)))
private noncomputable def zj (m P a : ℕ) (θ₂ : ℝ) (h0 h1 : ℕ) : ℂ :=
 ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), zu m P a θ₂ h0 (k + h1) * star (zu m P a θ₂ h0 k)
private lemma yn {E : Type*} [AddCommMonoid E] (m a : ℕ) (h0 : a ≤ m)
 (g : ℕ → E) :
 ∑ k ∈ range (2 ^ m), g k = ∑ q ∈ range (2 ^ (m - a)), ∑ v ∈ range (2 ^ a), g (q * 2 ^ a + v) := by
 have hm : 2 ^ m = 2 ^ (m - a) * 2 ^ a := by rw [← pow_add, nsc h0]
 rw [hm]
 induction (2 ^ (m - a)) with
 | zero => simp
 | succ Q ih =>
  rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
private lemma wg (m P a r : ℕ) (hr : 1 ≤ r) (_ : r ≤ a)
 (hM : r + a ≤ m) (θ₁ θ₂ : ℝ) :
 ‖pE m P θ₁ θ₂‖ ^ 4 ≤ 148 * ((2 : ℝ) ^ r)⁻¹ + 840 * ((2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m) +
  512 * ((2 : ℝ) ^ r / (2 : ℝ) ^ a) + 128 * (((2 : ℝ) ^ r)⁻¹) ^ 2 * ∑ hC ∈ fI 1 (2 ^ r - 1),
   ∑ hD ∈ fI 1 (2 ^ r - 1), ‖zj m P a θ₂ hC hD‖ := by
 set F : ℕ → ℂ := fun k =>
  uC (θ₁ * (pC (P * 2 ^ m + k) : ℝ) + θ₂ * (pC ((P * 2 ^ m + k) ^ 2) : ℝ))
 have hF : ∀ k : ℕ, ‖F k‖ ≤ 1 := fun _ => (z5 _).le; set R : ℕ := 2 ^ r; have hO : 1 ≤ R := n1p
 have h3 : (0 : ℝ) < (R : ℝ) := ncp (by omega); have hJ : (R : ℝ) = (2 : ℝ) ^ r := by simp [R]
 have h0 := yR 1 (2 ^ m) R (2 ^ a) (by omega) n1p hO
  (fun _ k => F k) (fun _ k => hF k)
 simp only [Nat.cast_one, inv_one, one_mul, range_one, sum_singleton,
  Nat.cast_pow, Nat.cast_ofNat] at h0
 have hi : ‖pE m P θ₁ θ₂‖ = ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), F k‖ := rfl; rw [← hi] at h0
 have h4 : (R : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ (r + a) := by rw [hJ, pow_add]
 rw [h4] at h0; set Q : ℕ := 2 ^ (m - a); have hW : 1 ≤ Q := n1p
 have h7 : (0 : ℝ) < (Q : ℝ) := ncp (by omega)
 have hL : (Q : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ m := by
  simp only [Q, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, nsc (by omega : a ≤ m)]
 set Y : ℕ → ℝ := fun hC =>
  (Q : ℝ)⁻¹ * ∑ q ∈ range Q, ‖((2 : ℂ) ^ a)⁻¹ * ∑ v ∈ range (2 ^ a), zu m P a θ₂ hC (q * 2 ^ a + v)‖
 have h8 : ∀ hC ∈ fI 1 (R - 1),
  ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), F (k + hC * 2 ^ a) * star (F k)‖ ≤
   (2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m + Y hC := by
  intro hC hI; have hK : hC < R := by have := (mem_Icc.mp hI).2; omega
  have hj : ((2 : ℂ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), F (k + hC * 2 ^ a) * star (F k)) =
   ((Q : ℂ)⁻¹) * ∑ q ∈ range Q, ((2 : ℂ) ^ a)⁻¹ * ∑ v ∈ range (2 ^ a),
    F (q * 2 ^ a + v + hC * 2 ^ a) * star (F (q * 2 ^ a + v)) := by
   rw [yn m a (by omega)]; simp_rw [← mul_sum, ← mul_assoc]; congr 1
   have hc : (Q : ℂ) * (2 : ℂ) ^ a = (2 : ℂ) ^ m := by exact_mod_cast hL
   rw [← hc, mul_inv]
  rw [hj, norm_mul, norm_inv, Complex.norm_natCast]
  have h9 : ∀ q ∈ range Q, ‖((2 : ℂ) ^ a)⁻¹ * ∑ v ∈ range (2 ^ a),
   F (q * 2 ^ a + v + hC * 2 ^ a) * star (F (q * 2 ^ a + v))‖ ≤
   (if q < Q - hC then 0 else (1 : ℝ)) + ‖((2 : ℂ) ^ a)⁻¹ * ∑ v ∈ range (2 ^ a),
    zu m P a θ₂ hC (q * 2 ^ a + v)‖ := by
   intro q hq
   split_ifs with hlt
   · rw [zero_add]; apply le_of_eq
     have ha : Q * 2 ^ a = 2 ^ m := by dsimp only [Q]; rw [← pow_add, nsc (by omega)]
     have hb : ∀ v ∈ range (2 ^ a), F (q * 2 ^ a + v + hC * 2 ^ a) * star (F (q * 2 ^ a + v)) =
      uC (θ₁ * ((pC (q + hC) : ℝ) - (pC q : ℝ))) * zu m P a θ₂ hC (q * 2 ^ a + v) := by
      intro v hv; have hP : v < 2 ^ a := mrp hv
      have hd : q * 2 ^ a + v < 2 ^ m := by
       have : (q + 1) * 2 ^ a ≤ Q * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
       rw [Nat.add_one_mul, ha] at this; omega
      have h6 : (q + hC) * 2 ^ a + v < 2 ^ m := by
       have : (q + hC + 1) * 2 ^ a ≤ Q * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
       rw [Nat.add_one_mul, ha] at this; omega
      have hX : pC (P * 2 ^ m + (q * 2 ^ a + v)) = pC P + pC q + pC v := by
       rw [zm m P _ hd, zm a q v hP, add_assoc]
      have hQ : pC (P * 2 ^ m + (q * 2 ^ a + v + hC * 2 ^ a)) = pC P + pC (q + hC) + pC v := by
       have hR : q * 2 ^ a + v + hC * 2 ^ a = (q + hC) * 2 ^ a + v := by ring
       rw [hR, zm m P _ h6, zm a (q + hC) v hP, add_assoc]
      set hE := P * 2 ^ m + (q * 2 ^ a + v); set hG := hE + hC * 2 ^ a
      have h5 : (hG ^ 2) % 2 ^ a = (hE ^ 2) % 2 ^ a := by
       have : hG ^ 2 = hE ^ 2 + (2 * hE * hC + hC ^ 2 * 2 ^ a) * 2 ^ a := by dsimp only [hG]; ring
       rw [this, Nat.add_mul_mod_self_right]
      have hk : pC (hE ^ 2) = pC ((hE ^ 2) / 2 ^ a) + pC ((hE ^ 2) % 2 ^ a) := by
       have h := yt a 0 (hE ^ 2); simp only [add_zero, pow_zero, Nat.mod_one, yf] at h; exact h
      have hl : pC (hG ^ 2) = pC ((hG ^ 2) / 2 ^ a) + pC ((hE ^ 2) % 2 ^ a) := by
       have h := yt a 0 (hG ^ 2); simp only [add_zero, pow_zero, Nat.mod_one, yf] at h
       rwa [h5] at h
      simp only [F, zu, ← wm, ← zc]
      have he : P * 2 ^ m + (q * 2 ^ a + v + hC * 2 ^ a) = hG := by dsimp only [hG, hE]; ring
      rw [hX, hQ, he, hk, hl]; congr 1; push_cast; ring
     rw [sum_congr rfl hb, ← mul_sum, mul_left_comm ((2 : ℂ) ^ a)⁻¹, norm_mul, z5, one_mul]
   · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
     rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
     refine (mll ((nsl _ _).trans ((sls (g := fun _ => (1 : ℝ)) fun v _ => ?_).trans (by simp)))
      (p2i _)).trans_eq (inv_mul_cancel₀ (p2p _).ne')
     rw [norm_mul, norm_star]; exact mul_le_one₀ (hF _) (norm_nonneg _) (hF _)
  calc
   (Q : ℝ)⁻¹ * ‖∑ q ∈ range Q, _‖ ≤
    (Q : ℝ)⁻¹ * ∑ q ∈ range Q, ((if q < Q - hC then 0 else (1 : ℝ)) +
     ‖((2 : ℂ) ^ a)⁻¹ * ∑ v ∈ range (2 ^ a), zu m P a θ₂ hC (q * 2 ^ a + v)‖) :=
    mll ((nsl _ _).trans (sls h9))
     (by positivity)
   _ = (Q : ℝ)⁻¹ * (∑ q ∈ range Q, if q < Q - hC then 0 else (1 : ℝ)) + Y hC := by
    rw [sum_add_distrib, mul_add]
   _ ≤ (2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m + Y hC := by
    refine add_le_add_left ?_ _
    have hf : (∑ q ∈ range Q, if q < Q - hC then 0 else (1 : ℝ)) ≤ (R : ℝ) := by
     have hm : ∀ q : ℕ, (if q < Q - hC then (0 : ℝ) else 1) =
      if ¬ q < Q - hC then (1 : ℝ) else 0 := fun q => by
      by_cases h : q < Q - hC <;> simp [h]
     simp_rw [hm]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
     have hn : (range Q).filter (fun q => ¬ q < Q - hC) ⊆ fO (Q - hC) Q := fun q hq => mem_Ico.mpr
       ⟨by have := (mfp hq).2; omega, mrp (mfp hq).1⟩
     have hc : ((range Q).filter (fun q => ¬ q < Q - hC)).card ≤ R :=
      (card_le_card hn).trans (by rw [Nat.card_Ico]; omega)
     exact Nat.cast_le.mpr hc
    exact (mll hf (by positivity)).trans_eq
     (by rw [← h4, ← hL]; field_simp [h7.ne'])
 have hB : ‖pE m P θ₁ θ₂‖ ^ 2 ≤ (2 * (R : ℝ)⁻¹ + 20 * ((2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m)) +
   4 * (R : ℝ)⁻¹ * ∑ hC ∈ fI 1 (R - 1), Y hC := by
  have hg : ∑ hC ∈ fI 1 (R - 1),
   ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), F (k + hC * 2 ^ a) * star (F k)‖ ≤
   (R : ℝ) * ((2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m) + ∑ hC ∈ fI 1 (R - 1), Y hC := by
   refine (sls h8).trans ?_
   rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
   have hS : ((R - 1 + 1 - 1 : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by omega)
   have hV : (0 : ℝ) ≤ (2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m := dvn (p2n _) (p2n m); linarith [mlr hS hV]
  have hY := mll hg (mul_nonneg zero_le_four (ivn (ncn R)))
  have hp : 4 * (R : ℝ)⁻¹ * ((R : ℝ) * ((2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m) +
   ∑ hC ∈ fI 1 (R - 1), Y hC) =
   4 * ((2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m) + 4 * (R : ℝ)⁻¹ * ∑ hC ∈ fI 1 (R - 1), Y hC := by
   rw [mul_add, mul_assoc (4 : ℝ), ← mul_assoc (R : ℝ)⁻¹, inv_mul_cancel₀ h3.ne', one_mul]
  linarith
 have hh : ∀ hC ∈ fI 1 (R - 1), Y hC ^ 2 ≤ 2 * (R : ℝ)⁻¹ + 16 * ((R : ℝ) / (2 : ℝ) ^ a) +
  4 * (R : ℝ)⁻¹ * ∑ hD ∈ fI 1 (R - 1), ‖zj m P a θ₂ hC hD‖ := by
  intro hC _; have hN := yR Q (2 ^ a) R 1 hW n1p hO
   (fun q v => zu m P a θ₂ hC (q * 2 ^ a + v))
   (fun _ _ => (z5 _).le)
  simp only [Nat.cast_one, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hN
  refine hN.trans (add_le_add_right (mll (sls fun hD _ => le_of_eq ?_) (by positivity)) _)
  congr 1; unfold zj; rw [yn m a (by omega)]; simp_rw [← mul_sum, ← mul_assoc, add_assoc]; congr 1
  have hc : (Q : ℂ) * (2 : ℂ) ^ a = (2 : ℂ) ^ m := by exact_mod_cast hL
  rw [← hc, mul_inv]
 set E : ℝ := 2 * (R : ℝ)⁻¹ + 20 * ((2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m)
 have hs : E ≤ 21 := by
  have h1 : (R : ℝ)⁻¹ ≤ 1 / 2 := by
   have hT : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    simpa using (p2r hr : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ r)
   rw [hJ, one_div]; exact iva two_pos hT
  have h2 : (2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m ≤ 1 := (dlo (p2p m)).mpr (p2r hM)
  dsimp only [E]; linarith
 have hx : 2 * E ^ 2 ≤ 84 * (R : ℝ)⁻¹ + 840 * ((2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m) := by
  have ht : 0 ≤ E := by positivity
  have h1 : 2 * E ^ 2 ≤ 42 * E := by rw [sq]; linarith only [mlr hs ht]
  have h2 : 42 * E = 84 * (R : ℝ)⁻¹ + 840 * ((2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m) := by
   dsimp only [E]; ring
  linarith
 have hu : ‖pE m P θ₁ θ₂‖ ^ 4 ≤ 2 * E ^ 2 + 32 * ((R : ℝ)⁻¹ * ∑ hC ∈ fI 1 (R - 1), Y hC ^ 2) := by
  set hH : ℝ := (R : ℝ)⁻¹ * ∑ hC ∈ fI 1 (R - 1), Y hC
  have hy : hH ^ 2 ≤ (R : ℝ)⁻¹ * ∑ hC ∈ fI 1 (R - 1), Y hC ^ 2 := yQ _ (R : ℝ) h3
   (by rw [Nat.card_Icc]; exact_mod_cast (show R - 1 + 1 - 1 ≤ R by omega)) Y
  have h1 : ‖pE m P θ₁ θ₂‖ ^ 2 ≤ E + 4 * hH := by simpa only [E, hH, mul_assoc] using hB
  have ho : ‖pE m P θ₁ θ₂‖ ^ 4 = (‖pE m P θ₁ θ₂‖ ^ 2) ^ 2 := by ring
  have h2 : (E + 4 * hH) ^ 2 ≤ 2 * E ^ 2 + 32 * hH ^ 2 :=
   sub_nonneg.mp ((sq_nonneg (E - 4 * hH)).trans_eq (by ring))
  rw [ho]; exact (ppl (sq_nonneg _) h1 2).trans (h2.trans (by linarith only [hy]))
 have hw : (R : ℝ)⁻¹ * (∑ hC ∈ fI 1 (R - 1), Y hC ^ 2) ≤
  2 * (R : ℝ)⁻¹ + 16 * ((R : ℝ) / (2 : ℝ) ^ a) + 4 * ((R : ℝ)⁻¹) ^ 2 * ∑ hC ∈ fI 1 (R - 1),
    ∑ hD ∈ fI 1 (R - 1), ‖zj m P a θ₂ hC hD‖ := by
  refine (mll (sls hh) (by positivity)).trans ?_
  rw [sum_add_distrib, mul_add, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum]
  have hU : ((R - 1 + 1 - 1 : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by omega)
  have hz : (R : ℝ)⁻¹ * (((R - 1 + 1 - 1 : ℕ) : ℝ) *
   (2 * (R : ℝ)⁻¹ + 16 * ((R : ℝ) / (2 : ℝ) ^ a))) ≤ 2 * (R : ℝ)⁻¹ + 16 * ((R : ℝ) / (2 : ℝ) ^ a) :=
   (mll (mlr hU (by positivity))
    (by positivity)).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ h3.ne', one_mul])
  have hA : (R : ℝ)⁻¹ * (4 * (R : ℝ)⁻¹ * ∑ hC ∈ fI 1 (R - 1),
   ∑ hD ∈ fI 1 (R - 1), ‖zj m P a θ₂ hC hD‖) =
   4 * ((R : ℝ)⁻¹) ^ 2 * ∑ hC ∈ fI 1 (R - 1), ∑ hD ∈ fI 1 (R - 1), ‖zj m P a θ₂ hC hD‖ := by ring
  linarith
 rw [← hJ]; linarith
private noncomputable def zv (m P a μ T : ℕ) (θ₂ : ℝ) (h1 h0 : ℕ) : ℂ :=
 ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), zg μ T θ₂
  ((((P * 2 ^ m + k + h0) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a + ((2 * h1 * (k + h0) : ℕ) : ℝ)) *
  star (zg μ T θ₂ ((((P * 2 ^ m + k + h0) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a)) *
  star (zg μ T θ₂ ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a + ((2 * h1 * k : ℕ) : ℝ))) *
  zg μ T θ₂ ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a)
private lemma ww (N a : ℕ) :
 ⌊(N : ℝ) / (2 : ℝ) ^ a⌋ = ((N / 2 ^ a : ℕ) : ℤ) := by
 rw [Int.floor_eq_iff]; have h0 : (0 : ℝ) < (2 : ℝ) ^ a := pow_pos two_pos _
 have h2 : N = 2 ^ a * (N / 2 ^ a) + N % 2 ^ a := (Nat.div_add_mod N (2 ^ a)).symm
 have h1 : ((N % 2 ^ a : ℕ) : ℝ) < (2 : ℝ) ^ a := by exact_mod_cast Nat.mod_lt N (n2p a)
 have hn : (N : ℝ) = (2 : ℝ) ^ a * ((N / 2 ^ a : ℕ) : ℝ) + ((N % 2 ^ a : ℕ) : ℝ) := by
  conv_lhs => rw [h2]
  push_cast; ring
 have h3 : (0 : ℝ) ≤ ((N % 2 ^ a : ℕ) : ℝ) := ncn _; simp only [Int.cast_natCast]
 exact ⟨(le_div_iff₀ h0).mpr (by linarith), (div_lt_iff₀ h0).mpr (by linarith)⟩
private lemma yi (m P a μ h2 k : ℕ) (hμa : μ ≤ a) (h5 : a ≤ m) (θ₂ : ℝ) :
 zC θ₂ ((((P * 2 ^ m + k + h2 * 2 ^ a) ^ 2) / 2 ^ a) % 2 ^ μ) = zk μ θ₂
  ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a + ((2 * h2 * k : ℕ) : ℝ)) := by
 unfold zk
 have h4 : ⌊(((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a + ((2 * h2 * k : ℕ) : ℝ)⌋ =
  ((((P * 2 ^ m + k) ^ 2) / 2 ^ a + 2 * h2 * k : ℕ) : ℤ) := by
  have h1 := Int.floor_add_intCast ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a)
   ((2 * h2 * k : ℕ) : ℤ)
  simp only [Int.cast_natCast] at h1; rw [h1, ww]; push_cast; rfl
 rw [h4]
 have h0 : ∀ N : ℕ, zf μ (N : ℤ) = N % 2 ^ μ := fun N => by
  unfold zf
  have h1 : (N : ℤ) % (2 : ℤ) ^ μ = ((N % 2 ^ μ : ℕ) : ℤ) := by push_cast; rfl
  change ((N : ℤ) % (2 : ℤ) ^ μ).toNat = N % 2 ^ μ; rw [h1, Int.toNat_natCast]
 rw [h0]; congr 1
 have h3 : (P * 2 ^ m + k + h2 * 2 ^ a) ^ 2 = (P * 2 ^ m + k) ^ 2 +
  (2 * h2 * k + (2 * h2 * P * 2 ^ (m - μ) + h2 ^ 2 * 2 ^ (a - μ)) * 2 ^ μ) * 2 ^ a := by
  have hmμ : 2 ^ (m - μ) * 2 ^ μ = 2 ^ m := by rw [← pow_add, nsc (by omega)]
  have haμ : 2 ^ (a - μ) * 2 ^ μ = 2 ^ a := by rw [← pow_add, nsc hμa]
  refine (show _ = (P * 2 ^ m + k) ^ 2 + (2 * h2 * k + 2 * h2 * P * 2 ^ m + h2 ^ 2 * 2 ^ a) * 2 ^ a
   by
   ring).trans ?_
  rw [← hmμ, ← haμ]; ring
 rw [h3, Nat.add_mul_div_right _ _ (n2p a), ← add_assoc, Nat.add_mul_mod_self_right]
private lemma wx (h1 h4 h5 h7 h8 h6 h3 h2 : ℂ)
 (ha : ‖h1‖ ≤ 1) (he : ‖h4‖ ≤ 1) (hg : ‖h5‖ ≤ 1)
 (hh : ‖h6‖ ≤ 1) (hf : ‖h3‖ ≤ 1) (h9 : ‖h2‖ ≤ 1) :
 ‖h1 * star h4 * star h5 * h7 - h8 * star h6 * star h3 * h2‖ ≤
  ‖h1 - h8‖ + ‖h4 - h6‖ + ‖h5 - h3‖ + ‖h7 - h2‖ := by
 have h0 : h1 * star h4 * star h5 * h7 - h8 * star h6 * star h3 * h2 =
  ((h1 - h8) * (star h6 * star h3 * h2) + (h1 * star (h4 - h6)) * (star h3 * h2)) +
   ((h1 * star h4 * star (h5 - h3)) * h2 + (h1 * star h4 * star h5) * (h7 - h2)) := by
  simp only [star_sub]; ring
 have hb : ∀ x y : ℂ, ‖y‖ ≤ 1 → ‖x * y‖ ≤ ‖x‖ := fun x y hy => by
  rw [norm_mul]; exact mlo (norm_nonneg x) hy
 have hj : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖x * y‖ ≤ ‖y‖ := fun x y hx => by
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg y) hx
 have t1 : ‖(h1 - h8) * (star h6 * star h3 * h2)‖ ≤ ‖h1 - h8‖ :=
  hb _ _ ((hb _ _ h9).trans ((hb _ _ (by simpa using hf)).trans (by simpa using hh)))
 have t2 : ‖(h1 * star (h4 - h6)) * (star h3 * h2)‖ ≤ ‖h4 - h6‖ :=
  (hb _ _ ((hb _ _ h9).trans (by simpa using hf))).trans
   ((hj _ _ ha).trans (by rw [norm_star]))
 have t3 : ‖(h1 * star h4 * star (h5 - h3)) * h2‖ ≤ ‖h5 - h3‖ := (hb _ _ h9).trans
  ((hj _ _ ((hb _ _ (by simpa using he)).trans ha)).trans (by rw [norm_star]))
 have t4 : ‖(h1 * star h4 * star h5) * (h7 - h2)‖ ≤ ‖h7 - h2‖ :=
  hj _ _ ((hb _ _ (by simpa using hg)).trans ((hb _ _ (by simpa using he)).trans ha))
 rw [h0]; have u1 := (norm_add_le _ _).trans (add_le_add t1 t2)
 have u2 := (norm_add_le _ _).trans (add_le_add t3 t4); exact (norm_add_le _ _).trans (by linarith)
private lemma yI (m L r P a μ : ℕ) (hr : 4 ≤ r) (hK : r ≤ L)
 (hx : 3 * r ≤ a) (hH : r + a ≤ m) (hμa : μ ≤ a) (hb : a + μ = m + L + 3 * r)
 (hP : P < 2 ^ L) (θ₂ : ℝ) {hf h9 : ℕ} (hw : hf < 2 ^ r) (hs : h9 < 2 ^ r) :
 ‖zj m P a θ₂ hf h9 - zv m P a μ (2 ^ (3 * r)) θ₂ hf h9‖ ≤ 456 * ((2 : ℝ) ^ r)⁻¹ := by
 set T : ℕ := 2 ^ (3 * r); have hv : 1 ≤ T := n1p; set B : ℕ := 2 ^ (m + L + 3 * r)
 set hh : ℕ → ℝ := fun k => (((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a
 set hm : ℕ → ℝ := fun k => (((P * 2 ^ m + k + h9) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a
 set ho : ℕ → ℝ := fun k => hh k + ((2 * hf * k : ℕ) : ℝ)
 set hq : ℕ → ℝ := fun k => hm k + ((2 * hf * (k + h9) : ℕ) : ℝ)
 set ha : ℕ → ℂ := fun k =>
  zk μ θ₂ (hq k) * star (zk μ θ₂ (hm k)) * star (zk μ θ₂ (ho k)) * zk μ θ₂ (hh k)
 set ht : ℕ → ℂ := fun k =>
  zg μ T θ₂ (hq k) * star (zg μ T θ₂ (hm k)) * star (zg μ T θ₂ (ho k)) * zg μ T θ₂ (hh k)
 set hg : ℕ → ℂ := fun k =>
  zu m P a θ₂ hf (k + h9) * star (zu m P a θ₂ hf k)
 have h8 : ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), (hg k - ha k)‖ ≤ 384 * ((2 : ℝ) ^ r)⁻¹ := by
  set hp := (range (2 ^ m)).filter (fun k =>
   ((P * 2 ^ m + k + hf * 2 ^ a + h9) ^ 2) / B ≠ ((P * 2 ^ m + k + hf * 2 ^ a) ^ 2) / B)
  set hn := (range (2 ^ m)).filter (fun k =>
   ((P * 2 ^ m + k + 0 + h9) ^ 2) / B ≠ ((P * 2 ^ m + k + 0) ^ 2) / B)
  have hu : hf * 2 ^ a < 2 ^ m := (Nat.mul_lt_mul_of_pos_right hw (n2p a)).trans_le
   (by rw [← pow_add]; exact n2r hH)
  have hC : hp.card ≤ 96 * 2 ^ (m - r) := yE m L r P (hf * 2 ^ a) h9 hr hK (by omega) hP hu hs
  have hG : hn.card ≤ 96 * 2 ^ (m - r) := yE m L r P 0 h9 hr hK (by omega) hP (n2p m) hs
  have hF : ∀ k ∈ range (2 ^ m), ‖hg k - ha k‖ ≤ if k ∈ hp ∪ hn then (2 : ℝ) else 0 := by
   intro k hk
   split_ifs with hmem
   · have h1 : ‖hg k‖ = 1 := by simp [hg, zu, z5]
     have h2 : ‖ha k‖ = 1 := by simp [ha, zG]
     exact (norm_sub_le _ _).trans (by linarith)
   · have hO : ((P * 2 ^ m + k + hf * 2 ^ a + h9) ^ 2) / 2 ^ (a + μ) =
      ((P * 2 ^ m + k + hf * 2 ^ a) ^ 2) / 2 ^ (a + μ) := by
      have : k ∉ hp := fun h => hmem (Finset.mem_union_left _ h)
      simp only [hp, B, ← hb, mem_filter, hk, true_and, not_not] at this; exact this
     have hU : ((P * 2 ^ m + k + h9) ^ 2) / 2 ^ (a + μ) = ((P * 2 ^ m + k) ^ 2) / 2 ^ (a + μ) := by
      have : k ∉ hn := fun h => hmem (Finset.mem_union_right _ h)
      simp only [hn, B, ← hb, add_zero, mem_filter, hk, true_and, not_not] at this; exact this
     have h0 : ∀ N : ℕ, pC (N / 2 ^ a) =
      pC (N / 2 ^ (a + μ)) + pC ((N / 2 ^ a) % 2 ^ μ) := fun N => by
      rw [pow_add, ← Nat.div_div_eq_div_mul, ← zm μ _ _ (Nat.mod_lt _ (n2p μ))]; congr 1
      have h := Nat.div_add_mod (N / 2 ^ a) (2 ^ μ); linarith
     have hL := yi m P a μ hf (k + h9) hμa (by omega) θ₂
     have hR := yi m P a μ hf k hμa (by omega) θ₂
     have hI : ∀ c : ℕ, zC θ₂ ((((P * 2 ^ m + c) ^ 2) / 2 ^ a) % 2 ^ μ) =
      zk μ θ₂ ((((P * 2 ^ m + c) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a) := fun c => by
      simpa using yi m P a μ 0 c hμa (by omega) θ₂
     have hJ := hI (k + h9); have hM := hI k
     have hD : hg k = ha k := by
      simp only [ha, hq, hm, ho, hh, ← add_assoc] at hL hJ ⊢
      rw [← hL, ← hJ, ← hR, ← hM]; simp only [hg, zu, zC, ← wm, ← zc, ← add_assoc]
      rw [h0 ((P * 2 ^ m + k + h9 + hf * 2 ^ a) ^ 2), h0 ((P * 2 ^ m + k + h9) ^ 2),
       h0 ((P * 2 ^ m + k + hf * 2 ^ a) ^ 2),
       h0 ((P * 2 ^ m + k) ^ 2),
       show P * 2 ^ m + k + h9 + hf * 2 ^ a = P * 2 ^ m + k + hf * 2 ^ a + h9 by ring,
       hO, hU]
      congr 1; push_cast; ring
     rw [hD, sub_self, norm_zero]
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  have hy : ((hp ∪ hn).card : ℝ) ≤ 192 * (2 : ℝ) ^ (m - r) := by
   exact_mod_cast ((card_union_le hp hn).trans (by omega) :
    (hp ∪ hn).card ≤ 192 * 2 ^ (m - r))
  have h6 : (range (2 ^ m)).filter (fun k => k ∈ hp ∪ hn) ⊆ hp ∪ hn := fun _ h => (mfp h).2
  refine (show _ ≤ ((2 : ℝ) ^ m)⁻¹ * (2 * ((hp ∪ hn).card : ℝ)) by
   refine mll ((nsl _ _).trans ((sls hF).trans ?_)) (by positivity)
   rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
   exact mll (Nat.cast_le.mpr (card_le_card h6)) zero_le_two).trans ?_
  refine (show _ ≤ ((2 : ℝ) ^ m)⁻¹ * (2 * (192 * (2 : ℝ) ^ (m - r))) from
   mll (by linarith) (by positivity)).trans_eq ?_
  have hE : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r := by rw [← pow_add, nsc (by omega)]
  rw [hE]; field_simp; ring
 have hV : ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), (ha k - ht k)‖ ≤ 72 * ((2 : ℝ) ^ r)⁻¹ := by
  set hj := (range (2 ^ m)).filter (fun k =>
   z0 ((((k + P * 2 ^ m) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a) < ((2 : ℝ) ^ r)⁻¹)
  set hl := (range (2 ^ m)).filter (fun k =>
   z0 ((((k + (P * 2 ^ m + h9)) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a) < ((2 : ℝ) ^ r)⁻¹)
  have hB : hj.card ≤ 17 * 2 ^ (m - r) := zY m a r (P * 2 ^ m) (by omega) hx (by omega)
  have hA : hl.card ≤ 17 * 2 ^ (m - r) := zY m a r (P * 2 ^ m + h9) (by omega) hx (by omega)
  have hF : ∀ k ∈ range (2 ^ m), ‖ha k - ht k‖ ≤
   (if k ∈ hj ∪ hl then (2 : ℝ) else 0) + 4 * ((2 : ℝ) ^ r)⁻¹ := by
   intro k hk
   split_ifs with hmem
   · have h1 : ‖ha k‖ ≤ 1 := by simp [ha, zG]
     have h2 : ‖ht k‖ ≤ 1 := by
      simp only [ht, norm_mul, norm_star]
      exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (zn μ T hv θ₂ _) (norm_nonneg _)
       (zn μ T hv θ₂ _)) (norm_nonneg _)
       (zn μ T hv θ₂ _)) (norm_nonneg _)
       (zn μ T hv θ₂ _)
     have h3 : ‖ha k - ht k‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
     have h4 : (0 : ℝ) ≤ 4 * ((2 : ℝ) ^ r)⁻¹ := mul_nonneg zero_le_four (p2i r); linarith
   · rw [zero_add, norm_sub_rev]
     have hN : ((2 : ℝ) ^ r)⁻¹ ≤ z0 (hh k) := by
      have : k ∉ hj := fun h => hmem (Finset.mem_union_left _ h)
      simp only [hj, mem_filter, hk, true_and, not_lt] at this
      simpa only [hh, add_comm k (P * 2 ^ m)] using this
     have hQ : ((2 : ℝ) ^ r)⁻¹ ≤ z0 (hm k) := by
      have : k ∉ hl := fun h => hmem (Finset.mem_union_right _ h)
      simp only [hl, mem_filter, hk, true_and, not_lt] at this
      have hD : k + (P * 2 ^ m + h9) = P * 2 ^ m + k + h9 := by ring
      rwa [hD] at this
     have hT : ((2 : ℝ) ^ r)⁻¹ ≤ z0 (ho k) := by
      have he : z0 (ho k) = z0 (hh k) := by
       simpa only [ho, Int.cast_natCast] using
        zE (hh k) ((2 * hf * k : ℕ) : ℤ)
      rwa [he]
     have hS : ((2 : ℝ) ^ r)⁻¹ ≤ z0 (hq k) := by
      have he : z0 (hq k) = z0 (hm k) := by
       simpa only [hq, Int.cast_natCast] using
        zE (hm k) ((2 * hf * (k + h9) : ℕ) : ℤ)
      rwa [he]
     have hz : ((2 : ℝ) ^ (2 * r))⁻¹ ≤ ((2 : ℝ) ^ r)⁻¹ := iva (p2p _) (p2r (by omega))
     have e1 := (y0 μ r (by omega) θ₂ (hq k) hS).trans hz
     have e2 := (y0 μ r (by omega) θ₂ (hm k) hQ).trans hz
     have e3 := (y0 μ r (by omega) θ₂ (ho k) hT).trans hz
     have e4 := (y0 μ r (by omega) θ₂ (hh k) hN).trans hz; have hW := wx
      (zg μ T θ₂ (hq k)) (zg μ T θ₂ (hm k))
      (zg μ T θ₂ (ho k)) (zg μ T θ₂ (hh k))
      (zk μ θ₂ (hq k)) (zk μ θ₂ (hm k))
      (zk μ θ₂ (ho k)) (zk μ θ₂ (hh k))
      (zn μ T hv θ₂ _) (zn μ T hv θ₂ _)
      (zn μ T hv θ₂ _)
      (zG μ θ₂ _).le (zG μ θ₂ _).le (zG μ θ₂ _).le
     linarith
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  have hy : ((hj ∪ hl).card : ℝ) ≤ 34 * (2 : ℝ) ^ (m - r) := by
   exact_mod_cast ((card_union_le hj hl).trans (by omega) :
    (hj ∪ hl).card ≤ 34 * 2 ^ (m - r))
  have h7 : (range (2 ^ m)).filter (fun k => k ∈ hj ∪ hl) ⊆ hj ∪ hl := fun _ h => (mfp h).2
  refine (show _ ≤ ((2 : ℝ) ^ m)⁻¹ * (2 * ((hj ∪ hl).card : ℝ) + (2 : ℝ) ^ m * (4 * ((2 : ℝ) ^
   r)⁻¹)) by
   refine mll ((nsl _ _).trans ((sls hF).trans ?_)) (by positivity)
   rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_comm _ (2 : ℝ)]
   have hX : ((Finset.filter (fun k => k ∈ hj ∪ hl) (range (2 ^ m))).card : ℝ) ≤
    ((hj ∪ hl).card : ℝ) := Nat.cast_le.mpr (card_le_card h7)
   linarith).trans ?_
  refine (show _ ≤ ((2 : ℝ) ^ m)⁻¹ * (2 * (34 * (2 : ℝ) ^ (m - r)) + (2 : ℝ) ^ m * (4 * ((2 : ℝ) ^
   r)⁻¹)) from mll (by linarith) (by positivity)).trans_eq ?_
  have hE : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r := by rw [← pow_add, nsc (by omega)]
  rw [hE]; field_simp; ring
 have h5 : zj m P a θ₂ hf h9 - zv m P a μ T θ₂ hf h9 =
  ((2 : ℂ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), (hg k - ha k)) +
   ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), (ha k - ht k) := by
  simp only [zj, zv, hg, ha, ht, hq, hm, ho, hh,
   ← mul_add, sub_add_sub_cancel, ← mul_sub, sum_sub_distrib]
 rw [h5]; exact (norm_add_le _ _).trans (by linarith)
private def zP : ℕ → ℕ
 | 0 => 0
 | n + 1 => if (n + 1) % 2 = 0 then zP ((n + 1) / 2) + 1 else 0
private lemma yw : ∀ n : ℕ, 1 ≤ n → ∃ u : ℕ, Odd u ∧ n = 2 ^ zP n * u
 | 0, h => by omega
 | n + 1, _ => by
  rw [zP]
  split_ifs with hev
  · rcases yw ((n + 1) / 2) (by omega) with ⟨u, hu, h0⟩
    refine ⟨u, hu, ?_⟩
    have h2 : n + 1 = 2 * ((n + 1) / 2) := by omega
    refine (show _ = 2 * (2 ^ zP ((n + 1) / 2) * u) by rw [← h0]; exact h2).trans ?_
    rw [pow_succ]; ring
  · exact ⟨n + 1, Nat.odd_iff.mpr (by omega), by simp⟩
private lemma wu {n r : ℕ} (hn : 1 ≤ n) (h3 : n < 2 ^ r) : zP n < r := by
 rcases yw n hn with ⟨u, hu, h0⟩
 by_contra hge; push Not at hge
 have h2 : 1 ≤ u := by rcases hu with ⟨t, rfl⟩; omega
 have h1 : 2 ^ r ≤ n := by rw [h0]; exact (n2r hge).trans (Nat.le_mul_of_pos_right _ h2)
 omega
private lemma wy (r : ℕ) :
 ∑ n ∈ fI 1 (2 ^ r - 1), (2 : ℝ) ^ (zP n + 1) ≤ (r : ℝ) * (2 : ℝ) ^ r := by
 have h0 : ∀ n ∈ fI 1 (2 ^ r - 1), zP n ∈ range r := fun n hn => by
  rcases mem_Icc.mp hn with ⟨h1, h2⟩; have : 1 ≤ 2 ^ r := n1p; exact mrm (wu h1 (by omega))
 rw [← sum_fiberwise_of_maps_to h0]
 have h4 : ∀ v ∈ range r, ∑ n ∈ (fI 1 (2 ^ r - 1)).filter (fun n => zP n = v),
  (2 : ℝ) ^ (zP n + 1) ≤ (2 : ℝ) ^ r := by
  intro v hv; have hl : v < r := mrp hv
  rw [sum_congr rfl fun n hn => by rw [(mfp hn).2], sum_const, nsmul_eq_mul]
  have h3 : ((fI 1 (2 ^ r - 1)).filter (fun n => zP n = v)).card ≤ 2 ^ (r - 1 - v) := by
   refine (card_le_card_of_injOn (fun n => (n / 2 ^ v) / 2) (fun n hn => ?_)
    (fun a ha b hb e => ?_)).trans (by rw [card_range])
   · rcases mfp hn with ⟨hI, _⟩
     rcases mem_Icc.mp hI with ⟨_, h2⟩; have he : 1 ≤ 2 ^ r := n1p
     have h5 : 2 ^ (r - 1 - v) * (2 ^ v * 2) = 2 ^ r := by
      refine (show _ = 2 ^ (r - 1 - v) * 2 ^ (v + 1) by ring).trans ?_
      rw [← pow_add]; congr 1; omega
     change (n / 2 ^ v) / 2 ∈ range (2 ^ (r - 1 - v)); rw [mem_range, Nat.div_div_eq_div_mul]
     exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (n2p v) zero_lt_two)).mpr (by rw [h5]; omega)
   · rcases mfp ha with ⟨hf, hg⟩
     rcases mfp hb with ⟨hj, h9⟩; rcases yw a (mem_Icc.mp hf).1 with ⟨ua, hk, h8⟩
     rcases yw b (mem_Icc.mp hj).1 with ⟨ub, hh, h7⟩; rw [hg] at h8; rw [h9] at h7; dsimp only at e
     rw [h8, Nat.mul_div_cancel_left _ (n2p v), h7, Nat.mul_div_cancel_left _ (n2p v)] at e
     have ma : ua % 2 = 1 := Nat.odd_iff.mp hk; have mb : ub % 2 = 1 := Nat.odd_iff.mp hh
     have h6 : ua = ub := by have := Nat.div_add_mod ua 2; have := Nat.div_add_mod ub 2; omega
     rw [h8, h7, h6]
  refine (show _ ≤ (2 : ℝ) ^ (r - 1 - v) * (2 : ℝ) ^ (v + 1) from
   mlr (by exact_mod_cast h3) (by positivity)).trans_eq ?_
  rw [← pow_add]; congr 1; omega
 exact (sls h4).trans_eq (by simp)
private def z3 (μ h : ℕ) (t : ℤ) : ℤ := (h : ℤ) + (2 : ℤ) ^ μ * t
private noncomputable def zs (m P a μ h7 h0 h1 hf h6 he : ℕ)
 (hb h9 h8 ha : ℤ) : ℂ :=
 let h3 := z3 μ h1 hb; let h2 := z3 μ hf h9; let h5 := z3 μ h6 h8; let h4 := z3 μ he ha
 let b := a + μ; let A : ℤ := h3 - h2 - h5 + h4
 let β : ℝ := ((A : ℝ) * (2 * (P : ℝ) * (2 : ℝ) ^ m) +
  2 * (h0 : ℝ) * ((h3 - h2 : ℤ) : ℝ)) / (2 : ℝ) ^ b +
  2 * (h7 : ℝ) * ((h1 : ℝ) - (h6 : ℝ)) / (2 : ℝ) ^ μ
 let γ : ℝ := ((h3 - h2 : ℤ) : ℝ) * ((P * 2 ^ m + h0 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ b +
  ((h4 - h5 : ℤ) : ℝ) * ((P * 2 ^ m : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ b +
  2 * (h7 : ℝ) * (h0 : ℝ) * (h1 : ℝ) / (2 : ℝ) ^ μ
 ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), uC ((A : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ b + β * (k : ℝ) + γ)
private lemma yV (m P a μ T hb hf : ℕ) (hT : 1 ≤ T) (θ₂ : ℝ) :
 ‖zv m P a μ T θ₂ hb hf‖ ≤ ∑ t ∈ (fO (-(T : ℤ)) (T : ℤ) ×ˢ fO (-(T : ℤ)) (T : ℤ)) ×ˢ
   (fO (-(T : ℤ)) (T : ℤ) ×ˢ fO (-(T : ℤ)) (T : ℤ)),
   (zd t.1.1 * zd t.1.2 * zd t.2.1 * zd t.2.2) *
    ∑ h ∈ (range (2 ^ μ) ×ˢ range (2 ^ μ)) ×ˢ (range (2 ^ μ) ×ˢ range (2 ^ μ)),
     (‖z9 μ θ₂ h.1.1‖ * ‖z9 μ θ₂ h.1.2‖ * ‖z9 μ θ₂ h.2.1‖ * ‖z9 μ θ₂ h.2.2‖) *
      ‖zs m P a μ hb hf h.1.1 h.1.2 h.2.1 h.2.2
       t.1.1 t.1.2 t.2.1 t.2.2‖ := by
 set It := fO (-(T : ℤ)) (T : ℤ); set Ih := range (2 ^ μ); set hm : ℕ → ℤ → ℕ → ℂ := fun h t k =>
  uC ((z3 μ h t : ℝ) * ((((P * 2 ^ m + k + hf) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a +
   ((2 * hb * (k + hf) : ℕ) : ℝ)) / (2 : ℝ) ^ μ)
 set hr : ℕ → ℤ → ℕ → ℂ := fun h t k =>
  star (uC ((z3 μ h t : ℝ) * ((((P * 2 ^ m + k + hf) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a) / (2 : ℝ) ^ μ))
 set hn : ℕ → ℤ → ℕ → ℂ := fun h t k =>
  star (uC ((z3 μ h t : ℝ) * ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a +
   ((2 * hb * k : ℕ) : ℝ)) / (2 : ℝ) ^ μ))
 set hp : ℕ → ℤ → ℕ → ℂ := fun h t k =>
  uC ((z3 μ h t : ℝ) * ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a) / (2 : ℝ) ^ μ)
 have h5 : ∀ (hg hq hj hs : ℕ) (hk ho hl hw : ℤ), ((2 : ℂ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m),
  hm hg hk k * hr hq ho k * hn hj hl k * hp hs hw k) =
  zs m P a μ hb hf hg hq hj hs hk ho hl hw := by
  intro hg hq hj hs hk ho hl hw; unfold zs
  congr 1; refine scg rfl fun k _ => ?_
  have h3 : (2 : ℝ) ^ a ≠ 0 := (p2p _).ne'; have h0 : (2 : ℝ) ^ μ ≠ 0 := (p2p _).ne'
  have h6 : uC ((z3 μ hg hk : ℝ) * ((2 * hb * (k + hf) : ℕ) : ℝ) / (2 : ℝ) ^ μ) =
   unitChar (2 * (hb : ℝ) * ((k : ℝ) + (hf : ℝ)) * (hg : ℝ) / (2 : ℝ) ^ μ) := by
   have he : (z3 μ hg hk : ℝ) * ((2 * hb * (k + hf) : ℕ) : ℝ) / (2 : ℝ) ^ μ =
    2 * (hb : ℝ) * ((k : ℝ) + (hf : ℝ)) * (hg : ℝ) / (2 : ℝ) ^ μ +
     ((hk * ((2 * hb * (k + hf) : ℕ) : ℤ) : ℤ) : ℝ) := by
    simp only [z3]; push_cast; field_simp [h0]
   rw [he, zw]
  have h7 : uC ((z3 μ hj hl : ℝ) * ((2 * hb * k : ℕ) : ℝ) / (2 : ℝ) ^ μ) =
   uC (2 * (hb : ℝ) * (k : ℝ) * (hj : ℝ) / (2 : ℝ) ^ μ) := by
   have he : (z3 μ hj hl : ℝ) * ((2 * hb * k : ℕ) : ℝ) / (2 : ℝ) ^ μ =
    2 * (hb : ℝ) * (k : ℝ) * (hj : ℝ) / (2 : ℝ) ^ μ + ((hl * ((2 * hb * k : ℕ) : ℤ) : ℤ) : ℝ) := by
    simp only [z3]; push_cast; field_simp [h0]
   rw [he, zw]
  have hM : hm hg hk k = uC ((z3 μ hg hk : ℝ) *
   ((P * 2 ^ m + k + hf : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (a + μ)) *
   uC (2 * (hb : ℝ) * ((k : ℝ) + (hf : ℝ)) * (hg : ℝ) / (2 : ℝ) ^ μ) := by
   dsimp only [hm]; rw [mul_add, add_div, zc, h6]; congr 2
   rw [pow_add]; push_cast; field_simp [h3, h0]
  have hH : hn hj hl k = uC (-((z3 μ hj hl : ℝ) *
   ((P * 2 ^ m + k : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (a + μ))) *
   uC (-(2 * (hb : ℝ) * (k : ℝ) * (hj : ℝ) / (2 : ℝ) ^ μ)) := by
   dsimp only [hn]; rw [mul_add, add_div, zc, h7, star_mul', ← zT, ← zT]; congr 2
   congr 1; rw [pow_add]; push_cast; field_simp [h3, h0]
  simp only [hM, hH, hr, hp, ← zT, ← zc, pow_add, Nat.cast_pow]
  congr 1; push_cast; field_simp [h3, h0]; ring
 set c : ℕ → ℤ → ℂ := yj μ T θ₂
 have h1 : ∀ y : ℝ, star (zg μ T θ₂ y) = ∑ p ∈ Ih ×ˢ It, star (c p.1 p.2) *
  star (uC ((z3 μ p.1 p.2 : ℝ) * y / (2 : ℝ) ^ μ)) := fun y => by
  rw [yO μ T hT θ₂ y, ← sum_product']; change (starRingEnd ℂ) _ = _
  rw [map_sum]; exact scg rfl fun p _ => by rw [map_mul]; rfl
 have h2 : ∀ y : ℝ, zg μ T θ₂ y = ∑ p ∈ Ih ×ˢ It, c p.1 p.2 *
  uC ((z3 μ p.1 p.2 : ℝ) * y / (2 : ℝ) ^ μ) := fun y => by
  rw [yO μ T hT θ₂ y, ← sum_product']; rfl
 have h4 : ∀ (hu hy hx hv : ℕ → ℤ → ℂ), (∑ p ∈ Ih ×ˢ It, hu p.1 p.2 * hx p.1 p.2) *
  (∑ q ∈ Ih ×ˢ It, hy q.1 q.2 * hv q.1 q.2) =
  ∑ t ∈ It ×ˢ It, ∑ h ∈ Ih ×ˢ Ih, (hu h.1 t.1 * hy h.2 t.2) * (hx h.1 t.1 * hv h.2 t.2) := by
  intro hu hy hx hv; rw [sum_product, sum_product, sum_product]
  simp_rw [sum_product, sum_mul, mul_sum]; rw [sum_comm]
  refine scg rfl fun hk _ => ?_
  conv_lhs => arg 2; ext hg; rw [sum_comm]
  rw [sum_comm]; exact scg rfl fun ho _ =>
   scg rfl fun hg _ => scg rfl fun hq _ => by ring
 have ha : zv m P a μ T θ₂ hb hf = ∑ t ∈ (It ×ˢ It) ×ˢ (It ×ˢ It), ∑ h ∈ (Ih ×ˢ Ih) ×ˢ (Ih ×ˢ Ih),
  (c h.1.1 t.1.1 * star (c h.1.2 t.1.2) * star (c h.2.1 t.2.1) * c h.2.2 t.2.2) *
   zs m P a μ hb hf h.1.1 h.1.2 h.2.1 h.2.2 t.1.1 t.1.2 t.2.1 t.2.2 := by
  have h8 : ∀ k ∈ range (2 ^ m), zg μ T θ₂ ((((P * 2 ^ m + k + hf) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a +
   ((2 * hb * (k + hf) : ℕ) : ℝ)) *
   star (zg μ T θ₂ ((((P * 2 ^ m + k + hf) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a)) *
   star (zg μ T θ₂ ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a + ((2 * hb * k : ℕ) : ℝ))) *
   zg μ T θ₂ ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ a) =
   ∑ t ∈ (It ×ˢ It) ×ˢ (It ×ˢ It), ∑ h ∈ (Ih ×ˢ Ih) ×ˢ (Ih ×ˢ Ih),
    (c h.1.1 t.1.1 * star (c h.1.2 t.1.2) * star (c h.2.1 t.2.1) * c h.2.2 t.2.2) *
     (hm h.1.1 t.1.1 k * hr h.1.2 t.1.2 k * hn h.2.1 t.2.1 k * hp h.2.2 t.2.2 k) := by
   intro k _
   rw [h2, h1, h1, h2, mul_assoc (_ * _),
    h4 c (fun h t => star (c h t)) (fun h t => hm h t k) (fun h t => hr h t k),
    h4 (fun h t => star (c h t)) c (fun h t => hn h t k) (fun h t => hp h t k)]
   simp_rw [sum_product, sum_mul, mul_sum]
   refine scg rfl fun _ _ => scg rfl fun _ _ => ?_
   conv_lhs => arg 2; ext; rw [sum_comm]
   rw [sum_comm]; refine scg rfl fun _ _ => ?_
   conv_lhs => arg 2; ext; rw [sum_comm]
   rw [sum_comm]; exact scg rfl fun _ _ => scg rfl fun _ _ => scg rfl fun _ _ =>
    scg rfl fun _ _ => scg rfl fun _ _ => by ring
  unfold zv; rw [sum_congr rfl h8, sum_comm]; simp_rw [mul_sum]
  refine scg rfl fun t _ => ?_
  rw [sum_comm]; refine scg rfl fun h _ => ?_
  rw [← h5]; simp_rw [mul_sum, mul_left_comm ((2 : ℂ) ^ m)⁻¹]
 rw [ha]; refine (nsl _ _).trans (sls fun t ht => ?_)
 rcases mpp ht with ⟨hB, hz⟩; rcases mpp hB with ⟨hJ, hG⟩; rcases mpp hz with ⟨hE, hD⟩; rw [mul_sum]
 refine (nsl _ _).trans (sls fun h hh => ?_)
 rcases mpp hh with ⟨hC, hA⟩; rcases mpp hC with ⟨hK, hF⟩
 rcases mpp hA with ⟨hI, hL⟩; have b1 := zZ μ T hT θ₂ (mrp hK) hJ
 have b2 := zZ μ T hT θ₂ (mrp hF) hG; have b3 := zZ μ T hT θ₂ (mrp hI) hE
 have b4 := zZ μ T hT θ₂ (mrp hL) hD; simp only [norm_mul, norm_star]
 have h9 : ‖c h.1.1 t.1.1‖ * ‖c h.1.2 t.1.2‖ * ‖c h.2.1 t.2.1‖ * ‖c h.2.2 t.2.2‖ ≤
  (zd t.1.1 * zd t.1.2 * zd t.2.1 * zd t.2.2) *
   (‖z9 μ θ₂ h.1.1‖ * ‖z9 μ θ₂ h.1.2‖ * ‖z9 μ θ₂ h.2.1‖ * ‖z9 μ θ₂ h.2.2‖) := by
  have p12 := mul_le_mul b1 b2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (zx _))
  have p34 := mul_le_mul b3 b4 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (zx _))
  have p1234 := mul_le_mul p12 p34 (by positivity)
   (mul_nonneg (mul_nonneg (norm_nonneg _) (zx _)) (mul_nonneg (norm_nonneg _) (zx _)))
  rw [mul_assoc (_ * _)]; exact p1234.trans_eq (by ring)
 rw [← mul_assoc]; exact mlr h9 (norm_nonneg _)
private lemma wh (m P a μ h4 h1 h2 h9 h3 h8 : ℕ) (h7 h5 h0 h6 : ℤ) :
 ‖zs m P a μ h4 h1 h2 h9 h3 h8 h7 h5 h0 h6‖ ≤ 1 := by
 unfold zs; dsimp only; rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
 exact (mll ((nsl _ _).trans ((sls fun _ _ => (z5 _).le).trans (by simp)))
  (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
private lemma zQ {μ k h : ℕ} {t : ℤ} (hh : h < 2 ^ μ)
 (ht : t ∈ fO (-(2 ^ k : ℤ)) (2 ^ k : ℤ)) :
 |z3 μ h t| ≤ (2 : ℤ) ^ (μ + k) := by
 rcases mem_Ico.mp ht with ⟨h2, h0⟩
 have h1 : (h : ℤ) < (2 : ℤ) ^ μ := by
  have : (h : ℤ) < ((2 ^ μ : ℕ) : ℤ) := Int.ofNat_lt.mpr hh; simpa using this
 have hM : (0 : ℤ) < (2 : ℤ) ^ μ := pow_pos zero_lt_two _
 rw [pow_add, abs_le]; simp only [z3]; refine ⟨?_, ?_⟩
 · have hm := iml h2 hM.le; rw [mul_neg] at hm; omega
 · have hm := iml (show t + 1 ≤ (2 : ℤ) ^ k from h0) hM.le; rw [mul_add, mul_one] at hm; omega
private lemma wI (m P a μ r hl hh : ℕ)
 {h7 h9 h8 hb : ℕ} (hg : h7 < 2 ^ μ) (hm : h9 < 2 ^ μ)
 (hp : h8 < 2 ^ μ) (hf : hb < 2 ^ μ)
 {h6 h4 ha h5 : ℤ} (hj : h6 ∈ fO (-(2 ^ (3 * r) : ℤ)) (2 ^ (3 * r) : ℤ))
 (ho : h4 ∈ fO (-(2 ^ (3 * r) : ℤ)) (2 ^ (3 * r) : ℤ))
 (hk : ha ∈ fO (-(2 ^ (3 * r) : ℤ)) (2 ^ (3 * r) : ℤ))
 (hn : h5 ∈ fO (-(2 ^ (3 * r) : ℤ)) (2 ^ (3 * r) : ℤ))
 (hA : z3 μ h7 h6 - z3 μ h9 h4 - z3 μ h8 ha + z3 μ hb h5 ≠ 0)
 (p : ℕ) (he : 1 ≤ p) (hv : μ + 3 * r + 4 ≤ a + μ)
 (hy : p ≤ a - 3 * r - 3) (hq : p ≤ m) (ht : a + μ ≤ 2 * m + 1 - p) :
 ‖zs m P a μ hl hh h7 h9 h8 hb h6 h4 ha h5‖ ≤
  4 * ((a + μ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (p / 2))⁻¹ := by
 have b1 := abs_le.mp (zQ hg hj); have b2 := abs_le.mp (zQ hm ho)
 have b3 := abs_le.mp (zQ hp hk); have b4 := abs_le.mp (zQ hf hn)
 set A : ℤ := z3 μ h7 h6 - z3 μ h9 h4 - z3 μ h8 ha + z3 μ hb h5
 have hw : |A| < (2 : ℤ) ^ (μ + 3 * r + 3) := by
  have hr : (2 : ℤ) ^ (μ + 3 * r + 3) = 8 * (2 : ℤ) ^ (μ + 3 * r) := by rw [pow_add]; ring
  have h2 : (0 : ℤ) < (2 : ℤ) ^ (μ + 3 * r) := pow_pos zero_lt_two _
  rw [hr, abs_lt]; dsimp only [A]; omega
 set z : ℂ := zs m P a μ hl hh h7 h9 h8 hb h6 h4 ha h5
 have hs : ‖z‖ ^ 2 ≤ 10 * ((a + μ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p)⁻¹ :=
  yU m (a + μ) (μ + 3 * r + 3) p hA hw
   hv (by omega) hq ht he _ _
 set B : ℝ := 4 * ((a + μ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (p / 2))⁻¹
 have h3 : 0 ≤ B := mul_nonneg (mul_nonneg zero_le_four (ncn _)) (p2i _)
 have h0 : 10 * ((a + μ + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ p)⁻¹ ≤ B ^ 2 := by
  have hx : (1 : ℝ) ≤ ((a + μ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (a + μ)
  have h1 : ((2 : ℝ) ^ p)⁻¹ ≤ (((2 : ℝ) ^ (p / 2))⁻¹) ^ 2 := by
   rw [inv_pow, ← pow_mul]; exact iva (p2p _) (p2r (by omega))
  have hu : B ^ 2 = 16 * ((a + μ + 1 : ℕ) : ℝ) ^ 2 * (((2 : ℝ) ^ (p / 2))⁻¹) ^ 2 := by
   dsimp only [B]; ring
  have hx2 := le_mul_of_one_le_left (ncn (a + μ + 1)) hx; rw [← sq] at hx2
  rw [hu]; exact mul_le_mul (by linarith) h1 (p2i p) (mul_nonneg (by norm_num) (sq_nonneg _))
 exact le_of_sq_le_sq (hs.trans h0) (by positivity)
private lemma yW (m P a μ r ho hk : ℕ) (hμ : 1 ≤ μ)
 (hJ : μ + 4 * r + 2 ≤ a) (hu : 1 ≤ hk) (hB : hk < 2 ^ r)
 {hl hs hn hw : ℕ} (hC : hl < 2 ^ μ) (hF : hs < 2 ^ μ)
 {hr hp hv ht : ℤ} (hE : hr ∈ fO (-(2 ^ (3 * r) : ℤ)) (2 ^ (3 * r) : ℤ))
 (hG : hp ∈ fO (-(2 ^ (3 * r) : ℤ)) (2 ^ (3 * r) : ℤ))
 (hQ : z3 μ hl hr - z3 μ hs hp - z3 μ hn hv + z3 μ hw ht = 0) :
 (¬ (2 : ℤ) ^ (μ - 1) ∣ (ho : ℤ) * ((hl : ℤ) - (hn : ℤ)) →
  ‖zs m P a μ ho hk hl hs hn hw hr hp hv ht‖ ≤ (2 : ℝ) ^ μ / (2 : ℝ) ^ m) ∧
 ((2 : ℤ) ^ (μ - 1) ∣ (ho : ℤ) * ((hl : ℤ) - (hn : ℤ)) →
  ∀ hm : ℕ, 1 ≤ hm → (hm : ℤ) < |z3 μ hl hr - z3 μ hs hp| →
   ‖zs m P a μ ho hk hl hs hn hw hr hp hv ht‖ ≤
    (2 : ℝ) ^ (a + μ) / (4 * (2 : ℝ) ^ m * (hm : ℝ))) := by
 set d : ℤ := z3 μ hl hr - z3 μ hs hp; set hj : ℝ := 2 * (hk : ℝ) * (d : ℝ) / (2 : ℝ) ^ (a + μ)
 set hh : ℝ := 2 * (ho : ℝ) * ((hl : ℝ) - (hn : ℝ)) / (2 : ℝ) ^ μ
 have h9 : |(d : ℝ)| ≤ 2 * (2 : ℝ) ^ (μ + 3 * r) := by
  have b1 := abs_le.mp (zQ hC hE); have b2 := abs_le.mp (zQ hF hG)
  have ha : |d| ≤ 2 * (2 : ℤ) ^ (μ + 3 * r) := by rw [abs_le]; dsimp only [d]; omega
  exact_mod_cast ha
 have ha1 : |hj| = 2 * (hk : ℝ) * |(d : ℝ)| / (2 : ℝ) ^ (a + μ) := by
  have h5 : (0 : ℝ) ≤ (hk : ℝ) := ncn hk; have h6 : (0 : ℝ) < (2 : ℝ) ^ (a + μ) := pow_pos two_pos _
  dsimp only [hj]; rw [abs_div, abs_mul, abs_mul, aop two_pos, aon h5, aop h6]
 have hβ₁_abs : |hj| ≤ ((2 : ℝ) ^ μ)⁻¹ := by
  have hI : (hk : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hB.le
  rw [ha1]
  calc
   2 * (hk : ℝ) * |(d : ℝ)| / (2 : ℝ) ^ (a + μ) ≤
    2 * (2 : ℝ) ^ r * (2 * (2 : ℝ) ^ (μ + 3 * r)) / (2 : ℝ) ^ (a + μ) := by gcongr
   _ = (2 : ℝ) ^ (μ + 4 * r + 2) / (2 : ℝ) ^ (a + μ) := by
    congr 1
    calc
      2 * (2 : ℝ) ^ r * (2 * (2 : ℝ) ^ (μ + 3 * r)) =
       (2 : ℝ) ^ r * (2 : ℝ) ^ (μ + 3 * r) * (2 : ℝ) ^ 2 := by ring
      _ = (2 : ℝ) ^ (μ + 4 * r + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
   _ ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ (a + μ) := dlr (p2r (by omega)) (p2n _)
   _ = ((2 : ℝ) ^ μ)⁻¹ := by rw [pow_add, div_mul_eq_div_div, div_self (p2p _).ne', one_div]
 have h7 : ∀ {hy : ℝ}, 0 < hy → hy ≤ z0 (hj + hh) →
  ‖zs m P a μ ho hk hl hs hn hw hr hp hv ht‖ ≤ (2 * (2 : ℝ) ^ m * hy)⁻¹ := by
  intro hy hD hz
  set hx : ℝ := ((z3 μ hl hr - z3 μ hs hp : ℤ) : ℝ) *
   ((P * 2 ^ m + hk : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (a + μ) +
   ((z3 μ hw ht - z3 μ hn hv : ℤ) : ℝ) * ((P * 2 ^ m : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (a + μ) +
   2 * (ho : ℝ) * (hk : ℝ) * (hl : ℝ) / (2 : ℝ) ^ μ
  have hN : zs m P a μ ho hk hl hs hn hw hr hp hv ht =
   uC hx * (((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), uC ((hj + hh) * (k : ℝ))) := by
   dsimp only [zs]; rw [show z3 μ hl hr - z3 μ hs hp - z3 μ hn hv + z3 μ hw ht = 0 from hQ]
   simp only [Int.cast_zero, zero_mul, zero_add, zero_div]; rw [mul_left_comm (uC hx)]
   refine congrArg (((2 : ℂ) ^ m)⁻¹ * ·) ?_
   rw [mul_sum]; refine scg rfl fun k _ => ?_
   simp only [← zc, hj, hh, d, hx]; congr 1; ring
  rw [hN, norm_mul, z5, one_mul]; have hK := (wJ (2 ^ m) Nat.one_le_two_pow (hj + hh)).2
   (lt_of_lt_of_le hD hz)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hK
  exact hK.trans (iva (by positivity) (mll hz (by positivity)))
 have hβ₂_eq : hh = (((ho : ℤ) * ((hl : ℤ) - (hn : ℤ)) : ℤ) : ℝ) / (2 : ℝ) ^ (μ - 1) := by
  have h2μ : (2 : ℝ) ^ μ = 2 * (2 : ℝ) ^ (μ - 1) := by
   conv_lhs => rw [show μ = (μ - 1) + 1 by omega, pow_succ]
   ring
  simp only [hh, h2μ]; push_cast; field_simp
 constructor
 · intro hA
   set z : ℤ := (ho : ℤ) * ((hl : ℤ) - (hn : ℤ)); set qz : ℤ := round hh
   have hR : z - qz * (2 : ℤ) ^ (μ - 1) ≠ 0 := fun h0 => hA ⟨qz, by linarith⟩
   have hdβ₂ : 2 * ((2 : ℝ) ^ μ)⁻¹ ≤ z0 hh := by
    have h1 : (1 : ℝ) ≤ |((z - qz * (2 : ℤ) ^ (μ - 1) : ℤ) : ℝ)| := by
     exact_mod_cast Int.one_le_abs hR
    have h2 : z0 hh = |((z - qz * (2 : ℤ) ^ (μ - 1) : ℤ) : ℝ)| / (2 : ℝ) ^ (μ - 1) := by
     change |hh - (qz : ℝ)| = _
     have hb : hh - (qz : ℝ) = ((z - qz * (2 : ℤ) ^ (μ - 1) : ℤ) : ℝ) / (2 : ℝ) ^ (μ - 1) := by
      rw [hβ₂_eq]; push_cast; field_simp
     have hS : (0 : ℝ) < (2 : ℝ) ^ (μ - 1) := pow_pos two_pos _; rw [hb, abs_div, aop hS]
    rw [h2]
    refine (show _ = 1 / (2 : ℝ) ^ (μ - 1) by
     conv_lhs => rw [show μ = (μ - 1) + 1 by omega, pow_succ]
     field_simp).trans_le ?_
    exact dlr h1 (by positivity)
   have hf : ((2 : ℝ) ^ μ)⁻¹ ≤ z0 (hj + hh) := by
    set w : ℤ := round (hj + hh); have h1 : z0 hh ≤ |hh - (w : ℝ)| := ze hh w
    have h2 : |hh - (w : ℝ)| ≤ |(hj + hh) - (w : ℝ)| + |hj| := by
     have he : hh - (w : ℝ) = ((hj + hh) - (w : ℝ)) + (-hj) := by ring
     rw [he]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have h3 : 1 * z0 (hj + hh) = 1 * |(hj + hh) - (w : ℝ)| := rfl; linarith
   refine (h7 (by positivity) hf).trans ?_
   have he : (2 * (2 : ℝ) ^ m * ((2 : ℝ) ^ μ)⁻¹)⁻¹ = (2 : ℝ) ^ μ / (2 * (2 : ℝ) ^ m) := by
    field_simp
   have hM : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos _
   rw [he]; exact dll (by positivity) hM (by linarith)
 · intro hH hm hT hL
   rcases hH with ⟨q, hq⟩
   have hβ₂_int : hh = (q : ℝ) := by rw [hβ₂_eq, hq]; push_cast; field_simp
   have h4 : z0 (hj + hh) = |hj| := by
    rw [hβ₂_int, zE]; refine zp hj (hβ₁_abs.trans ?_)
    have h2μ' : (2 : ℝ) ≤ (2 : ℝ) ^ μ := by
     simpa using (p2r hμ : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ μ)
    rw [one_div]; exact iva two_pos h2μ'
   have hU : 2 * ((hm : ℝ) + 1) / (2 : ℝ) ^ (a + μ) ≤ |hj| := by
    have hW : (hm : ℝ) + 1 ≤ |(d : ℝ)| := by exact_mod_cast (show (hm : ℤ) + 1 ≤ |d| by omega)
    have hV : (1 : ℝ) ≤ (hk : ℝ) := by exact_mod_cast hu
    rw [ha1]; exact dlr (by linarith [le_mul_of_one_le_left (abs_nonneg (d : ℝ)) hV]) (p2n _)
   have h8 : 0 < 2 * ((hm : ℝ) + 1) / (2 : ℝ) ^ (a + μ) := by positivity
   refine (h7 h8 (by rwa [h4])).trans ?_
   have hg : (0 : ℝ) < (hm : ℝ) := ncp (by omega)
   have hO : (2 * (2 : ℝ) ^ m * (2 * ((hm : ℝ) + 1) / (2 : ℝ) ^ (a + μ)))⁻¹ =
    (2 : ℝ) ^ (a + μ) / (4 * (2 : ℝ) ^ m * ((hm : ℝ) + 1)) := by
    field_simp; ring
   rw [hO]; have hP : (0 : ℝ) < 4 * (2 : ℝ) ^ m * (hm : ℝ) := by positivity
   exact dll (p2n _) hP (by linarith [p2p m])
private lemma wz {α β : Type*} [DecidableEq β] (s : Finset α)
 (t : α → Finset β) (f : β → ℝ) (hf : ∀ b : β, 0 ≤ f b) :
 ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert a s ha ih =>
  rw [Finset.biUnion_insert, sum_insert ha]
  have hu := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
  have hi : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sno fun b _ => hf b; linarith
private lemma v8 (μ v : ℕ) (hv : v + 1 ≤ μ) (θ₂ : ℝ)
 (hθ₂ : θ₂ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ))
 {hL : ℕ} (hS : 1 ≤ hL) (hY : zP hL = v)
 (hI hH hR hQ : ℤ) (hF w : ℕ) (hwμ : w ≤ μ) (ep : 2 * hF + 1 ≤ 2 ^ w) :
 (∑ h ∈ ((range (2 ^ μ) ×ˢ range (2 ^ μ)) ×ˢ (range (2 ^ μ) ×ˢ range (2 ^ μ))).filter (fun h =>
  z3 μ h.1.1 hI - z3 μ h.1.2 hH - z3 μ h.2.1 hR + z3 μ h.2.2 hQ = 0 ∧
  (2 : ℤ) ^ (μ - 1) ∣ (hL : ℤ) * ((h.1.1 : ℤ) - (h.2.1 : ℤ)) ∧
  (hF : ℤ) < |z3 μ h.1.1 hI - z3 μ h.1.2 hH|),
  ‖z9 μ θ₂ h.1.1‖ * ‖z9 μ θ₂ h.1.2‖ * ‖z9 μ θ₂ h.2.1‖ * ‖z9 μ θ₂ h.2.2‖ ≤ (2 : ℝ) ^ (v + 1)) ∧
 (∑ h ∈ ((range (2 ^ μ) ×ˢ range (2 ^ μ)) ×ˢ (range (2 ^ μ) ×ˢ range (2 ^ μ))).filter (fun h =>
  z3 μ h.1.1 hI - z3 μ h.1.2 hH - z3 μ h.2.1 hR + z3 μ h.2.2 hQ = 0 ∧
  (2 : ℤ) ^ (μ - 1) ∣ (hL : ℤ) * ((h.1.1 : ℤ) - (h.2.1 : ℤ)) ∧
  |z3 μ h.1.1 hI - z3 μ h.1.2 hH| ≤ (hF : ℤ)),
  ‖z9 μ θ₂ h.1.1‖ * ‖z9 μ θ₂ h.1.2‖ * ‖z9 μ θ₂ h.2.1‖ * ‖z9 μ θ₂ h.2.2‖ ≤
  2 * (2 : ℝ) ^ (v + 1) * rexp (-(4 / 9 : ℝ) * (((μ - w) / 2 : ℕ) : ℝ) * θ₂ ^ 2)) := by
 set hr : ℕ := 2 ^ (μ - 1 - v)
 have hT : ∀ hE hG : ℕ, hE < 2 ^ μ → hG < 2 ^ μ →
  (2 : ℤ) ^ (μ - 1) ∣ (hL : ℤ) * ((hE : ℤ) - (hG : ℤ)) →
  ∃ s ∈ range (2 ^ (v + 1)), hG = (hE + s * hr) % 2 ^ μ := by
  intro hE hG _ e8 hU; rcases yw hL hS with ⟨u, hu, ek⟩; rw [hY] at ek
  have h2 : (2 : ℤ) ^ (μ - 1) = (2 : ℤ) ^ v * (hr : ℤ) := by
   simp only [hr, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega
  have h4 : (hL : ℤ) * ((hE : ℤ) - (hG : ℤ)) = (2 : ℤ) ^ v * ((u : ℤ) * ((hE : ℤ) - (hG : ℤ))) := by
   rw [ek]; push_cast; ring
  rw [h2, h4] at hU
  have e6 : (hr : ℤ) ∣ (u : ℤ) * ((hE : ℤ) - (hG : ℤ)) :=
   (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ v ≠ 0)).mp hU
  have ef : IsCoprime (hr : ℤ) (u : ℤ) := by
   simp only [hr, Nat.cast_pow, Nat.cast_ofNat]; refine IsCoprime.pow_left ?_
   rcases hu with ⟨k, rfl⟩; exact ⟨-(k : ℤ), 1, by push_cast; ring⟩
  rcases ef.dvd_of_dvd_mul_left e6 with ⟨q, hq⟩
  have h5 : (hG : ℤ) - (hE : ℤ) = (hr : ℤ) * (-q) := by linarith
  set s : ℕ := ((-q) % (2 : ℤ) ^ (v + 1)).toNat
  have h0 : (0 : ℤ) < (2 : ℤ) ^ (v + 1) := pow_pos zero_lt_two _
  have el : (s : ℤ) = (-q) % (2 : ℤ) ^ (v + 1) := Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
  have hj : s < 2 ^ (v + 1) := by
   have : (s : ℤ) < ((2 ^ (v + 1) : ℕ) : ℤ) := by rw [el]; simpa using Int.emod_lt_of_pos (-q) h0
   exact Int.ofNat_lt.mp this
  refine ⟨s, mrm hj, ?_⟩
  have hM : (2 : ℤ) ^ (v + 1) * (hr : ℤ) = (2 : ℤ) ^ μ := by
   simp only [hr, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega
  have h6 : ((hE + s * hr : ℕ) : ℤ) % (2 : ℤ) ^ μ = (hG : ℤ) % (2 : ℤ) ^ μ := by
   have hl := Int.mul_ediv_add_emod (-q) ((2 : ℤ) ^ (v + 1))
   have hZ : ((hE + s * hr : ℕ) : ℤ) = (hG : ℤ) + (-((-q) / (2 : ℤ) ^ (v + 1))) * (2 : ℤ) ^ μ := by
    push_cast; rw [el, ← hM]; linear_combination (hr : ℤ) * hl - h5
   rw [hZ, Int.add_mul_emod_self_right]
  have eo : (hG : ℤ) % (2 : ℤ) ^ μ = (hG : ℤ) := Int.emod_eq_of_lt (Int.natCast_nonneg hG)
   (by have : (hG : ℤ) < ((2 ^ μ : ℕ) : ℤ) := Int.ofNat_lt.mpr e8; simpa using this)
  rw [eo] at h6; exact_mod_cast h6.symm
 have h7 : ∀ (P_d : ℤ → Prop) [DecidablePred P_d] (B_d : ℝ), 0 ≤ B_d → (∀ (hO hP : ℤ),
  ∑ p ∈ (range (2 ^ μ) ×ˢ range (2 ^ μ)).filter
   (fun p => P_d (z3 μ p.1 hO - z3 μ p.2 hP)),
   ‖z9 μ θ₂ p.1‖ ^ 2 * ‖z9 μ θ₂ p.2‖ ^ 2 ≤ B_d) →
  ∑ h ∈ ((range (2 ^ μ) ×ˢ range (2 ^ μ)) ×ˢ (range (2 ^ μ) ×ˢ range (2 ^ μ))).filter
   (fun h => z3 μ h.1.1 hI - z3 μ h.1.2 hH - z3 μ h.2.1 hR + z3 μ h.2.2 hQ = 0 ∧
    (2 : ℤ) ^ (μ - 1) ∣ (hL : ℤ) * ((h.1.1 : ℤ) - (h.2.1 : ℤ)) ∧
    P_d (z3 μ h.1.1 hI - z3 μ h.1.2 hH)),
   ‖z9 μ θ₂ h.1.1‖ * ‖z9 μ θ₂ h.1.2‖ *
    ‖z9 μ θ₂ h.2.1‖ * ‖z9 μ θ₂ h.2.2‖ ≤ (2 : ℝ) ^ (v + 1) * B_d := by
  intro P_d _ B_d _ hN
  have h8 : ∀ h : (ℕ × ℕ) × (ℕ × ℕ), ‖z9 μ θ₂ h.1.1‖ * ‖z9 μ θ₂ h.1.2‖ *
   ‖z9 μ θ₂ h.2.1‖ * ‖z9 μ θ₂ h.2.2‖ ≤ (1 / 2 : ℝ) * (‖z9 μ θ₂ h.1.1‖ ^ 2 * ‖z9 μ θ₂ h.1.2‖ ^ 2 +
    ‖z9 μ θ₂ h.2.1‖ ^ 2 * ‖z9 μ θ₂ h.2.2‖ ^ 2) := fun h => by
   linarith [sq_nonneg (‖z9 μ θ₂ h.1.1‖ * ‖z9 μ θ₂ h.1.2‖ - ‖z9 μ θ₂ h.2.1‖ * ‖z9 μ θ₂ h.2.2‖)]
  set S := ((range (2 ^ μ) ×ˢ range (2 ^ μ)) ×ˢ (range (2 ^ μ) ×ˢ range (2 ^ μ))).filter
   (fun h => z3 μ h.1.1 hI - z3 μ h.1.2 hH - z3 μ h.2.1 hR + z3 μ h.2.2 hQ = 0 ∧
    (2 : ℤ) ^ (μ - 1) ∣ (hL : ℤ) * ((h.1.1 : ℤ) - (h.2.1 : ℤ)) ∧
    P_d (z3 μ h.1.1 hI - z3 μ h.1.2 hH))
  set hJ : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun s =>
   S.filter (fun h => h.2.1 = (h.1.1 + s * hr) % 2 ^ μ)
  have ho : S ⊆ (range (2 ^ (v + 1))).biUnion hJ := by
   intro h hh; rcases mfp hh with ⟨hX, _, hU, _⟩; have ex := mrp (mpp (mpp hX).1).1
   have et := mrp (mpp (mpp hX).2).1; rcases hT h.1.1 h.2.1 ex et hU with ⟨s, hs, hZ⟩
   exact Finset.mem_biUnion.mpr ⟨s, hs, mfm ⟨hh, hZ⟩⟩
  have h9 : ∀ s ∈ range (2 ^ (v + 1)),
   ∑ h ∈ hJ s, (1 / 2 : ℝ) * (‖z9 μ θ₂ h.1.1‖ ^ 2 * ‖z9 μ θ₂ h.1.2‖ ^ 2 +
    ‖z9 μ θ₂ h.2.1‖ ^ 2 * ‖z9 μ θ₂ h.2.2‖ ^ 2) ≤ B_d := by
   intro s _; set hW := Finset.image (fun h : (ℕ × ℕ) × (ℕ × ℕ) => h.1) (hJ s)
   set hV := Finset.image (fun h : (ℕ × ℕ) × (ℕ × ℕ) => h.2) (hJ s)
   have ht : ∑ h ∈ hJ s, ‖z9 μ θ₂ h.1.1‖ ^ 2 * ‖z9 μ θ₂ h.1.2‖ ^ 2 ≤ B_d := by
    have h1 : ∑ h ∈ hJ s, ‖z9 μ θ₂ h.1.1‖ ^ 2 * ‖z9 μ θ₂ h.1.2‖ ^ 2 =
     ∑ p ∈ hW, ‖z9 μ θ₂ p.1‖ ^ 2 * ‖z9 μ θ₂ p.2‖ ^ 2 := by
     refine (sum_image (f := fun p : ℕ × ℕ =>
      ‖z9 μ θ₂ p.1‖ ^ 2 * ‖z9 μ θ₂ p.2‖ ^ 2) fun a ha b hb e => ?_).symm
     rcases mfp ha with ⟨ea, ed⟩; rcases mfp hb with ⟨eb, ei⟩
     have e3 : a.2.1 = b.2.1 := by rw [ed, ei, e]
     have e7 := (mfp ea).2.1; have e9 := (mfp eb).2.1
     have e4 : a.2.2 = b.2.2 := by
      simp only [z3] at e7 e9; have h1 : (a.2.2 : ℤ) = (b.2.2 : ℤ) := by rw [e, e3] at e7; omega
      exact Int.ofNat.inj h1
     exact Prod.ext e (Prod.ext e3 e4)
    have hd : hW ⊆ (range (2 ^ μ) ×ˢ range (2 ^ μ)).filter
     (fun p => P_d (z3 μ p.1 hI - z3 μ p.2 hH)) := by
     intro p hp; rcases mem_image.mp hp with ⟨h, hh, rfl⟩
     rcases mfp (mfp hh).1 with ⟨hX, _, _, em⟩; exact mfm ⟨(mpp hX).1, em⟩
    rw [h1]; exact (ssn hd fun _ _ _ => by positivity).trans
     (hN hI hH)
   have hx : ∑ h ∈ hJ s, ‖z9 μ θ₂ h.2.1‖ ^ 2 * ‖z9 μ θ₂ h.2.2‖ ^ 2 ≤ B_d := by
    have h1 : ∑ h ∈ hJ s, ‖z9 μ θ₂ h.2.1‖ ^ 2 * ‖z9 μ θ₂ h.2.2‖ ^ 2 =
     ∑ p ∈ hV, ‖z9 μ θ₂ p.1‖ ^ 2 * ‖z9 μ θ₂ p.2‖ ^ 2 := by
     refine (sum_image (f := fun p : ℕ × ℕ =>
      ‖z9 μ θ₂ p.1‖ ^ 2 * ‖z9 μ θ₂ p.2‖ ^ 2) fun a ha b hb e => ?_).symm
     rcases mfp ha with ⟨ea, ed⟩; rcases mfp hb with ⟨eb, ei⟩
     rcases mfp ea with ⟨ec, e7, _⟩; rcases mfp eb with ⟨eh, e9, _⟩
     have ev : a.1.1 < 2 ^ μ := mrp (mpp (mpp ec).1).1
     have eu : b.1.1 < 2 ^ μ := mrp (mpp (mpp eh).1).1
     have e1 : a.1.1 = b.1.1 := by
      have hm : (a.1.1 + s * hr) % 2 ^ μ = (b.1.1 + s * hr) % 2 ^ μ := by rw [← ed, ← ei, e]
      have ej := (Nat.div_add_mod (a.1.1 + s * hr) (2 ^ μ)).symm
      have ew := (Nat.div_add_mod (b.1.1 + s * hr) (2 ^ μ)).symm; rw [hm] at ej
      set k : ℤ := (((a.1.1 + s * hr) / 2 ^ μ : ℕ) : ℤ) - (((b.1.1 + s * hr) / 2 ^ μ : ℕ) : ℤ)
      have hk : (a.1.1 : ℤ) - (b.1.1 : ℤ) = (2 : ℤ) ^ μ * k := by
       have za : ((a.1.1 + s * hr : ℕ) : ℤ) = (2 : ℤ) ^ μ * (((a.1.1 + s * hr) / 2 ^ μ : ℕ) : ℤ) +
        (((b.1.1 + s * hr) % 2 ^ μ : ℕ) : ℤ) := by exact_mod_cast ej
       have zb : ((b.1.1 + s * hr : ℕ) : ℤ) = (2 : ℤ) ^ μ * (((b.1.1 + s * hr) / 2 ^ μ : ℕ) : ℤ) +
        (((b.1.1 + s * hr) % 2 ^ μ : ℕ) : ℤ) := by exact_mod_cast ew
       dsimp only [k]; rw [Nat.cast_add, Nat.cast_mul] at za zb; linarith
      have en : k = 0 := by
       by_contra hne
       have he : (0 : ℤ) < (2 : ℤ) ^ μ := pow_pos zero_lt_two _
       have eg : (2 : ℤ) ^ μ ≤ |(2 : ℤ) ^ μ * k| := by
        rw [abs_mul, abs_of_pos he]; exact le_mul_of_one_le_right he.le (Int.one_le_abs hne)
       have hC : (a.1.1 : ℤ) < (2 : ℤ) ^ μ := by
        have : (a.1.1 : ℤ) < ((2 ^ μ : ℕ) : ℤ) := Int.ofNat_lt.mpr ev; simpa using this
       have hD : (b.1.1 : ℤ) < (2 : ℤ) ^ μ := by
        have : (b.1.1 : ℤ) < ((2 ^ μ : ℕ) : ℤ) := Int.ofNat_lt.mpr eu; simpa using this
       rw [← hk] at eg; rcases le_total ((a.1.1 : ℤ) - (b.1.1 : ℤ)) 0 with hn | hp
       · rw [abs_of_nonpos hn] at eg; omega
       · rw [abs_of_nonneg hp] at eg; omega
      rw [en, mul_zero] at hk; omega
     have e2 : a.1.2 = b.1.2 := by
      simp only [z3] at e7 e9; have e21 : a.2.1 = b.2.1 := congr_arg Prod.fst e
      have e22 : a.2.2 = b.2.2 := congr_arg Prod.snd e
      have h1 : (a.1.2 : ℤ) = (b.1.2 : ℤ) := by rw [e1, e21, e22] at e7; omega
      exact Int.ofNat.inj h1
     exact Prod.ext (Prod.ext e1 e2) e
    have hf : hV ⊆ (range (2 ^ μ) ×ˢ range (2 ^ μ)).filter
     (fun p => P_d (z3 μ p.1 hR - z3 μ p.2 hQ)) := by
     intro p hp; rcases mem_image.mp hp with ⟨h, hh, rfl⟩
     rcases mfp (mfp hh).1 with ⟨hX, ey, _, em⟩
     have hy : z3 μ h.2.1 hR - z3 μ h.2.2 hQ = z3 μ h.1.1 hI - z3 μ h.1.2 hH := by linarith
     exact mfm ⟨(mpp hX).2, by rwa [hy]⟩
    rw [h1]; exact (ssn hf fun _ _ _ => by positivity).trans
     (hN hR hQ)
   rw [← mul_sum, sum_add_distrib]; linarith
  calc
   ∑ h ∈ S, _ ≤ ∑ h ∈ S, (1 / 2 : ℝ) * (‖z9 μ θ₂ h.1.1‖ ^ 2 * ‖z9 μ θ₂ h.1.2‖ ^ 2 +
    ‖z9 μ θ₂ h.2.1‖ ^ 2 * ‖z9 μ θ₂ h.2.2‖ ^ 2) := sls fun h _ => h8 h
   _ ≤ ∑ h ∈ (range (2 ^ (v + 1))).biUnion hJ, _ := ssn ho fun _ _ _ => by positivity
   _ ≤ ∑ s ∈ range (2 ^ (v + 1)), ∑ h ∈ hJ s, _ := wz _ _ _ fun _ => by positivity
   _ ≤ ∑ _s ∈ range (2 ^ (v + 1)), B_d := sls h9
   _ = (2 : ℝ) ^ (v + 1) * B_d := by simp
 constructor
 · simpa using h7 (fun d => (hF : ℤ) < |d|) 1 zero_le_one fun hO hP => by
    refine (show _ ≤ ∑ p ∈ range (2 ^ μ) ×ˢ range (2 ^ μ), ‖z9 μ θ₂ p.1‖ ^ 2 * ‖z9 μ θ₂ p.2‖ ^ 2
     from ssn (filter_subset _ _)
      fun _ _ _ => by positivity).trans_eq ?_
    refine (show _ = (∑ hE ∈ range (2 ^ μ), ‖z9 μ θ₂ hE‖ ^ 2) * (∑ hw ∈ range (2 ^ μ), ‖z9 μ θ₂ hw‖
     ^ 2) by
     rw [sum_product, sum_mul]; simp_rw [mul_sum]).trans ?_
    rw [ys, mul_one]
 · refine (h7 (fun d => |d| ≤ (hF : ℤ))
    (2 * rexp (-(4 / 9 : ℝ) * (((μ - w) / 2 : ℕ) : ℝ) * θ₂ ^ 2)) (by positivity)
    fun hO hP => ?_).trans_eq (by ring)
   have h3 : ∀ hE ∈ range (2 ^ μ), ∑ hw ∈ (range (2 ^ μ)).filter
    (fun hw => |z3 μ hE hO - z3 μ hw hP| ≤ (hF : ℤ)),
    ‖z9 μ θ₂ hw‖ ^ 2 ≤ 2 * rexp (-(4 / 9 : ℝ) * (((μ - w) / 2 : ℕ) : ℝ) * θ₂ ^ 2) := by
    intro hE _; set hK : ℤ := z3 μ hE hO - (2 : ℤ) ^ μ * hP - (hF : ℤ)
    set Im : Finset ℕ := Finset.image (fun u : ℕ => zf μ (hK + (u : ℤ)))
     (range (2 * hF + 1))
    have hz : (range (2 ^ μ)).filter
     (fun hw => |z3 μ hE hO - z3 μ hw hP| ≤ (hF : ℤ)) ⊆ Im := by
     intro hw e5; rcases mfp e5 with ⟨ee, e0⟩; have hg : hw < 2 ^ μ := mrp ee; rw [abs_le] at e0
     have hi : 0 ≤ (hw : ℤ) - hK ∧ (hw : ℤ) - hK < ((2 * hF + 1 : ℕ) : ℤ) := by
      simp only [hK, z3] at e0 ⊢; push_cast; omega
     set u : ℕ := ((hw : ℤ) - hK).toNat
     have es : (u : ℤ) = (hw : ℤ) - hK := Int.toNat_of_nonneg hi.1
     have hA : u < 2 * hF + 1 := Int.ofNat_lt.mp (by rw [es]; exact hi.2)
     refine mem_image.mpr ⟨u, mrm hA, ?_⟩
     have hZ : hK + (u : ℤ) = (hw : ℤ) := by linarith
     rw [hZ]; unfold zf
     have er : (hw : ℤ) < (2 : ℤ) ^ μ := by
      have : (hw : ℤ) < ((2 ^ μ : ℕ) : ℤ) := Int.ofNat_lt.mpr hg; simpa using this
     change ((hw : ℤ) % (2 : ℤ) ^ μ).toNat = hw
     rw [Int.emod_eq_of_lt (Int.natCast_nonneg hw) er, Int.toNat_natCast]
    refine (show _ ≤ ∑ hw ∈ Im, ‖z9 μ θ₂ hw‖ ^ 2 from ssn hz fun _ _ _ => sq_nonneg _).trans ?_
    refine (show _ ≤ ∑ u ∈ range (2 * hF + 1), ‖z9 μ θ₂ (zf μ (hK + (u : ℤ)))‖ ^ 2 by
     dsimp only [Im]; exact sum_image_le_of_nonneg fun _ _ => sq_nonneg _).trans ?_
    exact wd μ w hwμ θ₂ hθ₂ hK (2 * hF + 1) ep
   have hB : ∑ p ∈ (range (2 ^ μ) ×ˢ range (2 ^ μ)).filter
    (fun p => |z3 μ p.1 hO - z3 μ p.2 hP| ≤ (hF : ℤ)),
    ‖z9 μ θ₂ p.1‖ ^ 2 * ‖z9 μ θ₂ p.2‖ ^ 2 =
    ∑ hE ∈ range (2 ^ μ), ‖z9 μ θ₂ hE‖ ^ 2 * ∑ hw ∈ (range (2 ^ μ)).filter
     (fun hw => |z3 μ hE hO - z3 μ hw hP| ≤ (hF : ℤ)),
     ‖z9 μ θ₂ hw‖ ^ 2 := by
    rw [sum_filter, sum_product]; simp_rw [mul_sum, sum_filter]
   rw [hB]; exact (sls fun hE hh₁ => mll (h3 hE hh₁) (sq_nonneg _)).trans_eq
    (by rw [← sum_mul, ys, one_mul])
private lemma w9 (m P r : ℕ) (hm : 16384 ≤ m) (hZ : 18 ≤ r)
 (hX : r ≤ m / 100) (_ : P < 2 ^ (m / 100)) (θ₂ : ℝ)
 (hθ₂ : θ₂ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ))
 {hf hj : ℕ} (hg : 1 ≤ hf) (hr : hf < 2 ^ r)
 (hl : 1 ≤ hj) (hq : hj < 2 ^ r) :
 ‖zv m P (m - m / 8) ((m + m / 100 + 3 * r) - (m - m / 8))
  (2 ^ (3 * r)) θ₂ hf hj‖ ≤ (4 + 6 * (r : ℝ)) ^ 4 * (4 * ((m + m / 100 + 3 * r + 1 : ℕ) : ℝ) *
   (2 : ℝ) ^ (2 * ((m + m / 100 + 3 * r) - (m - m / 8))) * ((2 : ℝ) ^ ((m - m / 6) / 2))⁻¹ +
   (2 : ℝ) ^ (3 * ((m + m / 100 + 3 * r) - (m - m / 8))) / (2 : ℝ) ^ m + ((2 : ℝ) ^ (2 * r))⁻¹ +
   2 * (2 : ℝ) ^ (zP hf + 1) * rexp (-(4 / 225 : ℝ) * ((m : ℝ) * θ₂ ^ 2))) := by
 set L : ℕ := m / 100; set a : ℕ := m - m / 8; set b : ℕ := m + L + 3 * r; set μ : ℕ := b - a
 set p : ℕ := m - m / 6; set T : ℕ := 2 ^ (3 * r); set hb : ℕ := 2 ^ (L + 6 * r)
 set w : ℕ := L + 6 * r + 2; set v : ℕ := zP hf; have h8 : v < r := wu hg hr; have hU : 1 ≤ T := n1p
 have hF : a + μ = b := by omega
 have hwμ : w ≤ μ := by omega
 have hQ : 2 * hb + 1 ≤ 2 ^ w := by
  have h4 : 2 ^ w = 4 * hb := by simp only [w, hb, pow_add]; ring
  have h1 : 1 ≤ hb := n1p; omega
 set hk := (range (2 ^ μ) ×ˢ range (2 ^ μ)) ×ˢ (range (2 ^ μ) ×ˢ range (2 ^ μ))
 set It := fO (-(T : ℤ)) (T : ℤ)
 have h5 : ∀ t ∈ (It ×ˢ It) ×ˢ (It ×ˢ It), ∑ h ∈ hk, (‖z9 μ θ₂ h.1.1‖ * ‖z9 μ θ₂ h.1.2‖ *
  ‖z9 μ θ₂ h.2.1‖ * ‖z9 μ θ₂ h.2.2‖) *
  ‖zs m P a μ hf hj h.1.1 h.1.2 h.2.1 h.2.2 t.1.1 t.1.2 t.2.1 t.2.2‖ ≤
  4 * ((b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * μ) * ((2 : ℝ) ^ (p / 2))⁻¹ +
   (2 : ℝ) ^ (3 * μ) / (2 : ℝ) ^ m + ((2 : ℝ) ^ (2 * r))⁻¹ +
   2 * (2 : ℝ) ^ (v + 1) * rexp (-(4 / 225 : ℝ) * ((m : ℝ) * θ₂ ^ 2)) := by
  intro t ht; rcases mpp ht with ⟨hD, hw⟩; rcases mpp hD with ⟨hL, hJ⟩; rcases mpp hw with ⟨hR, hO⟩
  set wt : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun h =>
   ‖z9 μ θ₂ h.1.1‖ * ‖z9 μ θ₂ h.1.2‖ * ‖z9 μ θ₂ h.2.1‖ * ‖z9 μ θ₂ h.2.2‖
  set hB : (ℕ × ℕ) × (ℕ × ℕ) → ℤ := fun h =>
   z3 μ h.1.1 t.1.1 - z3 μ h.1.2 t.1.2 - z3 μ h.2.1 t.2.1 + z3 μ h.2.2 t.2.2
  set hC : (ℕ × ℕ) × (ℕ × ℕ) → Prop := fun h =>
   (2 : ℤ) ^ (μ - 1) ∣ (hf : ℤ) * ((h.1.1 : ℤ) - (h.2.1 : ℤ))
  set hy : (ℕ × ℕ) × (ℕ × ℕ) → ℤ := fun h =>
   z3 μ h.1.1 t.1.1 - z3 μ h.1.2 t.1.2
  have h3 : ∑ h ∈ hk, wt h ≤ (2 : ℝ) ^ (2 * μ) := by
   have hz : ∑ q ∈ range (2 ^ μ) ×ˢ range (2 ^ μ), ‖z9 μ θ₂ q.1‖ * ‖z9 μ θ₂ q.2‖ =
    (∑ j ∈ range (2 ^ μ), ‖z9 μ θ₂ j‖) ^ 2 := by
    rw [sq, sum_mul, sum_product]; simp_rw [mul_sum]
   have hA : ∑ h ∈ hk, wt h = (∑ j ∈ range (2 ^ μ), ‖z9 μ θ₂ j‖) ^ 4 := by
    refine (show _ = (∑ q ∈ range (2 ^ μ) ×ˢ range (2 ^ μ), ‖z9 μ θ₂ q.1‖ * ‖z9 μ θ₂ q.2‖) * (∑ q ∈
     range (2 ^ μ) ×ˢ range (2 ^ μ), ‖z9 μ θ₂ q.1‖ * ‖z9 μ θ₂ q.2‖) by
     rw [sum_product, sum_mul]; simp_rw [mul_sum, wt, mul_assoc]).trans ?_
    rw [hz]; ring
   rw [hA]; exact wX μ θ₂
  set h9 := hk.filter (fun h => hB h = 0 ∧ hC h ∧ (hb : ℤ) < |hy h|)
  set ha := hk.filter (fun h => hB h = 0 ∧ hC h ∧ |hy h| ≤ (hb : ℤ))
  have hG := v8 μ v (by omega) θ₂ hθ₂ hg rfl
   t.1.1 t.1.2 t.2.1 t.2.2 hb w hwμ hQ
  have hS : ∀ h ∈ hk, wt h * ‖zs m P a μ hf hj h.1.1 h.1.2 h.2.1 h.2.2 t.1.1 t.1.2 t.2.1 t.2.2‖ ≤
   wt h * (4 * ((b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (p / 2))⁻¹) + wt h * ((2 : ℝ) ^ μ / (2 : ℝ) ^ m) +
   (if h ∈ h9 then wt h * ((2 : ℝ) ^ (3 * r))⁻¹ else 0) + (if h ∈ ha then wt h else 0) := by
   intro h hh; rcases mpp hh with ⟨hE, hx⟩; rcases mpp hE with ⟨hM, hI⟩; rcases mpp hx with ⟨hT, hV⟩
   have hs : 0 ≤ wt h := by dsimp only [wt]; positivity
   have hY : 0 ≤ wt h * (4 * ((b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (p / 2))⁻¹) :=
    mul_nonneg hs (mul_nonneg (mul_nonneg zero_le_four (ncn _)) (p2i _))
   have e3 : 0 ≤ wt h * ((2 : ℝ) ^ μ / (2 : ℝ) ^ m) := mul_nonneg hs (dvn (p2n _) (p2n _))
   have e4 : 0 ≤ (if h ∈ h9 then wt h * ((2 : ℝ) ^ (3 * r))⁻¹ else 0) := by
    by_cases h_ : h ∈ h9
    · rw [if_pos h_]; exact mul_nonneg hs (p2i _)
    · rw [if_neg h_]
   have e2 : 0 ≤ (if h ∈ ha then wt h else 0) := by
    by_cases h_ : h ∈ ha
    · rw [if_pos h_]; exact hs
    · rw [if_neg h_]
   by_cases hu : hB h = 0
   · have hK := yW m P a μ r hf hj (by omega) (by omega)
      hl hq (mrp hM) (mrp hI) hL hJ hu
     by_cases hn : hC h
     · rcases lt_or_ge (hb : ℤ) |hy h| with hfar | hnear
       · have ho : h ∈ h9 := mfm ⟨hh, hu, hn, hfar⟩
         have h0 : (2 : ℝ) ^ (a + μ) / (4 * (2 : ℝ) ^ m * (hb : ℝ)) ≤ ((2 : ℝ) ^ (3 * r))⁻¹ := by
          rw [hF]
          have e5 : (2 : ℝ) ^ m * (hb : ℝ) = (2 : ℝ) ^ b * (2 : ℝ) ^ (3 * r) := by
           simp only [hb, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega
          have h4 : 4 * (2 : ℝ) ^ m * (hb : ℝ) =
           4 * ((2 : ℝ) ^ b * (2 : ℝ) ^ (3 * r)) := by linarith
          have hP : (2 : ℝ) ^ b / (4 * ((2 : ℝ) ^ b * (2 : ℝ) ^ (3 * r))) =
           (4 * (2 : ℝ) ^ (3 * r))⁻¹ := by field_simp
          rw [h4, hP]; have h6 : (0 : ℝ) < (2 : ℝ) ^ (3 * r) := pow_pos two_pos _
          exact iva h6 (by linarith)
         have hv := mll
          ((hK.2 hn hb n1p hfar).trans h0) hs
         rw [if_pos ho]; linarith
       · have ho : h ∈ ha := mfm ⟨hh, hu, hn, hnear⟩
         have hv := mll
          (wh m P a μ hf hj h.1.1 h.1.2 h.2.1 h.2.2 t.1.1 t.1.2 t.2.1 t.2.2) hs
         rw [mul_one] at hv; rw [if_pos ho]; linarith
     · have hv := mll (hK.1 hn) hs
       linarith
   · have hH := wI m P a μ r hf hj
      (mrp hM) (mrp hI)
      (mrp hT) (mrp hV)
      hL hJ hR hO hu p (by omega) (by omega) (by omega) (by omega) (by omega)
     rw [hF] at hH; have hv := mll hH hs; linarith
  refine (sls hS).trans ?_
  simp only [sum_add_distrib, ← sum_mul]
  have hN : (∑ h ∈ hk, wt h) * (4 * ((b + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (p / 2))⁻¹) ≤
   4 * ((b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * μ) * ((2 : ℝ) ^ (p / 2))⁻¹ :=
   (mlr h3 (mul_nonneg (mul_nonneg zero_le_four (ncn _)) (p2i _))).trans_eq (by ring)
  have e0 : (∑ h ∈ hk, wt h) * ((2 : ℝ) ^ μ / (2 : ℝ) ^ m) ≤ (2 : ℝ) ^ (3 * μ) / (2 : ℝ) ^ m := by
   refine (mlr h3 (dvn (p2n _) (p2n _))).trans_eq ?_
   rw [← mul_div_assoc, ← pow_add]; congr 2; omega
  have e1 : (∑ h ∈ hk, if h ∈ h9 then wt h * ((2 : ℝ) ^ (3 * r))⁻¹ else 0) ≤
   ((2 : ℝ) ^ (2 * r))⁻¹ := by
   have hp : hk.filter (fun h => h ∈ h9) = h9 := by
     ext h; simp only [mem_filter]; exact ⟨fun x => x.2, fun x => ⟨(mfp x).1, x⟩⟩
   rw [← sum_filter, hp, ← sum_mul]
   refine (show _ ≤ (2 : ℝ) ^ (v + 1) * ((2 : ℝ) ^ (3 * r))⁻¹ from mlr hG.1 (p2i _)).trans ?_
   refine (show _ ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ (3 * r))⁻¹ from
    mlr (p2r (by omega)) (p2i _)).trans_eq ?_
   rw [show 3 * r = r + 2 * r by ring, pow_add]; field_simp
  have hW : (∑ h ∈ hk, if h ∈ ha then wt h else 0) ≤
   2 * (2 : ℝ) ^ (v + 1) * rexp (-(4 / 225 : ℝ) * ((m : ℝ) * θ₂ ^ 2)) := by
   have hp : hk.filter (fun h => h ∈ ha) = ha := by
    ext h; simp only [mem_filter]; exact ⟨fun x => x.2, fun x => ⟨(mfp x).1, x⟩⟩
   rw [← sum_filter, hp]; refine hG.2.trans (mll (exp_le_exp.mpr ?_) (by positivity))
   have hc : (m : ℝ) ≤ 25 * (((μ - w) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 25 * ((μ - w) / 2) by omega)
   have h1 : (4 / 225 : ℝ) * (m : ℝ) ≤ (4 / 9 : ℝ) * (((μ - w) / 2 : ℕ) : ℝ) := by linarith
   have h2 := mlr h1 (sq_nonneg θ₂); linarith
  linarith
 have h7 : ∑ t ∈ (It ×ˢ It) ×ˢ (It ×ˢ It), (zd t.1.1 * zd t.1.2 * zd t.2.1 * zd t.2.2) ≤
  (4 + 6 * (r : ℝ)) ^ 4 := by
  have hz : ∑ q ∈ It ×ˢ It, zd q.1 * zd q.2 = (∑ u ∈ It, zd u) ^ 2 := by
   rw [sq, sum_mul, sum_product]; simp_rw [mul_sum]
  have hA : ∑ t ∈ (It ×ˢ It) ×ˢ (It ×ˢ It), (zd t.1.1 * zd t.1.2 * zd t.2.1 * zd t.2.2) =
   (∑ u ∈ It, zd u) ^ 4 := by
   refine (show _ = (∑ q ∈ It ×ˢ It, zd q.1 * zd q.2) * (∑ q ∈ It ×ˢ It, zd q.1 * zd q.2) by
    rw [sum_product, sum_mul]; simp_rw [mul_sum, mul_assoc]).trans ?_
   rw [hz]; ring
  rw [hA]
  have hN : ∑ u ∈ It, zd u ≤ 4 + 6 * (r : ℝ) := by
   have h := v9 (3 * r) (by omega)
   have he : 4 + 2 * ((3 * r : ℕ) : ℝ) = 4 + 6 * (r : ℝ) := by push_cast; ring
   rw [he] at h; simpa only [It, T, Nat.cast_pow, Nat.cast_ofNat] using h
  exact ppl (sno fun _ _ => zx _) hN 4
 refine (yV m P a μ T hf hj hU θ₂).trans ?_
 exact (sls fun t ht => mll (h5 t ht) (mul_nonneg (mul_nonneg (mul_nonneg (zx _) (zx _))
  (zx _)) (zx _))).trans
  (by rw [← sum_mul]; exact mlr h7 (by positivity))
private lemma wp (q : ℕ) (hq : 12 ≤ q) : 200 * (q + 1) ≤ 2 ^ q := by
 induction q with
 | zero => omega
 | succ q ih =>
  by_cases h1 : 12 ≤ q
  · have h := ih h1; rw [pow_succ]; omega
  · have h0 : q = 11 := by omega
    subst h0; norm_num
private lemma wq (k : ℕ) (hk : 14 ≤ k) : 900 * k + 100 ≤ 2 ^ k := by
 induction k with
 | zero => omega
 | succ k ih =>
  by_cases h1 : 14 ≤ k
  · have h := ih h1; rw [pow_succ]; omega
  · have h0 : k = 13 := by omega
    subst h0; norm_num
private lemma wv (k : ℕ) :
 ((k + 2 : ℕ) : ℝ) ^ 5 ≤ (2 : ℝ) ^ 25 * (2 : ℝ) ^ k := by
 induction k with
 | zero => norm_num
 | succ k ih =>
  by_cases hk : k < 8
  · interval_cases k <;> norm_num
  · have h2 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 8 ≤ k by omega)
    have h1 : ((k + 1 + 2 : ℕ) : ℝ) ^ 5 ≤ 2 * ((k + 2 : ℕ) : ℝ) ^ 5 := by
     push_cast
     have h0 : (k : ℝ) + 3 ≤ (11 / 10 : ℝ) * ((k : ℝ) + 2) := by linarith
     refine (show _ = ((k : ℝ) + 3) ^ 5 by ring).trans_le ?_
     refine (show _ ≤ ((11 / 10 : ℝ) * ((k : ℝ) + 2)) ^ 5 from ppl (by linarith) h0 5).trans ?_
     refine (show _ = (11 / 10 : ℝ) ^ 5 * ((k : ℝ) + 2) ^ 5 from mul_pow _ _ 5).trans_le ?_
     exact mlr (by norm_num) (by positivity)
    refine (show _ ≤ 2 * ((2 : ℝ) ^ 25 * (2 : ℝ) ^ k) by linarith).trans_eq ?_
    rw [pow_succ]; ring
private lemma wL {x : ℝ} (hx : 0 < x) :
 rexp (-x) ≤ ((Nat.factorial 9 : ℕ) : ℝ) / x ^ 9 := by
 have h1 := Real.sum_le_exp_of_nonneg hx.le 10
 have h0 : x ^ 9 / ((Nat.factorial 9 : ℕ) : ℝ) ≤ rexp x :=
  (Finset.single_le_sum (fun i _ => by positivity) (by simp : (9 : ℕ) ∈ range 10)).trans h1
 rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos x) (by positivity), one_mul]
 have h2 : (0 : ℝ) < ((Nat.factorial 9 : ℕ) : ℝ) := ncp (Nat.factorial_pos 9)
 linarith [(div_le_iff₀ h2).mp h0]
private lemma yJ (m r : ℕ) (hm : 16384 ≤ m) (hb : 18 ≤ r)
 (hf : r ≤ m / 100) :
 (4 + 6 * (r : ℝ)) ^ 4 * (4 * ((m + m / 100 + 3 * r + 1 : ℕ) : ℝ) *
  (2 : ℝ) ^ (2 * ((m + m / 100 + 3 * r) - (m - m / 8))) * ((2 : ℝ) ^ ((m - m / 6) / 2))⁻¹ +
  (2 : ℝ) ^ (3 * ((m + m / 100 + 3 * r) - (m - m / 8))) / (2 : ℝ) ^ m + ((2 : ℝ) ^ (2 * r))⁻¹) ≤
  (2 : ℝ) ^ 40 * ((2 : ℝ) ^ r)⁻¹ := by
 have h4 : (m : ℝ) ≤ (2 : ℝ) ^ (m / 200) := by
  have h1 := wp (m / 200) (by omega); exact_mod_cast (show m ≤ 2 ^ (m / 200) by omega)
 have h0 : (4 + 6 * (r : ℝ)) ^ 4 ≤ (2 : ℝ) ^ (4 * (m / 200)) := by
  have ha : 4 + 6 * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 + 6 * r ≤ m by omega)
  rw [mul_comm 4, pow_mul]; exact ppl (by positivity) (ha.trans h4) 4
 have h6 : ((m + m / 100 + 3 * r + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (m / 200) := by
  have h1 : ((m + m / 100 + 3 * r + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
   exact_mod_cast (show m + m / 100 + 3 * r + 1 ≤ 2 * m by omega)
  linarith
 set μ : ℕ := (m + m / 100 + 3 * r) - (m - m / 8); set p2 : ℕ := (m - m / 6) / 2
 have he : (4 + 6 * (r : ℝ)) ^ 4 *
  (4 * ((m + m / 100 + 3 * r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * μ) * ((2 : ℝ) ^ p2)⁻¹) ≤
  8 * ((2 : ℝ) ^ r)⁻¹ := by
  calc
   _ ≤ (2 : ℝ) ^ (4 * (m / 200)) *
    (4 * (2 * (2 : ℝ) ^ (m / 200)) * (2 : ℝ) ^ (2 * μ) * ((2 : ℝ) ^ p2)⁻¹) := mul_le_mul h0
     (mlr (mlr (by linarith) (by positivity)) (by positivity)) (by positivity) (by positivity)
   _ = 8 * ((2 : ℝ) ^ (5 * (m / 200) + 2 * μ) * ((2 : ℝ) ^ p2)⁻¹) := by
    have hp : (2 : ℝ) ^ (4 * (m / 200)) * (2 : ℝ) ^ (m / 200) * (2 : ℝ) ^ (2 * μ) =
     (2 : ℝ) ^ (5 * (m / 200) + 2 * μ) := by
     rw [← pow_add, ← pow_add]; congr 1; omega
    rw [← hp]; ring
   _ ≤ 8 * ((2 : ℝ) ^ (p2 - r) * ((2 : ℝ) ^ p2)⁻¹) := mll (mlr
    (p2r (by omega)) (p2i _)) (by positivity)
   _ = 8 * ((2 : ℝ) ^ r)⁻¹ := by
    rw [p2d (by omega)]
 have hh : (4 + 6 * (r : ℝ)) ^ 4 * ((2 : ℝ) ^ (3 * μ) / (2 : ℝ) ^ m) ≤ ((2 : ℝ) ^ r)⁻¹ := by
  refine (show _ ≤ (2 : ℝ) ^ (4 * (m / 200)) * ((2 : ℝ) ^ (3 * μ) / (2 : ℝ) ^ m) from
   mlr h0 (by positivity)).trans ?_
  refine (show _ = (2 : ℝ) ^ (4 * (m / 200) + 3 * μ) / (2 : ℝ) ^ m by
   rw [← mul_div_assoc, ← pow_add]).trans_le ?_
  refine (show _ ≤ (2 : ℝ) ^ (m - r) / (2 : ℝ) ^ m from dlr (p2r (by omega)) (p2n _)).trans_eq ?_
  rw [div_eq_mul_inv, p2d (by omega)]
 have hg : (4 + 6 * (r : ℝ)) ^ 4 * ((2 : ℝ) ^ (2 * r))⁻¹ ≤ (2 : ℝ) ^ 38 * ((2 : ℝ) ^ r)⁻¹ := by
  have h1 : (4 + 6 * (r : ℝ)) ^ 4 ≤ (7 : ℝ) ^ 4 * ((r + 2 : ℕ) : ℝ) ^ 4 := by
   have h7 : (18 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hb
   rw [← mul_pow]; exact ppl (by positivity) (by push_cast; linarith) 4
  have h2 : ((r + 2 : ℕ) : ℝ) ^ 4 ≤ ((r + 2 : ℕ) : ℝ) ^ 5 := by
   have h5 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
   simpa [pow_succ] using le_mul_of_one_le_right (by positivity) h5
  have h3 : (7 : ℝ) ^ 4 * ((r + 2 : ℕ) : ℝ) ^ 5 ≤ (2 : ℝ) ^ 38 * (2 : ℝ) ^ r := by
   refine (show _ ≤ (2 : ℝ) ^ 13 * ((2 : ℝ) ^ 25 * (2 : ℝ) ^ r) from
    mul_le_mul (by norm_num) (wv r) (by positivity) (by positivity)).trans_eq ?_
   rw [← mul_assoc]; norm_num
  refine (show _ ≤ ((2 : ℝ) ^ 38 * (2 : ℝ) ^ r) * ((2 : ℝ) ^ (2 * r))⁻¹ from mlr
    (h1.trans ((mll h2 (by positivity)).trans h3)) (by positivity)).trans_eq ?_
  rw [two_mul, pow_add]; field_simp
 have h8 : (8 : ℝ) + 1 + (2 : ℝ) ^ 38 ≤ (2 : ℝ) ^ 40 := by norm_num
 have h9 : (0 : ℝ) < ((2 : ℝ) ^ r)⁻¹ := inv_pos.mpr (p2p r); rw [mul_add, mul_add]; linarith
private lemma wM {r h4 : ℕ} {U K_near : ℝ}
 (h9 : 18 ≤ r) (h8 : r ≤ 9 * (h4 + 2)) (hU : 0 < U)
 (h7 : (2 : ℝ) ^ h4 ≤ 2 * U)
 (hK : K_near = 256 * (2 * (7 : ℝ) ^ 4 * (9 : ℝ) ^ 5 * (2 : ℝ) ^ 26 *
  ((Nat.factorial 9 : ℕ) : ℝ) * (225 / 4 : ℝ) ^ 9)) :
 128 * (2 * (r : ℝ) * (4 + 6 * (r : ℝ)) ^ 4 * rexp (-(4 / 225 : ℝ) * U)) ≤ K_near * (U ^ 8)⁻¹ := by
 have h3 : 0 < K_near := by rw [hK]; positivity
 have hs : 4 + 6 * (r : ℝ) ≤ 7 * (r : ℝ) := by
  have : (18 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h9
  linarith
 have h0 : (r : ℝ) ≤ 9 * ((h4 + 2 : ℕ) : ℝ) := by exact_mod_cast h8
 have h5 : (r : ℝ) ^ 5 ≤ (9 : ℝ) ^ 5 * ((2 : ℝ) ^ 25 * (2 : ℝ) ^ h4) := (ppl (ncn r) h0 5).trans
   ((mul_pow _ _ 5).trans_le (mll (wv h4) (by positivity)))
 have h1 : 2 * (r : ℝ) * (4 + 6 * (r : ℝ)) ^ 4 ≤
  2 * (7 : ℝ) ^ 4 * (9 : ℝ) ^ 5 * (2 : ℝ) ^ 26 * U := by
  refine (show _ ≤ 2 * (r : ℝ) * (7 * (r : ℝ)) ^ 4 from
   mll (ppl (by positivity) hs 4) (by positivity)).trans ?_
  refine (show _ = 2 * (7 : ℝ) ^ 4 * (r : ℝ) ^ 5 by ring).trans_le ?_
  refine (show _ ≤ 2 * (7 : ℝ) ^ 4 * ((9 : ℝ) ^ 5 * ((2 : ℝ) ^ 25 * (2 : ℝ) ^ h4)) from
   mll h5 (by positivity)).trans ?_
  refine (show _ ≤ 2 * (7 : ℝ) ^ 4 * ((9 : ℝ) ^ 5 * ((2 : ℝ) ^ 25 * (2 * U))) from mll (mll
    (mll h7 (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  ring
 have h2 : rexp (-(4 / 225 : ℝ) * U) ≤ ((Nat.factorial 9 : ℕ) : ℝ) * (225 / 4 : ℝ) ^ 9 / U ^ 9 := by
  have h := wL (show 0 < (4 / 225 : ℝ) * U by positivity)
  rw [neg_mul]; exact h.trans_eq (by rw [mul_pow]; field_simp)
 refine (mll (mul_le_mul h1 h2 (exp_nonneg _) (by positivity)) (by positivity)).trans ?_
 have h6 : 128 * ((2 * (7 : ℝ) ^ 4 * (9 : ℝ) ^ 5 * (2 : ℝ) ^ 26 * U) *
  (((Nat.factorial 9 : ℕ) : ℝ) * (225 / 4 : ℝ) ^ 9 / U ^ 9)) =
  (1 / 2 : ℝ) * K_near * (U ^ 8)⁻¹ := by
  rw [hK]; field_simp [hU.ne']; ring
 rw [h6]; linarith [show 0 ≤ K_near * (U ^ 8)⁻¹ by positivity]
private lemma wU (m P r : ℕ) (hm : 16384 ≤ m) (hj : 18 ≤ r)
 (hg : r ≤ m / 100) (hP : P < 2 ^ (m / 100)) (θ₂ : ℝ)
 (hθ₂ : θ₂ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) :
 (((2 : ℝ) ^ r)⁻¹) ^ 2 * (∑ h5 ∈ fI 1 (2 ^ r - 1),
  ∑ h6 ∈ fI 1 (2 ^ r - 1), ‖zj m P (m - m / 8) θ₂ h5 h6‖) ≤ (456 + (2 : ℝ) ^ 40) * ((2 : ℝ) ^ r)⁻¹ +
   2 * (r : ℝ) * (4 + 6 * (r : ℝ)) ^ 4 * rexp (-(4 / 225 : ℝ) * ((m : ℝ) * θ₂ ^ 2)) := by
 set a : ℕ := m - m / 8; set L : ℕ := m / 100; set μ : ℕ := (m + L + 3 * r) - a
 set U : ℝ := (m : ℝ) * θ₂ ^ 2; have h4 : 1 ≤ 2 ^ r := n1p; have hq := yJ m r hm hj hg
 have h0 : ∀ h5 ∈ fI 1 (2 ^ r - 1), ∀ h6 ∈ fI 1 (2 ^ r - 1),
  ‖zj m P a θ₂ h5 h6‖ ≤ (456 + (2 : ℝ) ^ 40) * ((2 : ℝ) ^ r)⁻¹ +
   2 * (4 + 6 * (r : ℝ)) ^ 4 * (2 : ℝ) ^ (zP h5 + 1) * rexp (-(4 / 225 : ℝ) * U) := by
  intro h5 h8 h6 h7; have hf := (mem_Icc.mp h8).1
  have ha : h5 < 2 ^ r := by have := (mem_Icc.mp h8).2; omega
  have he := (mem_Icc.mp h7).1
  have h9 : h6 < 2 ^ r := by have := (mem_Icc.mp h7).2; omega
  have hp := yI m L r P a μ (by omega) hg (by omega)
   (by omega) (by omega) (by omega) hP θ₂ ha h9
  have ho := w9 m P r hm hj hg hP θ₂ hθ₂ hf ha he h9
  have hn : ‖zj m P a θ₂ h5 h6‖ ≤ ‖zj m P a θ₂ h5 h6 - zv m P a μ (2 ^ (3 * r)) θ₂ h5 h6‖ +
   ‖zv m P a μ (2 ^ (3 * r)) θ₂ h5 h6‖ := by
   simpa using norm_add_le
    (zj m P a θ₂ h5 h6 - zv m P a μ (2 ^ (3 * r)) θ₂ h5 h6)
    (zv m P a μ (2 ^ (3 * r)) θ₂ h5 h6)
  linarith
 have hh : ((2 ^ r - 1 + 1 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
  exact_mod_cast (show 2 ^ r - 1 + 1 - 1 ≤ 2 ^ r by omega)
 have h2 : ∑ h5 ∈ fI 1 (2 ^ r - 1), ∑ h6 ∈ fI 1 (2 ^ r - 1), ‖zj m P a θ₂ h5 h6‖ ≤
  ((2 : ℝ) ^ r) ^ 2 * ((456 + (2 : ℝ) ^ 40) * ((2 : ℝ) ^ r)⁻¹) + ((2 : ℝ) ^ r) ^ 2 *
   (2 * (r : ℝ) * (4 + 6 * (r : ℝ)) ^ 4 * rexp (-(4 / 225 : ℝ) * U)) := by
  refine (sls fun h5 h8 => sls fun h6 h7 => h0 h5 h8 h6 h7).trans ?_
  simp only [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]; refine add_le_add ?_ ?_
  · rw [← mul_assoc, sq]
    exact mlr
     (mul_le_mul hh hh (ncn _) (by positivity)) (by positivity)
  · rw [← mul_sum]
    set hb : ℝ := 2 * (4 + 6 * (r : ℝ)) ^ 4 * rexp (-(4 / 225 : ℝ) * U)
    have h1 : ∑ h5 ∈ fI 1 (2 ^ r - 1), 2 * (4 + 6 * (r : ℝ)) ^ 4 * (2 : ℝ) ^ (zP h5 + 1) *
     rexp (-(4 / 225 : ℝ) * U) = hb * ∑ h5 ∈ fI 1 (2 ^ r - 1), (2 : ℝ) ^ (zP h5 + 1) := by
     rw [mul_sum]; exact scg rfl fun _ _ => by dsimp only [hb]; ring
    rw [h1]; have hk : 0 ≤ hb := by dsimp only [hb]; positivity
    have hl := wy r
    have h3 : 0 ≤ ∑ h5 ∈ fI 1 (2 ^ r - 1), (2 : ℝ) ^ (zP h5 + 1) := sno fun _ _ => p2n _
    refine (show _ ≤ (2 : ℝ) ^ r * (hb * ((r : ℝ) * (2 : ℝ) ^ r)) from
     mul_le_mul hh (mll hl hk) (mul_nonneg hk h3) (by positivity)).trans_eq ?_
    dsimp only [hb]; ring
 exact (mll h2 (by positivity)).trans_eq (by field_simp)

/-- Uniform second-order polynomial decay of the joint digital exponential sum `prefixExpSum`
across all binary scales `m ≥ 1`, all admissible prefixes `P < 2 ^ (m / 100)`, all linear
frequencies `θ₁ ∈ ℝ`, and all quadratic frequencies `θ₂ ∈ [-1 / 2, 1 / 2]`. -/
theorem prefixExpSum_uniform_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (m P : ℕ) (θ₁ θ₂ : ℝ),
      1 ≤ m → P < 2 ^ (m / 100) → θ₂ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) →
        ‖prefixExpSum m P θ₁ θ₂‖ ≤ C₀ / (1 + (m : ℝ) * θ₂ ^ 2) ^ 2 := by
 have hL : ∃ hk : ℝ, 0 < hk ∧ hk = 256 * (2 * (7 : ℝ) ^ 4 * (9 : ℝ) ^ 5 * (2 : ℝ) ^ 26 *
   ((Nat.factorial 9 : ℕ) : ℝ) * (225 / 4 : ℝ) ^ 9) := ⟨_, by positivity, rfl⟩
 rcases hL with ⟨hk, hK, hE⟩
 have hM : ∃ hu : ℝ, 1 ≤ hu ∧ hu = (2 : ℝ) ^ 8 * ((2 : ℝ) ^ 50 + hk) :=
  ⟨_, by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ 50 by norm_num,
   mul_nonneg (p2n 8) (by linarith)], rfl⟩
 rcases hM with ⟨hu, hB, hy⟩
 have hJ : ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ = max ((4097 : ℝ) ^ 2) hu :=
  ⟨_, zero_lt_one.trans_le (hB.trans (le_max_right _ _)), rfl⟩
 rcases hJ with ⟨C₀, hx, ht⟩; refine ⟨C₀, hx, fun m P θ₁ θ₂ hm hP hθ₂ => ?_⟩
 set U : ℝ := (m : ℝ) * θ₂ ^ 2; have h0 : 0 ≤ U := mul_nonneg (ncn m) (sq_nonneg θ₂)
 have hθ_sq : θ₂ ^ 2 ≤ 1 / 4 := by
  rw [← sq_abs]; exact (ppl (abs_nonneg _) (abs_le.mpr hθ₂) 2).trans_eq (by norm_num)
 have h5 : ‖pE m P θ₁ θ₂‖ ≤ 1 := by
  unfold pE prefixExpSum; rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  exact (mll ((nsl _ _).trans ((sls fun _ _ => (z5 _).le).trans (by simp)))
   (p2i m)).trans_eq (inv_mul_cancel₀ (p2p m).ne')
 by_cases hC : 16384 ≤ m
 · by_cases hz : 2 ≤ U
   · set hA : ℕ := Nat.log 2 ⌈U⌉₊
     set hD : ℕ := hA + 1; set r : ℕ := 9 * hD
     have h3 : 2 ≤ ⌈U⌉₊ := by exact_mod_cast (hz.trans (Nat.le_ceil U) : (2 : ℝ) ≤ (⌈U⌉₊ : ℝ))
     have hH : 1 ≤ hA := Nat.log_pos (by omega) h3; have hN : 18 ≤ r := by omega
     have hF : U ≤ (2 : ℝ) ^ hD := (Nat.le_ceil U).trans
      (by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two ⌈U⌉₊).le)
     have h6 : (2 : ℝ) ^ hA ≤ 2 * U := by
      have h1 : (2 : ℝ) ^ hA ≤ (⌈U⌉₊ : ℝ) := by
       exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌈U⌉₊ ≠ 0)
      linarith [Nat.ceil_lt_add_one h0]
     have hO : r ≤ m / 100 := by
      set km : ℕ := Nat.log 2 m
      have h8 : 14 ≤ km := by
       have h1 := Nat.log_mono_right (b := 2) hC
       have hS : Nat.log 2 (2 ^ 14) = 14 := Nat.log_pow one_lt_two 14
       have hR : (2 : ℕ) ^ 14 = 16384 := by norm_num
       rw [hR] at hS; omega
      have h9 : m < 2 ^ (km + 1) := Nat.lt_pow_succ_log_self one_lt_two m
      have h4 : ⌈U⌉₊ < 2 ^ km := by
       have hW : U ≤ (m : ℝ) / 4 := by
        dsimp only [U]; exact (mll hθ_sq (ncn m)).trans_eq (by ring)
       have hn : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (km + 1) := by
        exact_mod_cast (show m + 1 ≤ 2 ^ (km + 1) from h9)
       have ho : (2 : ℝ) ^ (km + 1) = 4 * (2 : ℝ) ^ (km - 1) := by
        rw [show km + 1 = (km - 1) + 2 by omega, pow_add]; ring
       have hX : (2 : ℝ) ^ km = 2 * (2 : ℝ) ^ (km - 1) := by
        conv_lhs => rw [show km = (km - 1) + 1 by omega, pow_succ]
        ring
       have hq : (1 : ℝ) ≤ (2 : ℝ) ^ (km - 1) := one_le_pow₀ one_le_two
       have h2 : (⌈U⌉₊ : ℝ) < (2 : ℝ) ^ km := by
        linarith only [Nat.ceil_lt_add_one h0, hW, hn, ho, hX, hq]
       exact_mod_cast h2
      have hG : hA < km := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr h4
      have hr := wq km h8; have hg : 2 ^ km ≤ m := Nat.pow_log_le_self 2 (by omega); omega
     have h7 : ((2 : ℝ) ^ r)⁻¹ ≤ (U ^ 8)⁻¹ := by
      refine iva (pow_pos (by linarith) 8) ?_
      refine (show _ ≤ U ^ 9 by
       rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg h0 8) (by linarith)).trans ?_
      refine (show _ ≤ ((2 : ℝ) ^ hD) ^ 9 from ppl h0 hF 9).trans_eq ?_
      rw [← pow_mul, mul_comm]
     set a : ℕ := m - m / 8; have hs := wg m P a r (by omega) (by omega) (by omega) θ₁ θ₂
     have hh : (2 : ℝ) ^ (r + a) / (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ r)⁻¹ := by
      refine (show _ ≤ (2 : ℝ) ^ (m - r) / (2 : ℝ) ^ m from
       dlr (p2r (by omega)) (p2n _)).trans_eq ?_
      rw [div_eq_mul_inv, p2d (by omega)]
     have hi : (2 : ℝ) ^ r / (2 : ℝ) ^ a ≤ ((2 : ℝ) ^ r)⁻¹ := by
      refine (show _ ≤ (2 : ℝ) ^ (a - r) / (2 : ℝ) ^ a from
       dlr (p2r (by omega)) (p2n _)).trans_eq ?_
      rw [div_eq_mul_inv, p2d (by omega)]
     have he := wU m P r hC hN hO hP θ₂ hθ₂; have ha := wM hN (by omega) (by linarith) h6 hE
     have hb : ‖prefixExpSum m P θ₁ θ₂‖ ^ 4 ≤ ((2 : ℝ) ^ 50 + hk) * (U ^ 8)⁻¹ := by
      have hd : (148 : ℝ) + 840 + 512 + 128 * (456 + (2 : ℝ) ^ 40) ≤ (2 : ℝ) ^ 50 := by
       norm_num
      have h1 : (148 + 840 + 512 + 128 * (456 + (2 : ℝ) ^ 40)) * ((2 : ℝ) ^ r)⁻¹ ≤
       (2 : ℝ) ^ 50 * ((2 : ℝ) ^ r)⁻¹ := mlr hd (p2i r)
      have h2 : (2 : ℝ) ^ 50 * ((2 : ℝ) ^ r)⁻¹ ≤ (2 : ℝ) ^ 50 * (U ^ 8)⁻¹ := mll h7 (p2n 50)
      linarith
     have hT : (U ^ 8)⁻¹ ≤ (2 : ℝ) ^ 8 / ((1 + U) ^ 2) ^ 4 := by
      have hQ : (1 + U) ^ 8 ≤ (2 : ℝ) ^ 8 * U ^ 8 :=
       (ppl (by linarith only [h0]) (show 1 + U ≤ 2 * U by linarith) 8).trans_eq
        (mul_pow 2 U 8)
      rw [show ((1 + U) ^ 2) ^ 4 = (1 + U) ^ 8 by ring, inv_eq_one_div,
       div_le_div_iff₀ (pow_pos (by linarith) 8)
        (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one h0) 8), one_mul]
      exact hQ
     have hf : ‖pE m P θ₁ θ₂‖ ^ 4 ≤ (C₀ / (1 + U) ^ 2) ^ 4 := by
      have hv : hu ≤ C₀ := ht ▸ le_max_right _ _; have hI : (1 : ℝ) ≤ C₀ := hB.trans hv
      have hw : hu ≤ C₀ ^ 4 := hv.trans (by
       rw [show C₀ ^ 4 = C₀ * C₀ ^ 3 by ring]
       exact le_mul_of_one_le_right (zero_le_one.trans hI) (one_le_pow₀ hI))
      refine (show _ ≤ ((2 : ℝ) ^ 50 + hk) * ((2 : ℝ) ^ 8 / ((1 + U) ^ 2) ^ 4) from
       hb.trans (mll hT (add_nonneg (p2n 50) hK.le))).trans ?_
      refine (show _ = hu / ((1 + U) ^ 2) ^ 4 by rw [hy]; ring).trans_le ?_
      refine (dlr hw (pow_nonneg (sq_nonneg _) 4)).trans_eq ?_
      exact (div_pow _ _ 4).symm
     by_contra hgt; push Not at hgt
     linarith [pow_lt_pow_left₀ hgt (dvn (by linarith) (sq_nonneg _)) (by omega : 4 ≠ 0)]
   · have hZ : U < 2 := not_le.mp hz
     have h1 : (1 + U) ^ 2 ≤ 9 :=
      (ppl (by linarith only [h0]) (show 1 + U ≤ 3 by linarith) 2).trans_eq (by norm_num)
     have h2 : (9 : ℝ) ≤ C₀ := ht ▸ le_trans (by norm_num) (le_max_left ((4097 : ℝ) ^ 2) hu)
     exact h5.trans ((one_le_div (sq_pos_of_pos (by linarith only [h0]))).mpr (h1.trans h2))
 · have hj : (m : ℝ) ≤ 16384 := by exact_mod_cast (show m ≤ 16384 by omega)
   have hl : U ≤ 4096 := by
    dsimp only [U]; linarith only [mul_le_mul hθ_sq hj (ncn m) (by norm_num)]
   have h1 : (1 + U) ^ 2 ≤ (4097 : ℝ) ^ 2 := ppl (by linarith only [h0]) (by linarith only [hl]) 2
   exact h5.trans ((one_le_div (sq_pos_of_pos (by linarith only [h0]))).mpr
    (h1.trans (ht ▸ le_max_left _ _)))
private lemma yS (a b : ℝ) (_ : a ≤ b) :
 ∫ u in a..b, ((1 + u ^ 2) ^ 2)⁻¹ ≤ 4 := by
 set f : ℝ → ℝ := fun u => ((1 + u ^ 2) ^ 2)⁻¹
 have h0 : Continuous f := Continuous.inv₀ (by fun_prop) fun u =>
  pow_ne_zero 2 (by linarith [sq_nonneg u])
 have h3 : ∀ u : ℝ, 0 ≤ f u := fun u => ivn (sq_nonneg _)
 set A : ℝ := min a (-1); set B : ℝ := max b 1
 have hk : ∫ u in a..b, f u ≤ ∫ u in A..B, f u := by
  have hl := iai
   (h0.intervalIntegrable (μ := volume) A a) (h0.intervalIntegrable (μ := volume) a b)
  have hh := iai
   (h0.intervalIntegrable (μ := volume) A b) (h0.intervalIntegrable (μ := volume) b B)
  have hj : 0 ≤ ∫ u in A..a, f u := integral_nonneg (min_le_left _ _) fun u _ => h3 u
  have hm : 0 ≤ ∫ u in b..B, f u := integral_nonneg (le_max_left _ _) fun u _ => h3 u
  linarith
 have h2 : ∀ R : ℝ, 1 ≤ R → ∫ u in (1 : ℝ)..R, f u ≤ 1 := by
  intro R hR
  have h6 : IntervalIntegrable (fun u : ℝ => (u ^ 2)⁻¹) volume (1 : ℝ) R :=
   (ContinuousOn.inv₀ (by fun_prop) fun u hu => by
    rw [Set.uIcc_of_le hR] at hu; have hf : 0 < u := by linarith [hu.1]
    positivity).intervalIntegrable
  have h8 : ∫ u in (1 : ℝ)..R, f u ≤ ∫ u in (1 : ℝ)..R, (u ^ 2)⁻¹ :=
   integral_mono_on hR (h0.intervalIntegrable (μ := volume) 1 R) h6
    fun u hu => by
    dsimp only [f]; have hf : 0 < u := by linarith [hu.1]
    exact iva (pow_pos hf 2) ((le_add_of_nonneg_left zero_le_one).trans
     (le_self_pow₀ (by linarith only [sq_nonneg u]) two_ne_zero))
  have h5 : ∀ x ∈ Set.uIcc (1 : ℝ) R,
   HasDerivAt (fun t : ℝ => -(t⁻¹)) ((x ^ 2)⁻¹) x := fun x hx => by
   rw [Set.uIcc_of_le hR] at hx; have h1 := (hasDerivAt_inv (show x ≠ 0 by linarith [hx.1])).neg
   rwa [neg_neg] at h1
  rw [integral_eq_sub_of_hasDerivAt h5 h6] at h8
  have h9 : 0 ≤ R⁻¹ := by linarith [ivn (show (0 : ℝ) ≤ R by linarith)]
  linarith
 have ha : ∫ u in A..(-1 : ℝ), f u ≤ 1 := by
  have h4 := integral_comp_neg f (a := (1 : ℝ)) (b := -A)
  have h7 : (fun x : ℝ => f (-x)) = f := by ext x; simp [f]
  rw [h7, neg_neg] at h4; have hg : A ≤ -1 := min_le_right _ _
  rw [← h4]; exact h2 (-A) (by linarith)
 have hb : ∫ u in (-1 : ℝ)..(1 : ℝ), f u ≤ 2 :=
  (integral_mono_on (by norm_num) (h0.intervalIntegrable (μ := volume) (-1) 1)
   intervalIntegrable_const fun u _ => by
    dsimp only [f]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg u)))).trans
   (by norm_num)
 have hd := iai
  (h0.intervalIntegrable (μ := volume) A (-1)) (h0.intervalIntegrable (μ := volume) (-1) 1)
 have he := iai
  (h0.intervalIntegrable (μ := volume) A 1) (h0.intervalIntegrable (μ := volume) 1 B)
 linarith [h2 B (le_max_right _ _)]
private lemma yh (m P : ℕ) (t : ℤ) :
 (((range (2 ^ m)).filter (fun k =>
  (pC ((P * 2 ^ m + k) ^ 2) : ℤ) - 2 * (pC (P * 2 ^ m + k) : ℤ) = t)).card :
   ℝ) / (2 : ℝ) ^ m =
  (∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), pE m P (-2 * θ) θ * uC (-(t : ℝ) * θ)).re := by
 have hc : (((((range (2 ^ m)).filter (fun k =>
  (pC ((P * 2 ^ m + k) ^ 2) : ℤ) - 2 * (pC (P * 2 ^ m + k) : ℤ) = t)).card :
   ℝ) / (2 : ℝ) ^ m : ℝ) : ℂ) =
  ∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), pE m P (-2 * θ) θ * uC (-(t : ℝ) * θ) := by
  unfold pE prefixExpSum; simp_rw [mul_assoc ((2 : ℂ) ^ m)⁻¹, sum_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have h0 : ∀ k ∈ range (2 ^ m), ∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
     uC (-2 * θ * (pC (P * 2 ^ m + k) : ℝ) +
      θ * (pC ((P * 2 ^ m + k) ^ 2) : ℝ)) * uC (-(t : ℝ) * θ) =
     if (pC ((P * 2 ^ m + k) ^ 2) : ℤ) - 2 * (pC (P * 2 ^ m + k) : ℤ) = t
      then 1 else 0 := by
     intro k _; set dk : ℤ := (pC ((P * 2 ^ m + k) ^ 2) : ℤ) - 2 * (pC (P * 2 ^ m + k) : ℤ) - t
     have h1 : ∀ θ : ℝ, uC (-2 * θ * (pC (P * 2 ^ m + k) : ℝ) +
      θ * (pC ((P * 2 ^ m + k) ^ 2) : ℝ)) * uC (-(t : ℝ) * θ) = uC ((dk : ℝ) * θ) := fun θ => by
      rw [← zc]; congr 1; simp only [dk]; push_cast; ring
     simp_rw [h1]; rw [yo]
     have h2 : dk = 0 ↔ (pC ((P * 2 ^ m + k) ^ 2) : ℤ) - 2 * (pC (P * 2 ^ m + k) : ℤ) = t := by
      dsimp only [dk]; omega
     by_cases h : dk = 0
     · rw [if_pos h, if_pos (h2.mp h)]
     · rw [if_neg h, if_neg (mt h2.mpr h)]
    rw [sum_congr rfl h0, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]; push_cast; ring
  · intro k _
    exact ((z7.comp (by fun_prop)).mul (z7.comp (by fun_prop))).intervalIntegrable _ _
 simpa only [Complex.ofReal_re] using congr_arg Complex.re hc
private lemma yK :
 ∃ h7 : ℝ, 0 < h7 ∧ ∀ (m P : ℕ) (t : ℤ), 1 ≤ m → P < 2 ^ (m / 100) →
  (((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
   2 * (pC (P * 2 ^ m + k) : ℤ) = t)).card : ℝ) ≤ h7 * (2 : ℝ) ^ m / √(m : ℝ) := by
 rcases prefixExpSum_uniform_bound with ⟨C₀, h8, h9⟩
 refine ⟨4 * C₀, by positivity, fun m P t hm hP => ?_⟩
 have h0 : (0 : ℝ) < (m : ℝ) := ncp (by omega); have h1 : 0 < √(m : ℝ) := sqrt_pos.mpr h0
 have h3 : (((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
  2 * (pC (P * 2 ^ m + k) : ℤ) = t)).card : ℝ) / (2 : ℝ) ^ m ≤ 4 * C₀ / √(m : ℝ) := by
  rw [yh]; have h4 : IntervalIntegrable
   (fun θ : ℝ => pE m P (-2 * θ) θ * uC (-(t : ℝ) * θ))
   volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
   unfold pE prefixExpSum
   exact ((continuous_const.mul (continuous_finsetSum _ fun k _ => z7.comp (by fun_prop))).mul
    (z7.comp (by fun_prop))).intervalIntegrable _ _
  have h5 : IntervalIntegrable (fun θ : ℝ => C₀ / (1 + (m : ℝ) * θ ^ 2) ^ 2)
   volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := (continuous_const.div (by fun_prop) fun x =>
   pow_ne_zero 2 (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (ncn m) (sq_nonneg x))).ne').intervalIntegrable _ _
  refine (Complex.re_le_norm _).trans ?_
  refine (show _ ≤ ∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖pE m P (-2 * θ) θ * uC (-(t : ℝ) * θ)‖ from
   norm_integral_le_integral_norm (by norm_num)).trans ?_
  refine (show _ ≤ ∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), C₀ / (1 + (m : ℝ) * θ ^ 2) ^ 2 from
   integral_mono_on (by norm_num) h4.norm h5 fun θ hθ => by
    rw [norm_mul, z5, mul_one]; exact h9 m P (-2 * θ) θ hm hP hθ).trans ?_
  refine (show _ = C₀ * (√(m : ℝ))⁻¹ * ∫ u in (-(√(m : ℝ) / 2))..(√(m : ℝ) / 2), ((1 + u ^ 2) ^ 2)⁻¹
   by
   have h6 : (fun θ : ℝ => C₀ / (1 + (m : ℝ) * θ ^ 2) ^ 2) =
    (fun θ : ℝ => C₀ * ((1 + (√(m : ℝ) * θ) ^ 2) ^ 2)⁻¹) := by
    ext θ; rw [mul_pow, sq_sqrt h0.le, div_eq_mul_inv]
   rw [h6, intervalIntegral.integral_const_mul]; have h2 := integral_comp_mul_left
    (fun u : ℝ => ((1 + u ^ 2) ^ 2)⁻¹) h1.ne'
    (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
   simp only [smul_eq_mul] at h2; rw [h2, ← mul_assoc]
   congr 2 <;> ring).trans_le ?_
  refine (show _ ≤ C₀ * (√(m : ℝ))⁻¹ * 4 from
   mll (yS _ _ (by linarith)) (by positivity)).trans_eq ?_
  ring
 rw [div_le_iff₀ (by positivity)] at h3; exact h3.trans_eq (by ring)

end UniformExponentialSum
/-! ## Joint Gaussian moments of `(B(k), B(k ^ 2))` and central characteristic function -/

section JointGaussianMoments
open Filter MeasureTheory Real
open Set (Icc Ico Ioc Ioo Ici Ioi)
open Finset hiding Icc Ico Ioc Ioo Ici Ioi mem_univ
open intervalIntegral (integral_add_adjacent_intervals norm_integral_le_integral_norm
 integral_comp_add_right integral_comp_mul_add integral_comp_mul_left integral_comp_mul_right
 integral_comp_neg integral_eq_sub_of_hasDerivAt integral_finsetSum integral_mono_on
 integral_nonneg integral_ofReal integral_symm)
private def y2 (m g : ℕ) : Finset ℕ := fO g (m - g) ∪ fO (m + g) (2 * m - g)
private lemma zR (m g : ℕ) (hg : 2 * g ≤ m) :
 y2 m g ⊆ range (2 * m) ∧ (y2 m g).card = 2 * m - 4 * g := by
 have h0 : Disjoint (fO g (m - g)) (fO (m + g) (2 * m - g)) := by
  rw [disjoint_left]; intro j h1 h2; rw [mem_Ico] at h1 h2; omega
 refine ⟨fun j hj => mrm ?_, ?_⟩
 · rcases mem_union.mp hj with h | h <;> (rw [mem_Ico] at h; omega)
 · rw [y2, card_union_of_disjoint h0, Nat.card_Ico, Nat.card_Ico]; omega
private lemma wP (m : ℕ) (S : Finset ℕ) (hS : S ⊆ range m) (ho : S.Nonempty) :
 ∑ k ∈ range (2 ^ m), ∏ i ∈ S, zl i k = 0 := by
 set h9 : ℕ := S.max' ho; have hf : h9 ∈ S := max'_mem S ho; have hn : h9 < m := mrp (hS hf)
 set he : ℕ → ℕ := fun k => if (k / 2 ^ h9) % 2 = 0 then k + 2 ^ h9 else k - 2 ^ h9
 have hh : ∀ k : ℕ, ∃ q b r : ℕ, b < 2 ∧ r < 2 ^ h9 ∧
  k = (2 * q + b) * 2 ^ h9 + r ∧ (k / 2 ^ h9) % 2 = b := fun k => by
  have hl : 0 < 2 ^ h9 := n2p h9; set u := k / 2 ^ h9; set r := k % 2 ^ h9
  refine ⟨u / 2, u % 2, r, Nat.mod_lt u two_pos, Nat.mod_lt k hl, ?_, rfl⟩
  have h1 := (Nat.div_add_mod u 2).symm; have h2 := (Nat.div_add_mod k (2 ^ h9)).symm
  refine (show _ = 2 ^ h9 * (2 * (u / 2) + u % 2) + r by rw [← h1]; exact h2).trans ?_
  ring
 have h0 : ∀ k ∈ range (2 ^ m), he k ∈ range (2 ^ m) ∧ he (he k) = k ∧
  zl h9 (he k) = -zl h9 k ∧ ∀ i ∈ S.erase h9, zl i (he k) = zl i k := by
  intro k hk; have hv : k < 2 ^ m := mrp hk; rcases hh k with ⟨q, b, r, hu, hr, hg, hj⟩
  have hl : 0 < 2 ^ h9 := n2p h9
  have hq : 2 ^ m = 2 ^ (m - h9 - 1) * (2 * 2 ^ h9) := by
   refine (show _ = 2 ^ ((m - h9 - 1) + (h9 + 1)) by congr 1; omega).trans ?_
   refine (show _ = 2 ^ (m - h9 - 1) * 2 ^ (h9 + 1) from pow_add _ _ _).trans ?_
   rw [pow_succ]; ring
  have h5 : q < 2 ^ (m - h9 - 1) := by
   by_contra hge; push Not at hge
   have h1 := Nat.mul_le_mul_right (2 * 2 ^ h9) hge
   rw [← hq, show q * (2 * 2 ^ h9) = 2 * q * 2 ^ h9 by ring] at h1; rw [Nat.add_mul] at hg; omega
  set b' : ℕ := 1 - b; have hm : b = 0 ∨ b = 1 := by omega
  have h3 : he k = (2 * q + b') * 2 ^ h9 + r := by
   dsimp only [he, b']; rw [hj]; rcases hm with hb0 | hb1
   · rw [hb0] at hg ⊢; simp only [↓reduceIte, Nat.sub_zero]; linarith
   · rw [hb1]; simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, add_zero]
     have : k = (2 * q + 1) * 2 ^ h9 + r := by rwa [hb1] at hg
     have : 2 ^ h9 ≤ (2 * q + 1) * 2 ^ h9 + r := by rw [Nat.add_mul, one_mul]; omega
     have : (2 * q + 1) * 2 ^ h9 + r = 2 * q * 2 ^ h9 + r + 2 ^ h9 := by ring
     omega
  have ht : he k < 2 ^ m := by
   have h1 : (q + 1) * (2 * 2 ^ h9) ≤ 2 ^ m := by rw [hq]; exact Nat.mul_le_mul_right _ (by omega)
   have h6 : b' ≤ 1 := by dsimp only [b']; omega
   have hm := Nat.mul_le_mul_right (2 ^ h9) (show 2 * q + b' ≤ 2 * q + 1 by omega)
   rw [show (q + 1) * (2 * 2 ^ h9) = (2 * q + 1) * 2 ^ h9 + 2 ^ h9 by ring] at h1; rw [h3]; omega
  have hp : (he k / 2 ^ h9) % 2 = b' := by
   rw [h3, add_comm, Nat.add_mul_div_right _ _ hl, Nat.div_eq_of_lt hr, zero_add]
   dsimp only [b']; omega
  refine ⟨mrm ht, ?_, ?_, ?_⟩
  · change (if (he k / 2 ^ h9) % 2 = 0 then he k + 2 ^ h9 else he k - 2 ^ h9) = k
    rw [hp, h3]; dsimp only [b']; rcases hm with hb0 | hb1
    · simp only [hb0, Nat.sub_zero, one_ne_zero, ↓reduceIte] at hg ⊢
      rw [hg, show (2 * q + 1) * 2 ^ h9 + r = (2 * q + 0) * 2 ^ h9 + r + 2 ^ h9 by ring,
       Nat.add_sub_cancel]
    · simp only [hb1, Nat.sub_self, ↓reduceIte] at hg ⊢; rw [hg]; ring
  · unfold zl; rw [hp, hj]; dsimp only [b']
    rcases hm with hb0 | hb1
    · rw [hb0]; norm_num
    · rw [hb1]; norm_num
  · intro i hi
    have h7 : i < h9 := lt_of_le_of_ne (le_max' S i (mem_of_mem_erase hi))
     (Finset.ne_of_mem_erase hi)
    have hs : 2 ^ h9 = 2 ^ i * (2 * 2 ^ (h9 - i - 1)) := by
     refine (show _ = 2 ^ (i + (1 + (h9 - i - 1))) by congr 1; omega).trans ?_
     rw [pow_add, pow_add, pow_one]
    have h4 : ∀ c : ℕ, (((c * 2 ^ h9 + r) / 2 ^ i) % 2) = (r / 2 ^ i) % 2 := fun c => by
     have : c * 2 ^ h9 + r = r + 2 ^ i * (2 * (c * 2 ^ (h9 - i - 1))) := by rw [hs]; ring
     rw [this, Nat.add_mul_div_left _ _ (n2p i)]; omega
    unfold zl; rw [h3, h4 (2 * q + b'), hg, h4 (2 * q + b)]
 have h8 : ∑ k ∈ range (2 ^ m), ∏ i ∈ S, zl i k = -(∑ k ∈ range (2 ^ m), ∏ i ∈ S, zl i k) := by
  rw [← sum_neg_distrib]; refine sum_bij (fun k _ => he k) (fun k hk => (h0 k hk).1)
   (fun a ha b hb e => by
    have := congr_arg he e
    rwa [(h0 a ha).2.1, (h0 b hb).2.1] at this)
   (fun k hk => ⟨he k, (h0 k hk).1, (h0 k hk).2.1⟩)
   fun k hk => ?_
  rw [← Finset.mul_prod_erase S _ hf, ← Finset.mul_prod_erase S _ hf, (h0 k hk).2.2.1,
   prod_congr rfl fun i hi => (h0 k hk).2.2.2 i hi, neg_mul, neg_neg]
 linarith
private lemma wr (m i r : ℕ) (ha : r ≤ i) (h9 : i ≤ m) :
 (Finset.filter (fun k : ℕ => z0 ((k : ℝ) / (2 : ℝ) ^ i) < ((2 : ℝ) ^ r)⁻¹) (range (2 ^ m))).card ≤
  2 * 2 ^ (m - r) := by
 have h0 : ∀ h5 : ℕ, ((range (2 ^ i)).filter (fun u =>
  (h5 + u) % 2 ^ i < 2 ^ (i - r) ∨ 2 ^ i - 2 ^ (i - r) ≤ (h5 + u) % 2 ^ i)).card ≤
  2 * 2 ^ (i - r) := by
  intro h5; set T := range (2 ^ (i - r)) ∪ fO (2 ^ i - 2 ^ (i - r)) (2 ^ i)
  have hT : T.card ≤ 2 * 2 ^ (i - r) :=
   (card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega)
  refine (card_le_card_of_injOn (fun u => (h5 + u) % 2 ^ i) (fun u hu => ?_)
   (fun h7 hu₁ h6 hu₂ e => ?_)).trans hT
  · rcases (mfp hu).2 with h1 | h2
    · exact Finset.mem_union_left _ (mrm h1)
    · exact Finset.mem_union_right _
       (mem_Ico.mpr ⟨h2, Nat.mod_lt _ (n2p i)⟩)
  · have h1 := mrp (mfp hu₁).1
    have h2 := mrp (mfp hu₂).1; have d1 := (Nat.div_add_mod (h5 + h7) (2 ^ i)).symm
    have d2 := (Nat.div_add_mod (h5 + h6) (2 ^ i)).symm
    have em : (h5 + h7) % 2 ^ i = (h5 + h6) % 2 ^ i := e; rw [em] at d1
    have hq : (h7 : ℤ) - (h6 : ℤ) = (2 : ℤ) ^ i *
     ((((h5 + h7) / 2 ^ i : ℕ) : ℤ) - (((h5 + h6) / 2 ^ i : ℕ) : ℤ)) := by
     have z1 : ((h5 + h7 : ℕ) : ℤ) = (2 : ℤ) ^ i * (((h5 + h7) / 2 ^ i : ℕ) : ℤ) +
      (((h5 + h6) % 2 ^ i : ℕ) : ℤ) := by exact_mod_cast d1
     have z2 : ((h5 + h6 : ℕ) : ℤ) = (2 : ℤ) ^ i * (((h5 + h6) / 2 ^ i : ℕ) : ℤ) +
      (((h5 + h6) % 2 ^ i : ℕ) : ℤ) := by exact_mod_cast d2
     rw [Nat.cast_add] at z1 z2; linarith
    set q : ℤ := (((h5 + h7) / 2 ^ i : ℕ) : ℤ) - (((h5 + h6) / 2 ^ i : ℕ) : ℤ)
    have hb : q = 0 := by
     by_contra hne
     have h3 : (0 : ℤ) < (2 : ℤ) ^ i := pow_pos zero_lt_two _
     have h8 : (2 : ℤ) ^ i ≤ |(2 : ℤ) ^ i * q| := by
      rw [abs_mul, abs_of_pos h3]; exact le_mul_of_one_le_right h3.le (Int.one_le_abs hne)
     have hf : (h7 : ℤ) < (2 : ℤ) ^ i := by
      have : (h7 : ℤ) < ((2 ^ i : ℕ) : ℤ) := Int.ofNat_lt.mpr h1; simpa using this
     have he : (h6 : ℤ) < (2 : ℤ) ^ i := by
      have : (h6 : ℤ) < ((2 ^ i : ℕ) : ℤ) := Int.ofNat_lt.mpr h2; simpa using this
     rw [← hq] at h8; rcases le_total ((h7 : ℤ) - (h6 : ℤ)) 0 with hn | hp
     · rw [abs_of_nonpos hn] at h8; omega
     · rw [abs_of_nonneg hp] at h8; omega
    rw [hb, mul_zero] at hq; omega
 have h4 : Finset.filter (fun k : ℕ => z0 ((k : ℝ) / (2 : ℝ) ^ i) < ((2 : ℝ) ^ r)⁻¹)
  (range (2 ^ m)) ⊆
  Finset.filter (fun k : ℕ => k % 2 ^ i < 2 ^ (i - r) ∨ 2 ^ i - 2 ^ (i - r) ≤ k % 2 ^ i)
   (range (2 ^ m)) := fun k hk => mfm ⟨(mfp hk).1, zr k i r ha (mfp hk).2⟩
 refine (card_le_card h4).trans ?_
 rw [card_filter, yn m i h9]
 refine (show _ ≤ ∑ _q ∈ range (2 ^ (m - i)), 2 * 2 ^ (i - r) from
  sls fun q _ => by simpa only [← card_filter] using h0 (q * 2 ^ i)).trans_eq ?_
 rw [sum_const, card_range, smul_eq_mul, ← mul_left_comm, ← pow_add]; congr 2; omega
private lemma wi {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
 (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ i ∈ S, ‖b i‖ ≤ 1) :
 ‖(∏ i ∈ S, a i) - ∏ i ∈ S, b i‖ ≤ ∑ i ∈ S, ‖a i - b i‖ := by
 classical
 induction S using Finset.induction_on with
 | empty => simp
 | insert h3 S hni ih =>
  rw [prod_insert hni, prod_insert hni, sum_insert hni]
  have h0 : a h3 * (∏ i ∈ S, a i) - b h3 * (∏ i ∈ S, b i) =
   (a h3 - b h3) * (∏ i ∈ S, b i) + a h3 * ((∏ i ∈ S, a i) - ∏ i ∈ S, b i) := by ring
  have h4 : ‖∏ i ∈ S, b i‖ ≤ 1 := by
   rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i hi => hb i (mem_insert_of_mem hi)
  have h5 : ‖a h3‖ ≤ 1 := ha h3 (mem_insert_self h3 S)
  have h1 : ‖(a h3 - b h3) * ∏ i ∈ S, b i‖ ≤ ‖a h3 - b h3‖ := by
   rw [norm_mul]; exact mlo (norm_nonneg _) h4
  have h2 : ‖a h3 * ((∏ i ∈ S, a i) - ∏ i ∈ S, b i)‖ ≤ ∑ i ∈ S, ‖a i - b i‖ := by
   rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h5).trans
    (ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hb i (mem_insert_of_mem hi)))
  rw [h0]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
private lemma wj {ι : Type*} (S : Finset ι) (U : Finset ℤ)
 (c : ℤ → ℂ) (φ : ι → ℤ → ℕ → ℂ) (N : ℕ) (B : ℝ) (_ : 0 ≤ B)
 (h8 : ∀ f : ι → ℤ, (∀ i ∈ S, f i ∈ U) → ‖((N : ℂ)⁻¹) * ∑ k ∈ range N, ∏ i ∈ S, φ i (f i) k‖ ≤ B) :
 ‖((N : ℂ)⁻¹) * ∑ k ∈ range N, ∏ i ∈ S, ∑ h ∈ U, c h * φ i h k‖ ≤
  (∑ h ∈ U, ‖c h‖) ^ S.card * B := by
 classical
 induction S using Finset.induction_on generalizing φ with
 | empty =>
  simp only [prod_empty, card_empty, pow_zero, one_mul]
  simpa using h8 (fun _ => 0) (by simp)
 | insert h7 S hni ih =>
  simp_rw [prod_insert hni, sum_mul, mul_assoc]
  rw [sum_comm, mul_sum, card_insert_of_notMem hni, pow_succ', mul_assoc]
  refine (nsl _ _).trans ((sls fun h6 hh₀ => ?_).trans_eq (by rw [← sum_mul]))
  have h5 : ((N : ℂ)⁻¹) * (∑ k ∈ range N, c h6 * (φ h7 h6 k * ∏ i ∈ S, ∑ h ∈ U, c h * φ i h k)) =
   c h6 * (((N : ℂ)⁻¹) * ∑ k ∈ range N, φ h7 h6 k * ∏ i ∈ S, ∑ h ∈ U, c h * φ i h k) := by
   simp_rw [← mul_sum]; ring
  rw [h5, norm_mul]; refine mll ?_ (norm_nonneg _)
  have h4 : ∀ (T : Finset ι), (∀ f : T → ℤ, (∀ i : T, f i ∈ U) →
   ‖((N : ℂ)⁻¹) * ∑ k ∈ range N, φ h7 h6 k * ∏ i : T, φ i.1 (f i) k‖ ≤ B) →
   ‖((N : ℂ)⁻¹) * ∑ k ∈ range N, φ h7 h6 k * ∏ i ∈ T, ∑ h ∈ U, c h * φ i h k‖ ≤
    (∑ h ∈ U, ‖c h‖) ^ T.card * B := by
   intro T hT
   have h1 : ∀ k : ℕ, (∏ i ∈ T, ∑ h ∈ U, c h * φ i h k) = ∑ f ∈ Fintype.piFinset (fun _ : T => U),
     (∏ i : T, c (f i)) * ∏ i : T, φ i.1 (f i) k := fun k => by
    rw [← prod_coe_sort T (fun i => ∑ h ∈ U, c h * φ i h k), prod_univ_sum]
    exact scg rfl fun _ _ => prod_mul_distrib
   simp_rw [h1, mul_sum]; rw [sum_comm]; simp_rw [← mul_sum]
   have h2 : ∀ f ∈ Fintype.piFinset (fun _ : T => U), ‖((N : ℂ)⁻¹) * ∑ k ∈ range N,
    φ h7 h6 k * ((∏ i : T, c (f i)) * ∏ i : T, φ i.1 (f i) k)‖ ≤
    (∏ i : T, ‖c (f i)‖) * B := fun f hf => by
    have h9 : ∀ i : T, f i ∈ U := fun i => (Fintype.mem_piFinset.mp hf) i
    have hc : ((N : ℂ)⁻¹) * (∑ k ∈ range N,
     φ h7 h6 k * ((∏ i : T, c (f i)) * ∏ i : T, φ i.1 (f i) k)) =
     (∏ i : T, c (f i)) * (((N : ℂ)⁻¹) * ∑ k ∈ range N, φ h7 h6 k * ∏ i : T, φ i.1 (f i) k) := by
     rw [mul_left_comm]; congr 1; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [hc, norm_mul, norm_prod]; exact mll (hT f h9) (prod_nonneg fun _ _ => norm_nonneg _)
   have h3 : ∑ f ∈ Fintype.piFinset (fun _ : T => U), ∏ i : T, ‖c (f i)‖ =
    (∑ h ∈ U, ‖c h‖) ^ T.card := by
    exact (sum_prod_piFinset U (fun (_ : T) h => ‖c h‖)).trans
     (by rw [prod_const, card_univ, Fintype.card_coe])
   rw [mul_sum]; exact (nsl _ _).trans ((sls h2).trans_eq (by rw [← sum_mul, h3]))
  refine h4 S fun f hf => ?_
  let g : ι → ℤ := fun i => if hi : i ∈ S then f ⟨i, hi⟩ else h6
  have ha : ∀ i ∈ insert h7 S, g i ∈ U := fun i hi => by
   dsimp only [g]; split_ifs with h
   · exact hf ⟨i, h⟩
   · exact hh₀
  have h0 : ∀ k : ℕ, φ h7 h6 k * (∏ i : S, φ i.1 (f i) k) =
   ∏ i ∈ insert h7 S, φ i (g i) k := fun k => by
   rw [prod_insert hni]; congr 1
   · simp [g, hni]
   · rw [← prod_attach S]
     exact prod_congr rfl fun i _ => by simp [g, i.2]
  simpa only [h0] using h8 g ha
private lemma wV (m g r K P : ℕ) (hr : 1 ≤ r) (e7 : 3 * r + K + 2 ≤ g)
 (hY : 2 * g ≤ m) (hP : P < 2 ^ K) (hA hz : Finset ℕ)
 (hN : hA ⊆ fO g m) (hM : hz ⊆ y2 m g) (e3 : hA.Nonempty ∨ hz.Nonempty) :
 |((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
  (∏ i ∈ hA, zl i k) * ∏ j ∈ hz, zl j ((P * 2 ^ m + k) ^ 2)| ≤
  97 * ((hA.card + hz.card : ℕ) : ℝ) * ((2 : ℝ) ^ r)⁻¹ +
   (2 + 2 * ((2 * r + 1 : ℕ) : ℝ)) ^ (hA.card + hz.card) *
    (4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (g / 2))⁻¹) := by
 by_cases hB : hz = ∅
 · subst hB
   rcases e3 with h1 | h2
   · have hO : hA ⊆ range m := fun i hi => mrm (mem_Ico.mp (hN hi)).2
     simp only [prod_empty, mul_one, wP m hA hO h1, mul_zero, abs_zero]
     exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ncn _)) (p2i r))
      (mul_nonneg (pow_nonneg (by linarith only [ncn (2 * r + 1)]) _)
       (mul_nonneg (mul_nonneg zero_le_four (ncn _)) (p2i _)))
   · exact absurd rfl h2.ne_empty
 · have hC : hz.Nonempty := nonempty_iff_ne_empty.mpr hB
   set T : ℕ := 2 ^ (2 * r + 1); have hS : 1 ≤ T := n1p; set ι := Bool × ℕ
   set S : Finset ι := Finset.image (fun i => (false, i)) hA ∪ Finset.image (fun j => (true, j)) hz
   have h0 : Disjoint (Finset.image (fun i => (false, i)) hA)
    (Finset.image (fun j => (true, j)) hz) := by
    rw [disjoint_left]; intro x h1 h2; rcases mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases mem_image.mp h2 with ⟨_, _, h⟩; cases h
   have hd : S.card = hA.card + hz.card := by
    rw [card_union_of_disjoint h0, card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2,
     card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2]
   set hx : ι → ℕ → ℝ := fun idx k =>
    if idx.1 then (((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ (idx.2 + 1)
    else (k : ℝ) / (2 : ℝ) ^ (idx.2 + 1)
   have h3 : ∀ k : ℕ, (((∏ i ∈ hA, zl i k) * ∏ j ∈ hz, zl j ((P * 2 ^ m + k) ^ 2) : ℝ) : ℂ) =
    ∏ idx ∈ S, zo (hx idx k) := fun k => by
    rw [prod_union h0, prod_image fun _ _ _ _ h => (Prod.mk.inj h).2,
     prod_image fun _ _ _ _ h => (Prod.mk.inj h).2]
    push_cast; congr 1
    · exact prod_congr rfl fun i _ => by dsimp only [hx]; exact (wG i k).symm
    · exact prod_congr rfl fun j _ => by dsimp only [hx]; exact (wG j ((P * 2 ^ m + k) ^ 2)).symm
   have hn : ‖((2 : ℂ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m),
    ((∏ idx ∈ S, zo (hx idx k)) - ∏ idx ∈ S, zJ T (hx idx k)))‖ ≤
    97 * (S.card : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by
    have h4 : ∀ idx ∈ S, ∑ k ∈ range (2 ^ m), ‖zo (hx idx k) - zJ T (hx idx k)‖ ≤
     97 * (2 : ℝ) ^ m * ((2 : ℝ) ^ r)⁻¹ := by
     intro idx hR; set hF := (range (2 ^ m)).filter
      (fun k => z0 (2 * hx idx k) < ((2 : ℝ) ^ r)⁻¹)
     have hq : hF.card ≤ 48 * 2 ^ (m - r) := by
      have h5 : ∀ k : ℕ, 2 * hx idx k =
       if idx.1 then (((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ idx.2
       else (k : ℝ) / (2 : ℝ) ^ idx.2 := fun k => by
       dsimp only [hx]; split_ifs
       · rw [pow_succ]; field_simp; ring
       · rw [pow_succ]; field_simp
      rcases mem_union.mp hR with h1 | h2
      · rcases mem_image.mp h1 with ⟨i, hi, rfl⟩
        have e6 := mem_Ico.mp (hN hi); have hI : hF = Finset.filter
         (fun k : ℕ => z0 ((k : ℝ) / (2 : ℝ) ^ i) < ((2 : ℝ) ^ r)⁻¹)
         (range (2 ^ m)) := by
         ext k; simp [hF, h5]
        rw [hI]; exact (wr m i r (by omega) (by omega)).trans (by omega)
      · rcases mem_image.mp h2 with ⟨j, hj, rfl⟩
        rcases mem_union.mp (hM hj) with hjlo | hQ
        · have hT := mem_Ico.mp hjlo
          have hI : hF = (range (2 ^ m)).filter (fun k =>
           z0 ((((k + P * 2 ^ m) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ j) < ((2 : ℝ) ^ r)⁻¹) := by
           ext k; simp [hF, h5, add_comm]
          rw [hI]; exact (zY m j r (P * 2 ^ m) hr (by omega) (by omega)).trans
           (by omega)
        · have hT := mem_Ico.mp hQ
          have hI : hF = (range (2 ^ m)).filter (fun k =>
           z0 ((((P * 2 ^ m + k) ^ 2 : ℕ) : ℝ) / (2 : ℝ) ^ j) < ((2 : ℝ) ^ r)⁻¹) := by
           ext k; simp [hF, h5]
          rw [hI]; exact wo m j g r K P hr hT.1 (by omega) (by omega) hP
     have e1 : ∀ k ∈ range (2 ^ m), ‖zo (hx idx k) - zJ T (hx idx k)‖ ≤
      (if k ∈ hF then (2 : ℝ) else 0) + ((2 : ℝ) ^ r)⁻¹ := fun k hk => by
      split_ifs with hb
      · have h2 : ‖zo (hx idx k) - zJ T (hx idx k)‖ ≤ 2 := (norm_sub_le _ _).trans (by
         linarith only [(y5 (hx idx k)).le, yv T hS (hx idx k)])
        linarith only [h2, p2i r]
      · rw [zero_add, norm_sub_rev]
        have e0 : ((2 : ℝ) ^ r)⁻¹ ≤ z0 (2 * hx idx k) := by
         simp only [hF, mem_filter, hk, true_and, not_lt] at hb; exact hb
        exact v3 r hr (hx idx k) e0
     have hl : (range (2 ^ m)).filter (fun k => k ∈ hF) ⊆ hF := fun _ h => (mfp h).2
     have hs : (hF.card : ℝ) ≤ 48 * (2 : ℝ) ^ (m - r) := by exact_mod_cast hq
     have hV : (2 : ℝ) ^ (m - r) = (2 : ℝ) ^ m * ((2 : ℝ) ^ r)⁻¹ := by
      rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r by
       rw [← pow_add, nsc (by omega)]]; field_simp
     refine (sls e1).trans ?_
     rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
     have e8 : (((range (2 ^ m)).filter (fun k => k ∈ hF)).card : ℝ) ≤ (hF.card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hl)
     rw [hV] at hs; linarith
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have h8 : ‖∑ k ∈ range (2 ^ m), ((∏ idx ∈ S, zo (hx idx k)) - ∏ idx ∈ S, zJ T (hx idx k))‖ ≤
     (S.card : ℝ) * (97 * (2 : ℝ) ^ m * ((2 : ℝ) ^ r)⁻¹) := by
     refine (nsl _ _).trans ((sls fun k _ => wi S (fun idx => zo (hx idx k))
      (fun idx => zJ T (hx idx k))
      (fun _ _ => (y5 _).le)
      (fun _ _ => yv T hS _)).trans ?_)
     rw [sum_comm]; exact (sls h4).trans_eq (by simp)
    exact (mll h8 (p2i m)).trans_eq (by
     rw [show (S.card : ℝ) * (97 * (2 : ℝ) ^ m * ((2 : ℝ) ^ r)⁻¹) =
      (2 : ℝ) ^ m * (97 * (S.card : ℝ) * ((2 : ℝ) ^ r)⁻¹) by ring,
      inv_mul_cancel_left₀ (p2p m).ne'])
   have ho : ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), ∏ idx ∈ S, zJ T (hx idx k)‖ ≤
    (2 + 2 * ((2 * r + 1 : ℕ) : ℝ)) ^ S.card *
     (4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (g / 2))⁻¹) := by
    simp_rw [v0 T hS]; rw [show ((2 : ℂ) ^ m) = ((2 ^ m : ℕ) : ℂ) by push_cast; rfl]
    refine (wj S (yb T) (w2 T) (fun idx h k => uC ((h : ℝ) * hx idx k)) (2 ^ m)
     (4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (g / 2))⁻¹)
     (mul_nonneg (mul_nonneg zero_le_four (ncn _)) (p2i _))
     fun f hf => ?_).trans (mlr
      (ppl (sno fun _ _ => norm_nonneg _) (wK (2 * r + 1) (by omega)) S.card)
      (mul_nonneg (mul_nonneg zero_le_four (ncn _)) (p2i _)))
    set hy : ℕ := hz.max' hC; have hD : hy ∈ hz := max'_mem hz hC; have hE : hy ∈ y2 m g := hM hD
    have hH : g ≤ hy := by rcases mem_union.mp hE with h | h <;> (have := (mem_Ico.mp h).1; omega)
    set H : ℤ := f (true, hy) + ∑ j ∈ hz.erase hy, f (true, j) * (2 : ℤ) ^ (hy - j)
    have he : Odd H := by
     have hX : Odd (f (true, hy)) := (mfp (hf (true, hy)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hD)))).2
     have hL : Even (∑ j ∈ hz.erase hy, f (true, j) * (2 : ℤ) ^ (hy - j)) := by
      refine ⟨∑ j ∈ hz.erase hy, f (true, j) * (2 : ℤ) ^ (hy - j - 1), ?_⟩
      rw [← two_mul, mul_sum]; refine scg rfl fun j hj => ?_
      have eb : j < hy := lt_of_le_of_ne
       (le_max' hz j (mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
      have hp : (2 : ℤ) ^ (hy - j) = 2 * (2 : ℤ) ^ (hy - j - 1) := by
       conv_lhs => rw [show hy - j = (hy - j - 1) + 1 by omega, pow_succ]
       ring
      rw [hp]; ring
     rcases hX with ⟨a, ha⟩; rcases hL with ⟨b, hb⟩
     exact ⟨a + b, by dsimp only [H]; rw [ha, hb]; ring⟩
    have hg : (∑ j ∈ hz, (f (true, j) : ℝ) / (2 : ℝ) ^ (j + 1)) = (H : ℝ) / (2 : ℝ) ^ (hy + 1) := by
     rw [← Finset.add_sum_erase hz _ hD]; dsimp only [H]; push_cast; rw [add_div]
     congr 1; rw [sum_div]; refine scg rfl fun j hj => ?_
     have ea : j ≤ hy := le_max' hz j (mem_of_mem_erase hj)
     have hp : (2 : ℝ) ^ (hy + 1) = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (hy - j) := by
      rw [← pow_add]; congr 1; omega
     rw [hp]; field_simp
    set β : ℝ := (H : ℝ) * (2 * (P : ℝ) * (2 : ℝ) ^ m) / (2 : ℝ) ^ (hy + 1) +
     ∑ i ∈ hA, (f (false, i) : ℝ) / (2 : ℝ) ^ (i + 1)
    set γ : ℝ := (H : ℝ) * ((P * 2 ^ m : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (hy + 1)
    have h9 : ∀ k : ℕ, (∏ idx ∈ S, uC ((f idx : ℝ) * hx idx k)) =
     uC ((H : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ (hy + 1) + β * (k : ℝ) + γ) := fun k => by
     have h6 : ∀ (A : Finset ι) (ψ : ι → ℝ),
      (∏ a ∈ A, uC (ψ a)) = uC (∑ a ∈ A, ψ a) := fun A ψ => by
      classical
      induction A using Finset.induction_on with
      | empty => simp [zW]
      | insert a A ha ih => rw [prod_insert ha, sum_insert ha, zc, ih]
     refine (h6 S (fun idx => (f idx : ℝ) * hx idx k)).trans ?_; congr 1
     rw [sum_union h0, sum_image fun _ _ _ _ h => (Prod.mk.inj h).2,
      sum_image fun _ _ _ _ h => (Prod.mk.inj h).2]
     have e4 : (∑ i ∈ hA, (f (false, i) : ℝ) * hx (false, i) k) =
      (∑ i ∈ hA, (f (false, i) : ℝ) / (2 : ℝ) ^ (i + 1)) * (k : ℝ) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by simp only [hx, Bool.false_eq_true, ↓reduceIte]; ring
     have hZ : (∑ j ∈ hz, (f (true, j) : ℝ) * hx (true, j) k) =
      (∑ j ∈ hz, (f (true, j) : ℝ) / (2 : ℝ) ^ (j + 1)) * ((P * 2 ^ m + k : ℕ) : ℝ) ^ 2 := by
      rw [sum_mul]; refine scg rfl fun j _ => ?_
      simp only [hx, ↓reduceIte, Nat.cast_pow]; ring
     rw [e4, hZ, hg]; simp only [β, γ]; push_cast; ring
    simp_rw [h9]; have hw := yr m hy (by omega) H he β γ
    have hh : ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
     uC ((H : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ (hy + 1) + β * (k : ℝ) + γ)‖ ^ 2 ≤
     10 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ g)⁻¹ := by
     refine hw.trans ?_
     have hm : ((hy + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
      have := mrp ((zR m g hY).1 hE); exact_mod_cast (show hy + 1 ≤ 2 * m + 1 by omega)
     have hU : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * m)
     split_ifs with hjm
     · have b1 : ((2 : ℝ) ^ hy)⁻¹ ≤ ((2 : ℝ) ^ g)⁻¹ := iva (p2p _) (p2r hH)
       have b2 : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ g)⁻¹ := iva (p2p _) (p2r (by omega))
       have b3 : ((2 : ℝ) ^ g)⁻¹ ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ g)⁻¹ :=
        le_mul_of_one_le_left (p2i _) hU
       have b4 := mul_le_mul hm b2 (p2i _) (ncn _)
       have b5 : ((2 : ℝ) ^ hy)⁻¹ ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ g)⁻¹ := b1.trans b3
       linarith only [b4, b5, mul_nonneg (ncn (2 * m + 1)) (p2i g)]
     · have hQ : hy + g ≤ 2 * m := by
        rcases mem_union.mp hE with h | h <;>
         (have := mem_Ico.mp h; omega)
       have ht : (2 : ℝ) ^ hy / (2 : ℝ) ^ (2 * m) ≤ ((2 : ℝ) ^ g)⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ (p2p _) (p2p _), one_mul, ← pow_add]; exact p2r hQ
       have hu := mul_le_mul hm ht (dvn (p2n _) (p2n _)) (ncn _)
       exact ((show 10 * ((hy + 1 : ℕ) : ℝ) * (2 : ℝ) ^ hy / (2 : ℝ) ^ (2 * m) =
        10 * (((hy + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ hy / (2 : ℝ) ^ (2 * m))) by ring).trans_le
        (mll hu (by norm_num : (0 : ℝ) ≤ 10))).trans_eq (mul_assoc _ _ _).symm
    set hK : ℝ := 4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (g / 2))⁻¹
    have e2 : 10 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ g)⁻¹ ≤ hK ^ 2 := by
     have hU : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * m)
     have e5 : ((2 : ℝ) ^ g)⁻¹ ≤ (((2 : ℝ) ^ (g / 2))⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]; exact iva (p2p _) (p2r (by omega))
     rw [show hK ^ 2 = 16 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * (((2 : ℝ) ^ (g / 2))⁻¹) ^ 2 by
      dsimp only [hK]; ring]
     have hUx := le_mul_of_one_le_left (ncn (2 * m + 1)) hU; rw [← sq] at hUx
     exact mul_le_mul (by linarith only [hUx]) e5 (p2i g) (mul_nonneg (by norm_num) (sq_nonneg _))
    have hv : 0 ≤ hK := mul_nonneg (mul_nonneg zero_le_four (ncn _)) (p2i _)
    have e9 := norm_nonneg (((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
     uC ((H : ℝ) * (k : ℝ) ^ 2 / (2 : ℝ) ^ (hy + 1) + β * (k : ℝ) + γ))
    have hht := hh.trans e2; push_cast at e9 hht ⊢; exact le_of_sq_le_sq hht hv
   have h7 : |((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
    (∏ i ∈ hA, zl i k) * ∏ j ∈ hz, zl j ((P * 2 ^ m + k) ^ 2)| =
    ‖((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), ∏ idx ∈ S, zo (hx idx k)‖ := by
    rw [← norm_eq_abs, ← Complex.norm_real]; congr 1; simp_rw [← h3]; push_cast; rfl
   rw [h7, ← hd]; set hJ : ℂ := ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), ∏ idx ∈ S, zo (hx idx k)
   set hG : ℂ := ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), ∏ idx ∈ S, zJ T (hx idx k)
   have hO : hJ - hG = ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
    ((∏ idx ∈ S, zo (hx idx k)) - ∏ idx ∈ S, zJ T (hx idx k)) := by
    simp only [hJ, hG, ← mul_sub, sum_sub_distrib]
   have hW : ‖hJ‖ ≤ ‖hJ - hG‖ + ‖hG‖ := by simpa using norm_add_le (hJ - hG) hG
   rw [hO] at hW; linarith
private def z6 {q : ℕ} (A : Finset ℕ) (α : Fin q → ℕ) : Finset ℕ :=
 A.filter (fun a => Odd ((univ.filter (fun u : Fin q => α u = a)).card))
private lemma yk {q : ℕ} (A : Finset ℕ) (α : Fin q → ℕ)
 (hα : ∀ u : Fin q, α u ∈ A) (n : ℕ) :
 (∏ u : Fin q, zl (α u) n) = ∏ a ∈ z6 A α, zl a n := by
 have h0 : ∀ u ∈ (univ : Finset (Fin q)), α u ∈ A := fun u _ => hα u
 rw [← prod_fiberwise_of_maps_to h0, z6, prod_filter]; refine prod_congr rfl fun a _ => ?_
 rw [prod_congr rfl fun u hu => show zl (α u) n = zl a n by
  rw [(mfp hu).2], prod_const]
 set c := (univ.filter (fun u : Fin q => α u = a)).card
 rcases Nat.even_or_odd c with hev | hodd
 · rw [if_neg (Nat.not_odd_iff_even.mpr hev)]
   rcases hev with ⟨t, ht⟩; rw [ht, ← two_mul, pow_mul, va, one_pow]
 · rw [if_pos hodd]
   rcases hodd with ⟨t, ht⟩; rw [ht, pow_add, pow_mul, va, one_pow, pow_one, one_mul]
private def z4 (A : Finset ℕ) (q : ℕ) : ℕ :=
 ((Fintype.piFinset (fun _ : Fin q => A)).filter (fun α => z6 A α = ∅)).card
private lemma wW (A : Finset ℕ) {q : ℕ} (hq : Odd q) :
 z4 A q = 0 := by
 unfold z4; refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun α hα hemp => ?_)
 have h1 : ∀ u ∈ (univ : Finset (Fin q)), α u ∈ A := fun u _ => (Fintype.mem_piFinset.mp hα) u
 have h2 : ∑ a ∈ A, (univ.filter (fun u : Fin q => α u = a)).card = q := by
  simpa using (card_eq_sum_card_fiberwise h1).symm
 have h3 : ∀ a ∈ A, Even ((univ.filter (fun u : Fin q => α u = a)).card) := by
  intro a ha; rw [← Nat.not_odd_iff_even]; intro ho; have : a ∈ z6 A α := mfm ⟨ha, ho⟩
  simp [hemp] at this
 have h0 : Even (∑ a ∈ A, (univ.filter (fun u : Fin q => α u = a)).card) := by
  have : ∀ a ∈ A, (univ.filter (fun u : Fin q => α u = a)).card =
   2 * ((univ.filter (fun u : Fin q => α u = a)).card / 2) := fun a ha => by
   rcases h3 a ha with ⟨t, ht⟩; omega
  rw [sum_congr rfl this, ← mul_sum]; exact even_two_mul _
 rw [h2] at h0; exact (Nat.not_odd_iff_even.mpr h0) hq
private lemma yX (A : Finset ℕ) :
 ∀ t : ℕ, z4 A (2 * t) ≤ (t + 1) ^ (2 * t) * A.card ^ t := by
 intro t; set S := (Fintype.piFinset (fun _ : Fin (2 * t) => A)).filter
  (fun α => z6 A α = ∅)
 have h5 : ∀ α ∈ S, (Finset.image α Finset.univ).card ≤ t := by
  intro α hα; rcases mfp hα with ⟨hm, hg⟩
  have h6 : ∀ a ∈ Finset.image α Finset.univ,
   2 ≤ (univ.filter (fun u : Fin (2 * t) => α u = a)).card := by
   intro a ha; rcases mem_image.mp ha with ⟨hb, _, rfl⟩
   have h8 : 1 ≤ (univ.filter (fun u : Fin (2 * t) => α u = α hb)).card :=
    card_pos.mpr ⟨hb, by simp⟩
   have hl : ¬ Odd ((univ.filter (fun u : Fin (2 * t) => α u = α hb)).card) := by
    intro ho; have : α hb ∈ z6 A α := mfm ⟨(Fintype.mem_piFinset.mp hm) hb, ho⟩; simp [hg] at this
   rw [Nat.not_odd_iff_even] at hl; rcases hl with ⟨c, hc⟩; omega
  have h7 : ∑ a ∈ Finset.image α Finset.univ,
   (univ.filter (fun u : Fin (2 * t) => α u = a)).card = 2 * t := by
   simpa using (card_eq_sum_card_fiberwise
    (fun u (_ : u ∈ Finset.univ) => Finset.mem_image_of_mem α (Finset.mem_univ u))).symm
  have h2 : 2 * (Finset.image α Finset.univ).card ≤ 2 * t := by
   calc
     2 * (Finset.image α Finset.univ).card =
      ∑ _a ∈ Finset.image α Finset.univ, 2 := by simp [mul_comm]
     _ ≤ _ := sls h6
     _ = 2 * t := h7
  omega
 rcases eq_or_ne t 0 with rfl | ht0
 · simp [z4, z6]
 · by_cases hA : A.Nonempty
   · rcases hA with ⟨hk, hj⟩
     set hf := Fintype.piFinset (fun _ : Fin t => A) ×ˢ
      Fintype.piFinset (fun _ : Fin (2 * t) => (univ : Finset (Fin t)))
     have h1 : hf.card ≤ (t + 1) ^ (2 * t) * A.card ^ t := by
      simp only [hf, card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
     have h4 : S ⊆ Finset.image (fun p : (Fin t → ℕ) × (Fin (2 * t) → Fin t) =>
      fun u => p.1 (p.2 u)) hf := by
      intro α hα; set Im := Finset.image α Finset.univ; have h3 : Im.card ≤ t := h5 α hα
      have h0 : Im ⊆ A := by
       intro a ha; rcases mem_image.mp ha with ⟨u, _, rfl⟩
       exact (Fintype.mem_piFinset.mp (mfp hα).1) u
      have he : ∃ β : Fin t → ℕ, (∀ i, β i ∈ A) ∧ ∀ a ∈ Im, ∃ i, β i = a := by
       set l := Im.toList; have h9 : l.length ≤ t := by simpa [l] using h3
       refine ⟨fun i => if hi : i.1 < l.length then l[i.1] else hk, fun i => ?_, fun a ha => ?_⟩
       · dsimp only; split_ifs with hi
         · exact h0 (Im.mem_toList.mp (List.getElem_mem hi))
         · exact hj
       · rcases List.mem_iff_getElem.mp (Im.mem_toList.mpr ha) with ⟨hn, hh, rfl⟩
         have hnl : hn < l.length := hh
         exact ⟨⟨hn, lt_of_lt_of_le hnl h9⟩, by simp only [dif_pos hnl]; rfl⟩
      rcases he with ⟨β, hβA, hβcov⟩
      have hh : ∀ u : Fin (2 * t), ∃ i : Fin t, β i = α u :=
       fun u => hβcov (α u) (Finset.mem_image_of_mem α (Finset.mem_univ u))
      choose γ hγ using hh
      refine mem_image.mpr ⟨(β, γ), mem_product.mpr
       ⟨Fintype.mem_piFinset.mpr fun i => hβA i,
        Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _⟩, funext hγ⟩
     exact (card_le_card h4).trans (card_image_le.trans h1)
   · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
     have hp : 2 * t ≠ 0 := by omega
     have hg : Fintype.piFinset (fun _ : Fin (2 * t) => (∅ : Finset ℕ)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro α hα
      exact Finset.notMem_empty _ ((Fintype.mem_piFinset.mp hα) ⟨0, by omega⟩)
     simp [z4, hg]
private lemma ychR (t : ℕ) (A : Finset ℕ) :
 let S := (Fintype.piFinset (fun _ : Fin (2 * t + 2) => A)).filter (fun α => z6 A α = ∅)
 (S.filter (fun α => ((univ.filter (fun u : Fin (2 * t + 1) =>
  α u.castSucc = α (Fin.last (2 * t + 1)))).card) = 1)).card =
  ∑ a ∈ A, (2 * t + 1) * z4 (A.erase a) (2 * t) := by
 intro S; set hO := S.filter (fun α => ((univ.filter (fun u : Fin (2 * t + 1) =>
  α u.castSucc = α (Fin.last (2 * t + 1)))).card) = 1)
 have hn : ∀ α ∈ hO, α (Fin.last (2 * t + 1)) ∈ A := fun α hα =>
  (Fintype.mem_piFinset.mp (mfp (mfp hα).1).1) _
 rw [card_eq_sum_card_fiberwise hn]; refine scg rfl fun a ha => ?_
 set er := (univ : Finset (Fin (2 * t + 1))) ×ˢ
  ((Fintype.piFinset (fun _ : Fin (2 * t) => A.erase a)).filter (fun β => z6 (A.erase a) β = ∅))
 have hg : er.card = (2 * t + 1) * z4 (A.erase a) (2 * t) := by simp [er, z4]
 rw [← hg]; symm
 let build : (Fin (2 * t + 1)) × (Fin (2 * t) → ℕ) → (Fin (2 * t + 2) → ℕ) :=
  fun p => Fin.snoc (p.1.insertNth a p.2) a
 refine card_bij (fun p _ => build p) ?_ ?_ ?_
 · intro ⟨hC, β⟩ hp
   rcases mpp hp with ⟨_, hβf⟩; rcases mfp hβf with ⟨hbp, hbe⟩
   have hβA : ∀ v : Fin (2 * t), β v ∈ A.erase a := Fintype.mem_piFinset.mp hbp
   have hK : build (hC, β) (Fin.last (2 * t + 1)) = a := by simp [build]
   have hN : ∀ u : Fin (2 * t + 1),
    build (hC, β) u.castSucc = hC.insertNth (α := fun _ => ℕ) a β u := fun u => by simp [build]
   have hh : univ.filter (fun u : Fin (2 * t + 1) =>
    build (hC, β) u.castSucc = a) = {hC} := by
    ext u; simp only [mem_filter, Finset.mem_univ, true_and, mem_singleton, hN]
    by_cases hu : u = hC
    · subst hu; simp
    · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hu
      simp only [Fin.insertNth_apply_succAbove, hu, iff_false]; exact Finset.ne_of_mem_erase (hβA v)
   have eb : build (hC, β) ∈ Fintype.piFinset (fun _ : Fin (2 * t + 2) => A) := by
    refine Fintype.mem_piFinset.mpr fun w => ?_
    refine Fin.lastCases (by rw [hK]; exact ha) (fun u => ?_) w
    rw [hN]; refine hC.succAboveCases (by simpa using ha) (fun v => ?_) u
    simpa using mem_of_mem_erase (hβA v)
   have hS : z6 A (build (hC, β)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb; rcases mfp hb with ⟨ek, hP⟩
    have ex : (univ.filter (fun w : Fin (2 * t + 2) => build (hC, β) w = b)).card = if b = a then 2
     else (univ.filter (fun v : Fin (2 * t) => β v = b)).card := by
     have eh : (univ.filter (fun w : Fin (2 * t + 2) => build (hC, β) w = b)).card =
      (if a = b then 1 else 0) + (univ.filter
       (fun u : Fin (2 * t + 1) => hC.insertNth (α := fun _ => ℕ) a β u = b)).card := by
      rw [card_filter, Fin.sum_univ_castSucc, hK, add_comm, card_filter]; simp only [hN]
     rw [eh]; have hy : (univ.filter
      (fun u : Fin (2 * t + 1) => hC.insertNth (α := fun _ => ℕ) a β u = b)).card =
      (if a = b then 1 else 0) + (univ.filter (fun v : Fin (2 * t) => β v = b)).card := by
      rw [card_filter, Fin.sum_univ_succAbove _ hC, card_filter]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
     rw [hy]
     by_cases hU : b = a
     · subst hU
       have h0 : univ.filter (fun v : Fin (2 * t) => β v = b) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv; exact Finset.ne_of_mem_erase (hβA v) (mfp hv).2
       simp [h0]
     · simp [hU, Ne.symm hU]
    rw [ex] at hP
    by_cases hU : b = a
    · subst hU; simp only [↓reduceIte] at hP; exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hP
    · rw [if_neg hU] at hP
      have : b ∈ z6 (A.erase a) β := mfm ⟨Finset.mem_erase.mpr ⟨hU, ek⟩, hP⟩
      simp [hbe] at this
   exact mfm ⟨mfm
    ⟨mfm ⟨eb, hS⟩, by rw [hK, hh, card_singleton]⟩,
    hK⟩
 · rintro ⟨hM, e6⟩ hp₁ ⟨e2, e4⟩ hp₂ heq
   have hβ1 : ∀ v, e6 v ≠ a := fun v => Finset.ne_of_mem_erase
    (Fintype.mem_piFinset.mp (mfp (mpp hp₁).2).1 v)
   have hβ2 : ∀ v, e4 v ≠ a := fun v => Finset.ne_of_mem_erase
    (Fintype.mem_piFinset.mp (mfp (mpp hp₂).2).1 v)
   have hN : ∀ u : Fin (2 * t + 1),
    hM.insertNth (α := fun _ => ℕ) a e6 u = e2.insertNth (α := fun _ => ℕ) a e4 u :=
    fun u => by simpa [build] using congr_fun heq u.castSucc
   have hu : hM = e2 := by
    by_contra hne
    obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hne
    have := hN hM; rw [Fin.insertNth_apply_same, ← hv, Fin.insertNth_apply_succAbove] at this
    exact hβ2 v this.symm
   subst hu; refine Prod.ext rfl (funext fun v => ?_)
   simpa using hN (hM.succAbove v)
 · intro α hα
   rcases mfp hα with ⟨hS₁α, hK⟩; rcases mfp hS₁α with ⟨hsa, e0⟩
   rcases mfp hsa with ⟨eb, hS⟩; rw [hK] at e0; rcases card_eq_one.mp e0 with ⟨hC, e5⟩
   let β : Fin (2 * t) → ℕ := fun v => α (hC.succAbove v).castSucc
   have hZ : α hC.castSucc = a := by
    have hm : hC ∈ univ.filter (fun u : Fin (2 * t + 1) => α u.castSucc = a) := by
     rw [e5]; exact Finset.mem_singleton_self hC
    exact (mfp hm).2
   have hβne : ∀ v : Fin (2 * t), β v ≠ a := fun v hU => by
    have e1 : hC.succAbove v ∈ ({hC} : Finset _) := e5 ▸ mfm
     ⟨Finset.mem_univ _, hU⟩
    exact hC.succAbove_ne v (mem_singleton.mp e1)
   have hbp : β ∈ Fintype.piFinset (fun _ : Fin (2 * t) => A.erase a) :=
    Fintype.mem_piFinset.mpr fun v =>
     Finset.mem_erase.mpr ⟨hβne v, (Fintype.mem_piFinset.mp eb) _⟩
   have hi : build (hC, β) = α := by
    funext w; refine Fin.lastCases (by simp [build, hK]) (fun u => ?_) w
    simp only [build, Fin.snoc_castSucc]
    refine hC.succAboveCases (by simp [hZ]) (fun v => by simp [β]) u
   have hbe : z6 (A.erase a) β = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb
    rcases mfp hb with ⟨em, hP⟩; have hU : b ≠ a := Finset.ne_of_mem_erase em
    have hz : (univ.filter (fun w : Fin (2 * t + 2) => α w = b)).card =
     (univ.filter (fun v : Fin (2 * t) => β v = b)).card := by
     rw [card_filter, Fin.sum_univ_castSucc, hK, if_neg (Ne.symm hU),
      add_zero, Fin.sum_univ_succAbove _ hC, hZ, if_neg (Ne.symm hU), zero_add,
      ← card_filter]
    have : b ∈ z6 A α := mfm
     ⟨mem_of_mem_erase em, hz.symm ▸ hP⟩
    simp [hS] at this
   exact ⟨(hC, β), mem_product.mpr
    ⟨Finset.mem_univ _, mfm ⟨hbp, hbe⟩⟩, hi⟩
private lemma ychT (t : ℕ) (A : Finset ℕ) :
 let S := (Fintype.piFinset (fun _ : Fin (2 * t + 2) => A)).filter (fun α => z6 A α = ∅)
 (S.filter (fun α => ¬ ((univ.filter (fun u : Fin (2 * t + 1) =>
  α u.castSucc = α (Fin.last (2 * t + 1)))).card) = 1)).card ≤
  if t = 0 then 0 else A.card * ((2 * t + 1) ^ 3 * ((t + 1) ^ (2 * t) * A.card ^ (t - 1))) := by
 intro S; set N := A.card; set hL := S.filter (fun α => ¬ ((univ.filter (fun u : Fin (2 * t + 1) =>
  α u.castSucc = α (Fin.last (2 * t + 1)))).card) = 1)
 rcases eq_or_ne t 0 with rfl | ht0
 · have hS : hL = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro α hα; rcases mfp hα with ⟨hsa, e9⟩
    have h0 : (univ.filter (fun u : Fin 1 => α u.castSucc = α (Fin.last 1))).card = 1 := by
     have hq : univ.filter (fun u : Fin 1 => α u.castSucc = α (Fin.last 1)) = Finset.univ := by
      ext u; fin_cases u; simp only [mem_filter, Finset.mem_univ, true_and, iff_true]
      by_contra hne
      have e1 : α (Fin.last 1) ∈ z6 A α := by
       refine mfm
        ⟨(Fintype.mem_piFinset.mp (mfp hsa).1) _, ?_⟩
       have hf : (univ.filter (fun w : Fin 2 => α w = α (Fin.last 1))).card = 1 := by
        rw [card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_one]
        have hJ : α 0 ≠ α 1 := hne; simp [Fin.last, hJ]
       rw [hf]; exact odd_one
      rw [(mfp hsa).2] at e1; simp at e1
     rw [hq]; simp
    exact e9 h0
   simp [hS]
 · rw [if_neg ht0]
   have h3 : ∀ a ∈ A, (hL.filter (fun α => α (Fin.last (2 * t + 1)) = a)).card ≤
    (2 * t + 1) ^ 3 * ((t + 1) ^ (2 * t) * N ^ (t - 1)) := by
    intro a _; set et := hL.filter (fun α => α (Fin.last (2 * t + 1)) = a)
    set m0 : ℕ := 2 * (t - 1); have h6 : (m0 + 1) + 1 = 2 * t := by dsimp only [m0]; omega
    let castF1 : Fin (2 * t) ≃ Fin ((m0 + 1) + 1) := finCongr h6.symm
    set T2 := (((univ : Finset (Fin (2 * t + 1))) ×ˢ
     (univ : Finset (Fin ((m0 + 1) + 1)))) ×ˢ
     (univ : Finset (Fin (m0 + 1)))) ×ˢ
     ((Fintype.piFinset (fun _ : Fin m0 => A)).filter (fun γ => z6 A γ = ∅))
    have h5 : T2.card ≤ (2 * t + 1) ^ 3 * ((t + 1) ^ (2 * t) * N ^ (t - 1)) := by
     have h1 := yX A (t - 1); simp only [T2, card_product, card_univ, Fintype.card_fin]
     change (((2 * t + 1) * ((m0 + 1) + 1)) * (m0 + 1)) * z4 A (2 * (t - 1)) ≤ _
     have hm3 : ((2 * t + 1) * ((m0 + 1) + 1)) * (m0 + 1) ≤ (2 * t + 1) ^ 3 := by
      rw [h6, show m0 + 1 = 2 * t - 1 by omega]; have h2a : 2 * t ≤ 2 * t + 1 := by omega
      have h2b : 2 * t - 1 ≤ 2 * t + 1 := by omega
      refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2a) h2b).trans_eq ?_
      ring
     refine Nat.mul_le_mul hm3 (h1.trans (Nat.mul_le_mul_right _ ?_))
     exact (Nat.pow_le_pow_left (by omega) _).trans (npr (Nat.succ_pos t) (by omega))
    let rebuild : ((Fin (2 * t + 1) × Fin ((m0 + 1) + 1)) × Fin (m0 + 1)) × (Fin m0 → ℕ) →
     (Fin (2 * t + 2) → ℕ) := fun p =>
     Fin.snoc (p.1.1.1.insertNth (α := fun _ => ℕ) a (fun w =>
      p.1.1.2.insertNth (α := fun _ => ℕ) a
       (p.1.2.insertNth (α := fun _ => ℕ) a p.2) (castF1 w))) a
    have hB : et ⊆ Finset.image rebuild T2 := by
     intro α hα; rcases mfp hα with ⟨hs2, hK⟩
     rcases mfp hs2 with ⟨hsa, e9⟩; rcases mfp hsa with ⟨eb, hS⟩; rw [hK] at e9
     set e7 := univ.filter (fun u : Fin (2 * t + 1) => α u.castSucc = a)
     have hQ : Odd e7.card := by
      have ea : ¬ Odd ((univ.filter (fun w : Fin (2 * t + 2) => α w = a)).card) := by
       intro ho; have : a ∈ z6 A α := mfm ⟨hK ▸ (Fintype.mem_piFinset.mp eb) _, ho⟩
       simp [hS] at this
      have eh : (univ.filter (fun w : Fin (2 * t + 2) => α w = a)).card = e7.card + 1 := by
       rw [card_filter, Fin.sum_univ_castSucc, hK, if_pos rfl, ← card_filter]
      rw [eh, Nat.not_odd_iff_even] at ea; rcases ea with ⟨c, hc⟩; exact ⟨c - 1, by omega⟩
     have h7 : 3 ≤ e7.card := by rcases hQ with ⟨c, hc⟩; omega
     obtain ⟨hM, eg⟩ := card_pos.mp (show 0 < e7.card by omega)
     have hY : α hM.castSucc = a := (mfp eg).2
     let β : Fin ((m0 + 1) + 1) → ℕ := fun w => α (hM.succAbove (castF1.symm w)).castSucc
     set e8 := univ.filter (fun w : Fin ((m0 + 1) + 1) => β w = a)
     have he8 : e7.card = 1 + e8.card := by
      rw [card_filter, Fin.sum_univ_succAbove _ hM, hY, if_pos rfl]
      congr 1; rw [card_filter]
      exact Fintype.sum_equiv castF1 _ _ fun v => by simp [β]
     have h8c : 2 ≤ e8.card := by omega
     obtain ⟨v₁', ev1⟩ := card_pos.mp (show 0 < e8.card by omega)
     obtain ⟨w₂, ew2, hne2⟩ := Finset.exists_mem_ne h8c v₁'
     obtain ⟨v₂', rfl⟩ := Fin.exists_succAbove_eq hne2; have hX : β v₁' = a := (mfp ev1).2
     let β2 : Fin (m0 + 1) → ℕ := fun y => β (v₁'.succAbove y)
     have hX2 : β2 v₂' = a := (mfp ew2).2
     let γ : Fin m0 → ℕ := fun z => β2 (v₂'.succAbove z)
     have hγpi : γ ∈ Fintype.piFinset (fun _ : Fin m0 => A) :=
      Fintype.mem_piFinset.mpr fun _ => (Fintype.mem_piFinset.mp eb) _
     have hγemp : z6 A γ = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro b hb; rcases mfp hb with ⟨ek, hP⟩
      have hr : (univ.filter (fun w : Fin (2 * t + 2) => α w = b)).card = (if a = b then 4 else 0) +
        (univ.filter (fun z : Fin m0 => γ z = b)).card := by
       rw [card_filter, Fin.sum_univ_castSucc, hK, Fin.sum_univ_succAbove _ hM, hY]; have hβsum :
        (∑ v : Fin (2 * t), if α (hM.succAbove v).castSucc = b then 1 else 0) =
        ∑ w : Fin ((m0 + 1) + 1), if β w = b then 1 else 0 :=
        Fintype.sum_equiv castF1 _ _ fun v => by simp [β]
       rw [hβsum, Fin.sum_univ_succAbove _ v₁', hX]
       change (if a = b then 1 else 0) +
        ((if a = b then 1 else 0) + ∑ y : Fin (m0 + 1), if β2 y = b then 1 else 0) +
        (if a = b then 1 else 0) = _
       rw [Fin.sum_univ_succAbove _ v₂', hX2, card_filter]
       dsimp only [γ]; split_ifs <;> omega
      have ea : ¬ Odd ((univ.filter (fun w : Fin (2 * t + 2) => α w = b)).card) :=
       fun ho => by have : b ∈ z6 A α := mfm ⟨ek, ho⟩; simp [hS] at this
      rw [hr] at ea; rcases hP with ⟨d, hd⟩
      by_cases hab : a = b
      · rw [if_pos hab] at ea; exact ea ⟨d + 2, by omega⟩
      · rw [if_neg hab] at ea; exact ea ⟨d, by omega⟩
     refine mem_image.mpr ⟨(((hM, v₁'), v₂'), γ), mem_product.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Finset.mem_univ _⟩,
      mfm ⟨hγpi, hγemp⟩⟩, ?_⟩
     funext w; refine Fin.lastCases (by simp [rebuild, hK]) (fun u => ?_) w
     simp only [rebuild, Fin.snoc_castSucc]; refine hM.succAboveCases (by simp [hY]) (fun v => ?_) u
     simp only [Fin.insertNth_apply_succAbove]
     have hβv : α (hM.succAbove v).castSucc = β (castF1 v) := by simp [β]
     rw [hβv]
     refine v₁'.succAboveCases (by simp [hX]) (fun y => ?_) (castF1 v)
     simp only [Fin.insertNth_apply_succAbove]
     exact v₂'.succAboveCases (by simp [hX2, β2]) (fun z => by simp [γ, β2]) y
    exact (card_le_card hB).trans (card_image_le.trans h5)
   rw [card_eq_sum_card_fiberwise (fun α hα =>
    (Fintype.mem_piFinset.mp (mfp (mfp hα).1).1) (Fin.last (2 * t + 1)))]
   exact (sls h3).trans_eq (by simp [N])
private lemma ych4 (t N : ℕ) (eB : 2 ≤ N) :
 |(N : ℝ) ^ t - ((N - 1 : ℕ) : ℝ) ^ t| ≤ (2 : ℝ) ^ t * (N : ℝ) ^ (t - 1) := by
 rcases eq_or_ne t 0 with rfl | ht0
 · simp
 · have ey : ((N - 1 : ℕ) : ℝ) ^ t ≤ (N : ℝ) ^ t :=
    ppl (ncn _) (Nat.cast_le.mpr (Nat.sub_le N 1)) t
   rw [aon (sub_nonneg.mpr ey)]
   have hN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
   have hD : (N : ℝ) ^ t = ∑ j ∈ range (t + 1), (Nat.choose t j : ℝ) * ((N - 1 : ℕ) : ℝ) ^ j := by
    have := add_pow ((N - 1 : ℕ) : ℝ) (1 : ℝ) t
    have hE : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by rw [hN, sub_add_cancel]
    rw [hE] at this
    rw [this]; exact scg rfl fun j _ => by ring
   rw [hD, sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, add_sub_cancel_right]
   have h8 : ∑ j ∈ range t, (Nat.choose t j : ℝ) ≤ (2 : ℝ) ^ t := by
    have h2 : ∑ j ∈ range (t + 1), (Nat.choose t j : ℝ) = (2 : ℝ) ^ t := by
     exact_mod_cast Nat.sum_range_choose t
    rw [← h2, sum_range_succ]; linarith [ncn (t.choose t)]
   refine (show _ ≤ ∑ j ∈ range t, (Nat.choose t j : ℝ) * (N : ℝ) ^ (t - 1) by
    refine sls fun j hj => mll ?_ (ncn _)
    have hk : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact (ppl (ncn _) (Nat.cast_le.mpr (Nat.sub_le N 1)) j).trans
     (ppr hk (by have := mrp hj; omega))).trans ?_
   refine ((sum_mul _ _ _).symm).trans_le ?_
   exact mlr h8 (by positivity)
private lemma yc :
 ∀ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℕ, 1 ≤ A.card →
  |(z4 A (2 * t) : ℝ) - (gM (2 * t) : ℝ) * (A.card : ℝ) ^ t| ≤ C * (A.card : ℝ) ^ (t - 1)
 | 0 => ⟨0, le_rfl, fun A _ => by simp [z4, z6, stdGaussianMoment]⟩
 | t + 1 => by
  rcases yc t with ⟨C₀, e3, ih⟩
  set hV : ℝ := ((2 * t + 1 : ℕ) : ℝ) * (C₀ + (gM (2 * t) : ℝ) * (2 : ℝ) ^ t +
   ((2 * t + 1 : ℕ) : ℝ) ^ 2 * ((t + 1 : ℕ) : ℝ) ^ (2 * t))
  refine ⟨hV, by positivity, fun A hA => ?_⟩
  set N := A.card; have el : gM (2 * (t + 1)) = (2 * t + 1) * gM (2 * t) := rfl
  by_cases eo : N = 1
  · rcases card_eq_one.mp eo with ⟨hW, ee⟩
    have h9 : N = 1 := eo; rw [ee]
    have ev : z4 {hW} (2 * (t + 1)) = 1 := by
     unfold z4; have hl : Finset.filter (fun α : Fin (2 * (t + 1)) → ℕ => z6 {hW} α = ∅)
      (Fintype.piFinset (fun _ : Fin (2 * (t + 1)) => ({hW} : Finset ℕ))) = {fun _ => hW} := by
      ext α; rw [mem_filter, Fintype.mem_piFinset, mem_singleton]; constructor
      · rintro ⟨h, _⟩; funext u; exact mem_singleton.mp (h u)
      · rintro rfl; refine ⟨fun _ => Finset.mem_singleton_self hW, ?_⟩
        unfold z6; rw [filter_eq_empty_iff]; intro a _; rw [Nat.not_odd_iff_even]
        simp only [Finset.filter_const]; split_ifs <;> simp
     rw [hl, card_singleton]
    rw [ev, h9, Nat.cast_one, one_pow, one_pow, mul_one, mul_one, el]
    rcases eq_or_ne t 0 with rfl | ht0
    · change |(1 : ℝ) - (1 : ℕ)| ≤ hV; rw [Nat.cast_one, sub_self, abs_zero]
      dsimp only [hV]; positivity
    · have hH : (1 : ℝ) ≤ (gM (2 * t) : ℝ) := by
       have hx : ∀ k : ℕ, 1 ≤ gM (2 * k) := fun k => by
        induction k with
        | zero => simp [stdGaussianMoment]
        | succ k ihk =>
         simp only [Nat.mul_succ, gM, stdGaussianMoment]
         exact ihk.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
       exact_mod_cast hx t
      have ew : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ one_le_two; push_cast
      have ez : (1 : ℝ) ≤ (2 * (t : ℝ) + 1) * (gM (2 * t) : ℝ) :=
       one_le_mul_of_one_le_of_one_le (by linarith [ncn t]) hH
      rw [abs_of_nonpos (by linarith)]
      have eC : (0 : ℝ) ≤ hV - (2 * (t : ℝ) + 1) * (gM (2 * t) : ℝ) := by
       have hg2 : (gM (2 * t) : ℝ) ≤ (gM (2 * t) : ℝ) * (2 : ℝ) ^ t :=
        le_mul_of_one_le_right (ncn _) ew
       have htm : (0 : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ) ^ 2 * ((t + 1 : ℕ) : ℝ) ^ (2 * t) := by
        positivity
       rw [show hV - (2 * (t : ℝ) + 1) * (gM (2 * t) : ℝ) = ((2 * t + 1 : ℕ) : ℝ) *
        (C₀ + ((gM (2 * t) : ℝ) * (2 : ℝ) ^ t - (gM (2 * t) : ℝ)) +
         ((2 * t + 1 : ℕ) : ℝ) ^ 2 * ((t + 1 : ℕ) : ℝ) ^ (2 * t)) by
        dsimp only [hV]; push_cast; ring]
       exact mul_nonneg (ncn _) (by linarith only [e3, hg2, htm])
      linarith
  · have eB : 2 ≤ N := by omega
    set S := (Fintype.piFinset (fun _ : Fin (2 * t + 2) => A)).filter
     (fun α => z6 A α = ∅)
    set hO := S.filter (fun α => ((univ.filter (fun u : Fin (2 * t + 1) =>
     α u.castSucc = α (Fin.last (2 * t + 1)))).card) = 1)
    set hL := S.filter (fun α => ¬ ((univ.filter (fun u : Fin (2 * t + 1) =>
     α u.castSucc = α (Fin.last (2 * t + 1)))).card) = 1)
    have he : z4 A (2 * (t + 1)) = hO.card + hL.card := by
     change S.card = hO.card + hL.card; exact (card_filter_add_card_filter_not _).symm
    have hR : hO.card = ∑ a ∈ A, (2 * t + 1) * z4 (A.erase a) (2 * t) := ychR t A
    have hT : hL.card ≤ if t = 0 then 0 else
     N * ((2 * t + 1) ^ 3 * ((t + 1) ^ (2 * t) * N ^ (t - 1))) := ychT t A
    have h4 := ych4 t N eB
    have e8 : |(hO.card : ℝ) - (gM (2 * (t + 1)) : ℝ) * (N : ℝ) ^ (t + 1)| ≤
     ((2 * t + 1 : ℕ) : ℝ) * (C₀ + (gM (2 * t) : ℝ) * (2 : ℝ) ^ t) * (N : ℝ) ^ t := by
     rcases eq_or_ne t 0 with rfl | ht0
     · have es : ∀ B : Finset ℕ, z4 B 0 = 1 := fun B => by
        unfold z4 z6
        have : Finset.filter (fun α : Fin 0 → ℕ =>
         Finset.filter (fun a => Odd (univ.filter (fun u : Fin 0 => α u = a)).card)
          B = ∅) (Fintype.piFinset (fun _ : Fin 0 => B)) =
         Fintype.piFinset (fun _ : Fin 0 => B) := by
         rw [Finset.filter_true_of_mem]; intro _ _; simp
        rw [this, Fintype.card_piFinset]; simp
       simp only [hR, es, Nat.mul_zero, zero_add, one_mul, sum_const, smul_eq_mul,
        mul_one, show gM (2 * (0 + 1)) = 1 by rfl, Nat.cast_one, pow_one,
        pow_zero, sub_self, abs_zero, show A.card = N from rfl]
       positivity
     · have ht : ∀ a ∈ A,
        |(z4 (A.erase a) (2 * t) : ℝ) - (gM (2 * t) : ℝ) * (N : ℝ) ^ t| ≤
         (C₀ + (gM (2 * t) : ℝ) * (2 : ℝ) ^ t) * (N : ℝ) ^ (t - 1) := by
        intro a ha; have eu : (A.erase a).card = N - 1 := card_erase_of_mem ha
        have h1 := ih (A.erase a) (by omega); rw [eu] at h1
        have eA : |(z4 (A.erase a) (2 * t) : ℝ) - (gM (2 * t) : ℝ) * ((N - 1 : ℕ) : ℝ) ^ t| ≤
         C₀ * (N : ℝ) ^ (t - 1) :=
         h1.trans (mll (ppl (ncn _) (Nat.cast_le.mpr (Nat.sub_le N 1)) _) e3)
        have h2 : |(gM (2 * t) : ℝ) * ((N - 1 : ℕ) : ℝ) ^ t - (gM (2 * t) : ℝ) * (N : ℝ) ^ t| ≤
         (gM (2 * t) : ℝ) * ((2 : ℝ) ^ t * (N : ℝ) ^ (t - 1)) := by
         rw [← mul_sub, abs_mul, aon (ncn _), abs_sub_comm]; exact mll h4 (ncn _)
        have en := abs_add_le
         ((z4 (A.erase a) (2 * t) : ℝ) - (gM (2 * t) : ℝ) * ((N - 1 : ℕ) : ℝ) ^ t)
         ((gM (2 * t) : ℝ) * ((N - 1 : ℕ) : ℝ) ^ t - (gM (2 * t) : ℝ) * (N : ℝ) ^ t)
        rw [sub_add_sub_cancel] at en; linarith
       have hF : (hO.card : ℝ) - (gM (2 * (t + 1)) : ℝ) * (N : ℝ) ^ (t + 1) =
        ((2 * t + 1 : ℕ) : ℝ) * ∑ a ∈ A, ((z4 (A.erase a) (2 * t) : ℝ) -
         (gM (2 * t) : ℝ) * (N : ℝ) ^ t) := by
        rw [hR, el, sum_sub_distrib, sum_const, nsmul_eq_mul,
         Nat.cast_sum]; push_cast [N]; rw [← mul_sum, pow_succ]; ring
       rw [hF, abs_mul, aon (ncn _)]
       calc
        ((2 * t + 1 : ℕ) : ℝ) * |∑ a ∈ A, _| ≤ ((2 * t + 1 : ℕ) : ℝ) * ∑ _a ∈ A,
         (C₀ + (gM (2 * t) : ℝ) * (2 : ℝ) ^ t) * (N : ℝ) ^ (t - 1) := mll
          ((abs_sum_le_sum_abs _ _).trans (sls ht))
          (ncn _)
        _ ≤ ((2 * t + 1 : ℕ) : ℝ) * (C₀ + (gM (2 * t) : ℝ) * (2 : ℝ) ^ t) * (N : ℝ) ^ t := by
         rw [sum_const, nsmul_eq_mul]
         change ((2 * t + 1 : ℕ) : ℝ) * ((N : ℝ) *
          ((C₀ + (gM (2 * t) : ℝ) * (2 : ℝ) ^ t) * (N : ℝ) ^ (t - 1))) ≤ _
         have ej : (N : ℝ) * (N : ℝ) ^ (t - 1) = (N : ℝ) ^ t := by
          (conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]); ring
         apply le_of_eq
         calc
           _ = ((2 * t + 1 : ℕ) : ℝ) * (C₀ + (gM (2 * t) : ℝ) * (2 : ℝ) ^ t) *
            ((N : ℝ) * (N : ℝ) ^ (t - 1)) := by ring
           _ = _ := by rw [ej]
    have ei : (hL.card : ℝ) ≤
     ((2 * t + 1 : ℕ) : ℝ) ^ 3 * ((t + 1 : ℕ) : ℝ) ^ (2 * t) * (N : ℝ) ^ t := by
     rcases eq_or_ne t 0 with rfl | ht0
     · rw [if_pos rfl] at hT
       have h0 : hL.card = 0 := Nat.eq_zero_of_le_zero hT; rw [h0, Nat.cast_zero]; positivity
     · rw [if_neg ht0] at hT
       have hc : (hL.card : ℝ) ≤
        (N : ℝ) * (((2 * t + 1 : ℕ) : ℝ) ^ 3 * (((t + 1 : ℕ) : ℝ) ^ (2 * t) *
         (N : ℝ) ^ (t - 1))) := by exact_mod_cast hT
       refine hc.trans (le_of_eq ?_)
       have ej : (N : ℝ) * (N : ℝ) ^ (t - 1) = (N : ℝ) ^ t := by
        (conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]); ring
       rw [← ej]; ring
    rw [he, Nat.cast_add, Nat.add_sub_cancel]
    have en : |(hO.card : ℝ) + (hL.card : ℝ) - (gM (2 * (t + 1)) : ℝ) * (N : ℝ) ^ (t + 1)| ≤
     |(hO.card : ℝ) - (gM (2 * (t + 1)) : ℝ) * (N : ℝ) ^ (t + 1)| + (hL.card : ℝ) := by
     rw [show (hO.card : ℝ) + (hL.card : ℝ) - (gM (2 * (t + 1)) : ℝ) * (N : ℝ) ^ (t + 1) =
      ((hO.card : ℝ) - (stdGaussianMoment (2 * (t + 1)) : ℝ) * (N : ℝ) ^ (t + 1)) +
       (hL.card : ℝ) by ring]
     exact (abs_add_le _ _).trans_eq (by rw [aon (ncn _)])
    have hG : hV * (N : ℝ) ^ t = ((2 * t + 1 : ℕ) : ℝ) * (C₀ + (gM (2 * t) : ℝ) * (2 : ℝ) ^ t) *
      (N : ℝ) ^ t + ((2 * t + 1 : ℕ) : ℝ) ^ 3 * ((t + 1 : ℕ) : ℝ) ^ (2 * t) * (N : ℝ) ^ t := by
     dsimp only [hV]; ring
    linarith
private lemma y6 (q : ℕ) :
 ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Finset ℕ, 1 ≤ A.card →
  |(z4 A q : ℝ) / (√(A.card : ℝ)) ^ q - (gM q : ℝ)| ≤ C / (A.card : ℝ) := by
 rcases Nat.even_or_odd q with ⟨t, rfl⟩ | hodd
 · rw [← two_mul]
   rcases eq_or_ne t 0 with rfl | ht0
   · exact ⟨0, le_rfl, fun A _ => by simp [z4, z6, stdGaussianMoment]⟩
   · rcases yc t with ⟨C₀, h1, h5⟩
     refine ⟨C₀, h1, fun A hA => ?_⟩
     have h0 : (0 : ℝ) < (A.card : ℝ) := ncp (by omega)
     have h4 : √(A.card : ℝ) ^ (2 * t) = (A.card : ℝ) ^ t := by rw [pow_mul, sq_sqrt h0.le]
     have h6 : (A.card : ℝ) ^ (t - 1) / (A.card : ℝ) ^ t = (A.card : ℝ)⁻¹ := by
      conv_lhs => arg 2; rw [show t = (t - 1) + 1 by omega, pow_succ]
      field_simp [h0.ne']
     have h3 : (z4 A (2 * t) : ℝ) / (A.card : ℝ) ^ t - (gM (2 * t) : ℝ) =
      ((z4 A (2 * t) : ℝ) - (gM (2 * t) : ℝ) * (A.card : ℝ) ^ t) /
       (A.card : ℝ) ^ t := by field_simp [h0.ne']
     rw [h4, h3, abs_div, aop (pow_pos h0 t)]; exact (dlr (h5 A hA) (pow_nonneg h0.le t)).trans_eq
      (by rw [mul_div_assoc, h6, div_eq_mul_inv])
 · have h2 : ∀ k : ℕ, gM (2 * k + 1) = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ihk => simp [Nat.mul_succ, stdGaussianMoment, ihk]
   refine ⟨0, le_rfl, fun A _ => ?_⟩
   rw [wW A hodd]; rcases hodd with ⟨k, rfl⟩; simp [h2 k]
private lemma zLed (d : ℕ) :
 ∃ Cl : ℝ, 1 ≤ Cl ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ d ≤ Cl * (2 : ℝ) ^ n := by
 have hp : ∀ n : ℕ, 2 * d ≤ n → ((n + 2 : ℕ) : ℝ) ^ d ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ d := by
  intro n hn; rcases eq_or_ne d 0 with hd0 | hd0
  · rw [hd0]; norm_num
  · have h1 : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ rexp ((d : ℝ)⁻¹ * (1 / 2 : ℝ)) := by
     have eP : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := ncp (Nat.succ_pos n)
     have hM : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (d : ℝ)⁻¹ * (1 / 2 : ℝ) := by
      rw [one_div, one_div, ← mul_inv, mul_comm (d : ℝ)]
      exact iva (mul_pos two_pos (ncp (Nat.pos_of_ne_zero hd0)))
       (by exact_mod_cast (show 2 * d ≤ n + 1 by omega))
     refine (show _ = 1 + 1 / ((n + 1 : ℕ) : ℝ) by
      rw [show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring, add_div,
         div_self (ncp (Nat.succ_pos n)).ne']).trans_le ?_
     refine (show _ ≤ 1 + (d : ℝ)⁻¹ * (1 / 2 : ℝ) by linarith).trans ?_
     linarith [add_one_le_exp ((d : ℝ)⁻¹ * (1 / 2 : ℝ))]
    have h2 : (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ d ≤ 2 := by
     refine (ppl (dvn (ncn _) (ncn _)) h1 d).trans ?_
     refine (show _ = rexp (1 / 2 : ℝ) by
      rw [← exp_nat_mul]; congr 1
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd0), one_mul]).trans_le ?_
     have eI := add_one_le_exp (-(1 / 2 : ℝ)); rw [exp_neg] at eI
     have hle : (2 : ℝ)⁻¹ ≤ (rexp (1 / 2))⁻¹ := by linarith only [eI]
     exact (inv_le_inv₀ (by norm_num) (exp_pos _)).mp hle
    rw [div_pow, div_le_iff₀ (pow_pos (ncp (Nat.succ_pos n)) d)] at h2; exact h2
 set e5 : Finset ℝ := insert 1 (Finset.image
  (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ n) (range (2 * d + 1)))
 refine ⟨e5.max' (insert_nonempty _ _), le_max' e5 1 (mem_insert_self _ _), fun n => ?_⟩
 induction n with
 | zero =>
  simpa using le_max' e5 _ (mem_insert_of_mem (mem_image.mpr ⟨0, mrm (by omega), by simp⟩))
 | succ n ih =>
  by_cases eJ : n + 1 < 2 * d + 1
  · have hm := le_max' e5 _ (mem_insert_of_mem (mem_image.mpr ⟨n + 1, mrm eJ, rfl⟩))
    exact (div_le_iff₀ (by positivity)).mp hm
  · calc ((n + 1 + 1 : ℕ) : ℝ) ^ d ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ d := hp n (by omega)
     _ ≤ 2 * (e5.max' _ * (2 : ℝ) ^ n) := mll ih zero_le_two
     _ = e5.max' _ * (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
private lemma zLhB (p q m g K P r : ℕ) (hr : 1 ≤ r) (hg : 3 * r + K + 2 ≤ g)
 (hm : 2 * g ≤ m) (hP : P < 2 ^ K) :
 |((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m),
  (∑ i ∈ fO g m, zl i k) ^ p * (∑ j ∈ y2 m g, zl j ((P * 2 ^ m + k) ^ 2)) ^ q) -
  (z4 (fO g m) p : ℝ) * (z4 (y2 m g) q : ℝ)| ≤
  ((fO g m).card : ℝ) ^ p * ((y2 m g).card : ℝ) ^ q * (97 * ((p + q : ℕ) : ℝ) * ((2 : ℝ) ^ r)⁻¹ +
   (2 + 2 * ((2 * r + 1 : ℕ) : ℝ)) ^ (p + q) *
    (4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (g / 2))⁻¹)) := by
 set hR := fO g m; set hA := y2 m g
 set e6 := Fintype.piFinset (fun _ : Fin p => hR); set e7 := Fintype.piFinset (fun _ : Fin q => hA)
 have h7 : ∀ (k : ℕ), (∑ i ∈ hR, zl i k) ^ p * (∑ j ∈ hA, zl j ((P * 2 ^ m + k) ^ 2)) ^ q =
  ∑ ab ∈ e6 ×ˢ e7, (∏ i ∈ z6 hR ab.1, zl i k) *
   ∏ j ∈ z6 hA ab.2, zl j ((P * 2 ^ m + k) ^ 2) := fun k => by
  have e1 : (∑ i ∈ hR, zl i k) ^ p = ∑ α ∈ e6, ∏ i ∈ z6 hR α, zl i k := by
   have hp1 : (∏ _u : Fin p, ∑ i ∈ hR, zl i k) = (∑ i ∈ hR, zl i k) ^ p := by
    rw [prod_const, card_univ, Fintype.card_fin]
   rw [← hp1, prod_univ_sum]; exact sum_congr rfl fun α hα => yk hR α (Fintype.mem_piFinset.mp hα) k
  have e2 : (∑ j ∈ hA, zl j ((P * 2 ^ m + k) ^ 2)) ^ q =
   ∑ β ∈ e7, ∏ j ∈ z6 hA β, zl j ((P * 2 ^ m + k) ^ 2) := by
   have hq1 : (∏ _v : Fin q, ∑ j ∈ hA, zl j ((P * 2 ^ m + k) ^ 2)) =
    (∑ j ∈ hA, zl j ((P * 2 ^ m + k) ^ 2)) ^ q := by
    rw [prod_const, card_univ, Fintype.card_fin]
   rw [← hq1, prod_univ_sum]; exact sum_congr rfl fun β hβ => yk hA β (Fintype.mem_piFinset.mp hβ) _
  rw [e1, e2, sum_product, sum_mul]; simp_rw [mul_sum]
 simp_rw [h7]; rw [sum_comm, mul_sum]
 set P0 : (Fin p → ℕ) × (Fin q → ℕ) → Prop := fun ab => z6 hR ab.1 = ∅ ∧ z6 hA ab.2 = ∅
 have hq : ∑ ab ∈ (e6 ×ˢ e7).filter P0, ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m),
  (∏ i ∈ z6 hR ab.1, zl i k) * ∏ j ∈ z6 hA ab.2, zl j ((P * 2 ^ m + k) ^ 2)) =
  (z4 hR p : ℝ) * (z4 hA q : ℝ) := by
  have h1 : ∀ ab ∈ (e6 ×ˢ e7).filter P0, ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m),
   (∏ i ∈ z6 hR ab.1, zl i k) * ∏ j ∈ z6 hA ab.2, zl j ((P * 2 ^ m + k) ^ 2)) = 1 := fun ab er => by
   rcases (mfp er).2 with ⟨e1, e2⟩
   simp only [e1, e2, prod_empty, mul_one, sum_const, card_range,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
   exact inv_mul_cancel₀ (p2p m).ne'
  have hC : (e6 ×ˢ e7).filter P0 = (e6.filter fun α => z6 hR α = ∅) ×ˢ
   (e7.filter fun β => z6 hA β = ∅) := by
   ext ⟨α, β⟩; simp [P0, and_left_comm, and_assoc]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, hC, card_product, Nat.cast_mul]; rfl
 rw [← sfn (e6 ×ˢ e7) P0, hq, add_sub_cancel_left]
 set et : ℝ := 97 * ((p + q : ℕ) : ℝ) * ((2 : ℝ) ^ r)⁻¹ +
  (2 + 2 * ((2 * r + 1 : ℕ) : ℝ)) ^ (p + q) * (4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (g / 2))⁻¹)
 have hD : ∀ ab ∈ (e6 ×ˢ e7).filter (fun ab => ¬ P0 ab),
  |((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), (∏ i ∈ z6 hR ab.1, zl i k) *
   ∏ j ∈ z6 hA ab.2, zl j ((P * 2 ^ m + k) ^ 2)| ≤ et := by
  intro ab er; rcases mfp er with ⟨eW, el⟩
  have eG : (z6 hR ab.1).Nonempty ∨ (z6 hA ab.2).Nonempty := by
   simp only [P0, not_and_or, ← nonempty_iff_ne_empty] at el; exact el
  have eQ : (z6 hR ab.1).card ≤ p := by
   have ei : z6 hR ab.1 ⊆ Finset.image ab.1 Finset.univ := fun a ha => by
    rcases (mfp ha).2 with ⟨c, hc⟩
    obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero (by rw [hc]; omega))
    exact mem_image.mpr ⟨u, Finset.mem_univ _, (mfp hu).2⟩
   exact (card_le_card ei).trans (card_image_le.trans (by simp))
  have eT : (z6 hA ab.2).card ≤ q := by
   have ei : z6 hA ab.2 ⊆ Finset.image ab.2 Finset.univ := fun a ha => by
    rcases (mfp ha).2 with ⟨c, hc⟩
    obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero (by rw [hc]; omega))
    exact mem_image.mpr ⟨u, Finset.mem_univ _, (mfp hu).2⟩
   exact (card_le_card ei).trans (card_image_le.trans (by simp))
  have hr := wV m g r K P hr hg hm hP
   (z6 hR ab.1) (z6 hA ab.2) (filter_subset _ _)
   (filter_subset _ _) eG
  refine hr.trans (add_le_add ?_ ?_)
  · exact mlr
     (mll (Nat.cast_le.mpr (by omega)) (by norm_num : (0 : ℝ) ≤ 97)) (p2i r)
  · exact mlr
     (ppr (by linarith [ncn (2 * r + 1)])
      (by omega)) (by positivity)
 have h6 : (((e6 ×ˢ e7).filter (fun ab => ¬ P0 ab)).card : ℝ) ≤
  (hR.card : ℝ) ^ p * (hA.card : ℝ) ^ q := by
  have : (e6 ×ˢ e7).card = hR.card ^ p * hA.card ^ q := by simp [e6, e7, Fintype.card_piFinset]
  exact_mod_cast (cfl _ _).trans_eq this
 exact (abs_sum_le_sum_abs _ _).trans ((sls hD).trans
  (by rw [sum_const, nsmul_eq_mul]; exact mlr h6 (by dsimp only [et]; positivity)))
private lemma zLhy (p q m g cR cA : ℕ) (h0 : (0 : ℝ) < (m : ℝ)) (eS : 2 * g + 2 ≤ m)
 (hX : cR = m - g) (hY : cA = 2 * m - 4 * g) :
 1 - (√(cR : ℝ) ^ p * √(cA : ℝ) ^ q) / (√(m : ℝ) ^ p * √(2 * (m : ℝ)) ^ q) ≤
  4 * ((p + q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (p + q) * ((g : ℝ) / (m : ℝ)) := by
 set hT : ℝ := √(m : ℝ) ^ p * √(2 * (m : ℝ)) ^ q; set eg : ℝ := √(cR : ℝ) ^ p * √(cA : ℝ) ^ q
 have h3 : ∀ (k : ℕ) {u : ℝ}, 0 ≤ u → u ≤ 1 → 1 - u ^ k ≤ (k : ℝ) * (1 - u) := by
  intro k u ep em
  induction k with
  | zero => simp
  | succ k ih =>
   have : 1 - u ^ (k + 1) = (1 - u) + u * (1 - u ^ k) := by rw [pow_succ]; ring
   rw [this, Nat.cast_succ, add_mul, one_mul]
   have : u * (1 - u ^ k) ≤ 1 * ((k : ℝ) * (1 - u)) :=
    mul_le_mul em (ih) (sub_nonneg.mpr (pow_le_one₀ ep em)) zero_le_one
   linarith
 have h5 : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → 1 - √u ≤ 1 - u := fun {u} ep em => by
  have : u ≤ √u := by
   have hs : 0 ≤ √u := sqrt_nonneg u; have eK : √u ≤ 1 := sqrt_le_one.mpr em
   refine (show _ = √u * √u from (mul_self_sqrt ep).symm).trans_le ?_
   refine (show _ ≤ √u * 1 from mll eK hs).trans_eq ?_
   exact mul_one _
  linarith
 set hV : ℝ := √((cR : ℝ) / (m : ℝ)); set hZ : ℝ := √((cA : ℝ) / (2 * (m : ℝ)))
 have ec : 0 ≤ hV := sqrt_nonneg _; have eb : 0 ≤ hZ := sqrt_nonneg _
 have ee : hV ≤ 1 := sqrt_le_one.mpr
  ((dlo h0).mpr (by rw [hX]; exact_mod_cast Nat.sub_le m g))
 have h2m : 0 < 2 * (m : ℝ) := mul_pos two_pos h0
 have hcR : (cR : ℝ) ≤ (m : ℝ) := by rw [hX]; exact_mod_cast Nat.sub_le m g
 have hcA : (cA : ℝ) ≤ 2 * (m : ℝ) := by
  rw [hY]; exact_mod_cast (show 2 * m - 4 * g ≤ 2 * m by omega)
 have e8 : hZ ≤ 1 := sqrt_le_one.mpr ((dlo h2m).mpr hcA)
 have hK : eg / hT = hV ^ p * hZ ^ q := by
  dsimp only [eg, hT, hV, hZ]
  rw [sqrt_div (ncn _), sqrt_div (ncn _), div_pow, div_pow, div_mul_div_comm]
 have ej : 1 - hV ≤ (g : ℝ) / (m : ℝ) := (h5 (dvn (ncn _) h0.le) ((dlo h0).mpr hcR)).trans_eq (by
   rw [hX, Nat.cast_sub (by omega : g ≤ m), sub_div, div_self h0.ne', sub_sub_cancel])
 have ek : 1 - hZ ≤ 2 * ((g : ℝ) / (m : ℝ)) :=
  (h5 (dvn (ncn _) h2m.le) ((dlo h2m).mpr hcA)).trans_eq (by
   rw [hY, Nat.cast_sub (by omega : 4 * g ≤ 2 * m), sub_div, Nat.cast_mul, Nat.cast_ofNat,
    div_self h2m.ne', sub_sub_cancel, Nat.cast_mul, Nat.cast_ofNat,
    show (4 : ℝ) * (g : ℝ) / (2 * (m : ℝ)) = 2 * (2 * (g : ℝ)) / (2 * (m : ℝ)) by ring,
    mul_div_mul_left _ _ two_ne_zero, mul_div_assoc])
 rw [hK]; have h8 : 1 - hV ^ p * hZ ^ q = (1 - hV ^ p) + hV ^ p * (1 - hZ ^ q) := by ring
 have eU : 1 - hV ^ p ≤ (p : ℝ) * ((g : ℝ) / (m : ℝ)) := (h3 p ec ee).trans (mll ej (ncn p))
 have eM : hV ^ p * (1 - hZ ^ q) ≤ 2 * (q : ℝ) * ((g : ℝ) / (m : ℝ)) := by
  refine (show _ ≤ 1 * ((q : ℝ) * (2 * ((g : ℝ) / (m : ℝ)))) from mul_le_mul (pow_le_one₀ ec ee)
   ((h3 q eb e8).trans (mll ek (ncn q)))
   (sub_nonneg.mpr (pow_le_one₀ eb e8)) zero_le_one).trans_eq ?_
  ring
 have hO : (1 : ℝ) ≤ (2 : ℝ) ^ (p + q) := one_le_pow₀ one_le_two
 have ho : (p : ℝ) + 2 * (q : ℝ) ≤ 4 * ((p + q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (p + q) := by
  refine (show (p : ℝ) + 2 * (q : ℝ) ≤ 4 * ((p + q + 1 : ℕ) : ℝ) by
   have hp0 : (0 : ℝ) ≤ (p : ℝ) := ncn p; have hq0 : (0 : ℝ) ≤ (q : ℝ) := ncn q
   push_cast; linarith only [hp0, hq0]).trans
   (le_mul_of_one_le_right (mul_nonneg (by norm_num) (ncn _)) hO)
 have hg0 : 0 ≤ (g : ℝ) / (m : ℝ) := dvn (ncn g) h0.le; rw [h8]
 refine (show _ ≤ ((p : ℝ) + 2 * (q : ℝ)) * ((g : ℝ) / (m : ℝ)) by linarith).trans ?_
 exact mlr ho hg0
private lemma zL (p q : ℕ) :
 ∃ C : ℝ, 0 < C ∧ ∀ (m K P r : ℕ), 64 ≤ m → P < 2 ^ K → (p + q + 3) * (Nat.log 2 m + 1) ≤ r →
  r ≤ (2 * (p + q) + 4) * (Nat.log 2 m + 1) →
  let g : ℕ := 6 * r + K + 4
  2 * g + 2 ≤ m → |((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), ((∑ i ∈ fO g m, zl i k) / √(m : ℝ)) ^ p *
    ((∑ j ∈ y2 m g, zl j ((P * 2 ^ m + k) ^ 2)) / √(2 * (m : ℝ))) ^ q) - ((gM p * gM q : ℕ) : ℝ)| ≤
   C * ((g : ℝ) / (m : ℝ)) := by
 rcases y6 p with ⟨Cp, eu, ew⟩; rcases y6 q with ⟨Cq, en, ey⟩; have ed := zLed (p + q)
 rcases ed with ⟨Cl, eC, eL⟩; set ef : ℝ := (1 + Cp + (gM p : ℝ)) * (1 + Cq + (gM q : ℝ))
 set hW : ℝ := (2 : ℝ) ^ (p + q) *
  (97 * ((p + q : ℕ) : ℝ) + (24 * ((p + q + 3 : ℕ) : ℝ)) ^ (p + q) * (24 * Cl))
 set e9 : ℝ := 1 + hW + 4 * ((p + q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (p + q) * ef +
  3 * (Cp * ((gM q : ℝ) + Cq) + Cq * (gM p : ℝ))
 have hf0 : 0 ≤ ef := mul_nonneg (add_nonneg (add_nonneg zero_le_one eu) (ncn _))
  (add_nonneg (add_nonneg zero_le_one en) (ncn _))
 have hw0 : 0 ≤ hW := mul_nonneg (p2n _) (add_nonneg (mul_nonneg (by norm_num) (ncn _))
  (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (ncn _)) _) (by linarith only [eC])))
 refine ⟨e9, add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
  zero_lt_one hw0) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ncn _)) (p2n _)) hf0))
  (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg eu (add_nonneg (ncn _) en))
   (mul_nonneg en (ncn _)))), fun m K P r hm hP hrl hrh => ?_⟩
 intro g eS; have h0 : (0 : ℝ) < (m : ℝ) := ncp (by omega)
 set hR := fO g m; set hA := y2 m g; have hX : hR.card = m - g := Nat.card_Ico g m
 have ea := zR m g (by omega); have hY : hA.card = 2 * m - 4 * g := ea.2
 have e0 : 1 ≤ hR.card := by omega
 have hU : 1 ≤ hA.card := by omega
 have hB := zLhB p q m g K P r ((show 1 ≤ p + q + 3 by omega).trans
  ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hrl)) (by omega) (by omega) hP
 set hT : ℝ := √(m : ℝ) ^ p * √(2 * (m : ℝ)) ^ q
 set eg : ℝ := √(hR.card : ℝ) ^ p * √(hA.card : ℝ) ^ q
 have h4 : 0 < hT := mul_pos (pow_pos (sqrt_pos.mpr h0) p)
   (pow_pos (sqrt_pos.mpr (mul_pos two_pos h0)) q)
 have h9 : 0 < eg := mul_pos (pow_pos (sqrt_pos.mpr (ncp (by omega))) p)
   (pow_pos (sqrt_pos.mpr (ncp (by omega))) q)
 have hg : eg ≤ hT := mul_le_mul
  (ppl (sqrt_nonneg _) (sqrt_le_sqrt (by rw [hX]; exact_mod_cast Nat.sub_le m g)) p)
  (ppl (sqrt_nonneg _) (sqrt_le_sqrt
   (by rw [hY]; exact_mod_cast (show 2 * m - 4 * g ≤ 2 * m by omega))) q)
  (pow_nonneg (sqrt_nonneg _) q) (pow_nonneg (sqrt_nonneg _) p)
 set hS : ℕ := Nat.log 2 m + 1
 have hb : (m : ℝ) ≤ (2 : ℝ) ^ hS := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two m).le
 have hh : ((2 : ℝ) ^ r)⁻¹ ≤ ((m : ℝ) ^ (p + q + 3))⁻¹ := by
  refine iva (pow_pos h0 _) ?_
  refine (show _ ≤ ((2 : ℝ) ^ hS) ^ (p + q + 3) from ppl (ncn m) hb _).trans ?_
  refine (show _ = (2 : ℝ) ^ ((p + q + 3) * hS) by rw [← pow_mul, mul_comm]).trans_le ?_
  exact p2r hrl
 have hE : |((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), ((∑ i ∈ hR, zl i k) / √(m : ℝ)) ^ p *
  ((∑ j ∈ hA, zl j ((P * 2 ^ m + k) ^ 2)) / √(2 * (m : ℝ))) ^ q) -
  ((z4 hR p : ℝ) * (z4 hA q : ℝ)) / hT| ≤ hW / (m : ℝ) := by
  have ht : ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), ((∑ i ∈ hR, zl i k) / √(m : ℝ)) ^ p *
   ((∑ j ∈ hA, zl j ((P * 2 ^ m + k) ^ 2)) / √(2 * (m : ℝ))) ^ q) =
   (((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
    (∑ i ∈ hR, zl i k) ^ p * (∑ j ∈ hA, zl j ((P * 2 ^ m + k) ^ 2)) ^ q) / hT := by
   simp only [div_pow, div_mul_div_comm, ← sum_div, hT]; ring
  rw [ht, ← sub_div, abs_div, aop h4]
  have hi : (hR.card : ℝ) ^ p * (hA.card : ℝ) ^ q / hT ≤ (2 : ℝ) ^ (p + q) * (m : ℝ) ^ (p + q) := by
   have eF : (hR.card : ℝ) ^ p ≤ (m : ℝ) ^ p :=
    ppl (ncn _) (by rw [hX]; exact_mod_cast Nat.sub_le m g) p
   have eA : (hA.card : ℝ) ^ q ≤ (2 * (m : ℝ)) ^ q := ppl (ncn _)
    (by rw [hY]; exact_mod_cast (show 2 * m - 4 * g ≤ 2 * m by omega)) q
   have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
   have hj : (1 : ℝ) ≤ hT := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_sqrt.mpr hm1))
    (one_le_pow₀ (one_le_sqrt.mpr (by linarith only [hm1])))
   refine (show _ ≤ (hR.card : ℝ) ^ p * (hA.card : ℝ) ^ q from div_le_self
     (mul_nonneg (pow_nonneg (ncn _) p) (pow_nonneg (ncn _) q)) hj).trans ?_
   refine (show _ ≤ (m : ℝ) ^ p * (2 * (m : ℝ)) ^ q from mul_le_mul eF eA
     (pow_nonneg (ncn _) q) (pow_nonneg (ncn m) p)).trans ?_
   refine (show _ = (2 : ℝ) ^ q * (m : ℝ) ^ (p + q) by rw [mul_pow, pow_add]; ring).trans_le ?_
   exact mlr (p2r (by omega)) (pow_nonneg (ncn m) _)
  have hv : ((2 : ℝ) ^ r)⁻¹ ≤ ((m : ℝ) ^ (p + q + 1))⁻¹ := hh.trans (iva (pow_pos h0 _)
   (ppr (by exact_mod_cast (show 1 ≤ m by omega)) (by omega)))
  have hF : (2 + 2 * ((2 * r + 1 : ℕ) : ℝ)) ^ (p + q) *
   (4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (g / 2))⁻¹) ≤
   (24 * ((p + q + 3 : ℕ) : ℝ)) ^ (p + q) * (24 * Cl) * ((m : ℝ) ^ (p + q + 1))⁻¹ := by
   have hG : 2 + 2 * ((2 * r + 1 : ℕ) : ℝ) ≤ 24 * ((p + q + 3 : ℕ) : ℝ) * ((hS : ℕ) : ℝ) := by
    have h4r := Nat.mul_le_mul_left 4 hrh
    have hmul := Nat.mul_le_mul_right hS (show 8 * (p + q) + 20 ≤ 24 * (p + q + 3) by omega)
    have hnat : 2 + 2 * (2 * r + 1) ≤ 24 * (p + q + 3) * hS := by
     have : (8 * (p + q) + 20) * hS = 4 * ((2 * (p + q) + 4) * hS) + 4 * hS := by ring
     have : 1 ≤ hS := by omega
     omega
    exact_mod_cast hnat
   have eH : (hS : ℝ) ^ (p + q) ≤ Cl * (2 : ℝ) ^ hS := (eL (Nat.log 2 m)).trans (mll
    (p2r (Nat.le_succ _)) (zero_le_one.trans eC))
   have hH : 4 * ((2 * m + 1 : ℕ) : ℝ) ≤ 12 * (2 : ℝ) ^ hS := by
    have h1 : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
     exact_mod_cast (show 2 * m + 1 ≤ 3 * m by omega)
    linarith only [h1, hb]
   have hw : (2 : ℝ) ^ hS * (2 : ℝ) ^ hS * ((2 : ℝ) ^ (g / 2))⁻¹ ≤ 2 * ((2 : ℝ) ^ r)⁻¹ := by
    have ex : 3 * r ≤ g / 2 := by omega
    have eO : 2 * hS + r ≤ 3 * r := by
     have := (Nat.mul_le_mul_right hS (show 2 ≤ p + q + 3 by omega)).trans hrl; omega
    calc
      (2 : ℝ) ^ hS * (2 : ℝ) ^ hS * ((2 : ℝ) ^ (g / 2))⁻¹
       ≤ (2 : ℝ) ^ (2 * hS) * ((2 : ℝ) ^ (3 * r))⁻¹ := by
       rw [← pow_add, ← two_mul]; exact mll (iva (p2p _) (p2r ex)) (p2n _)
      _ ≤ (2 : ℝ) ^ (3 * r - r) * ((2 : ℝ) ^ (3 * r))⁻¹ := mlr
       (p2r (by omega)) (p2i _)
      _ = ((2 : ℝ) ^ r)⁻¹ := by
       have : (2 : ℝ) ^ (3 * r) = (2 : ℝ) ^ (3 * r - r) * (2 : ℝ) ^ r := by
        rw [← pow_add, nsc (by omega)]
       rw [this]; field_simp
      _ ≤ 2 * ((2 : ℝ) ^ r)⁻¹ := by linarith only [p2i r]
   refine (show _ ≤ (24 * ((p + q + 3 : ℕ) : ℝ)) ^ (p + q) * (hS : ℝ) ^ (p + q) * (12 * (2 : ℝ) ^ hS
    * ((2 : ℝ) ^ (g / 2))⁻¹) by
    rw [← mul_pow]; exact mul_le_mul (ppl (by linarith only [ncn (2 * r + 1)]) hG _)
     (mlr hH (p2i _)) (mul_nonneg (mul_nonneg zero_le_four (ncn _)) (p2i _))
     (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (ncn _))
      (ncn _)) _)).trans ?_
   refine (show _ ≤ (24 * ((p + q + 3 : ℕ) : ℝ)) ^ (p + q) * (Cl * (2 : ℝ) ^ hS) * (12 * (2 : ℝ) ^
    hS * ((2 : ℝ) ^ (g / 2))⁻¹) from mlr
     (mll eH (pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (ncn _)) _))
     (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (p2n hS)) (p2i _))).trans ?_
   refine (show _ = (24 * ((p + q + 3 : ℕ) : ℝ)) ^ (p + q) * (12 * Cl) * ((2 : ℝ) ^ hS * (2 : ℝ) ^
    hS * ((2 : ℝ) ^ (g / 2))⁻¹) by
    ring).trans_le ?_
   refine (show _ ≤ (24 * ((p + q + 3 : ℕ) : ℝ)) ^ (p + q) * (12 * Cl) * (2 * ((2 : ℝ) ^ r)⁻¹) from
    mll hw (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (ncn _)) _)
     (by linarith only [eC]))).trans ?_
   have := mll hv (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24)
    (ncn (p + q + 3))) (p + q)) (by linarith only [eC]))
   linarith only [this]
  refine (show _ ≤ ((hR.card : ℝ) ^ p * (hA.card : ℝ) ^ q / hT) * (97 * ((p + q : ℕ) : ℝ) * ((2 : ℝ)
   ^ r)⁻¹ + (2 + 2 * ((2 * r + 1 : ℕ) : ℝ)) ^ (p + q) * (4 * ((2 * m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (g /
   2))⁻¹)) by
   rw [div_mul_eq_mul_div]; exact dlr hB h4.le).trans ?_
  refine (show _ ≤ ((2 : ℝ) ^ (p + q) * (m : ℝ) ^ (p + q)) * ((97 * ((p + q : ℕ) : ℝ) + (24 * ((p +
   q + 3 : ℕ) : ℝ)) ^ (p + q) * (24 * Cl)) * ((m : ℝ) ^ (p + q + 1))⁻¹) by
   refine mul_le_mul hi ?_ (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ncn _)) (p2i r))
    (mul_nonneg (pow_nonneg (by linarith only [ncn (2 * r + 1)]) _)
     (mul_nonneg (mul_nonneg zero_le_four (ncn _)) (p2i _))))
    (mul_nonneg (p2n _) (pow_nonneg h0.le _))
   rw [add_mul]
   exact add_le_add (mll hv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 97) (ncn _))) hF).trans_eq ?_
  dsimp only [hW]; rw [pow_succ]; field_simp [h0.ne']
 set Rp : ℝ := (z4 hR p : ℝ) / √(hR.card : ℝ) ^ p; set Rq : ℝ := (z4 hA q : ℝ) / √(hA.card : ℝ) ^ q
 have ev : |Rp - (gM p : ℝ)| ≤ Cp / (hR.card : ℝ) := ew hR e0
 have eo : |Rq - (gM q : ℝ)| ≤ Cq / (hA.card : ℝ) := ey hA hU
 have e4 : (m : ℝ) / 2 ≤ (hR.card : ℝ) := by
  have : m ≤ 2 * hR.card := by omega
  have hc : (m : ℝ) ≤ 2 * (hR.card : ℝ) := by exact_mod_cast this
  linarith only [hc]
 have hk : Rp ≤ 1 + Cp + (gM p : ℝ) := by
  have h1 : Cp / (hR.card : ℝ) ≤ Cp := div_le_self eu (Nat.one_le_cast.mpr e0)
  linarith only [h1, (abs_le.mp ev).2]
 have hl : Rq ≤ 1 + Cq + (gM q : ℝ) := by
  have h1 : Cq / (hA.card : ℝ) ≤ Cq := div_le_self en (Nat.one_le_cast.mpr hU)
  linarith only [h1, (abs_le.mp eo).2]
 have hd : Rp * Rq ≤ ef := mul_le_mul hk hl
  (dvn (ncn _) (pow_nonneg (sqrt_nonneg _) q)) (add_nonneg (add_nonneg zero_le_one eu) (ncn _))
 have hI : |((z4 hR p : ℝ) * (z4 hA q : ℝ)) / hT - Rp * Rq| ≤
  4 * ((p + q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (p + q) * ef * ((g : ℝ) / (m : ℝ)) := by
  have hJ : ((z4 hR p : ℝ) * (z4 hA q : ℝ)) / hT - Rp * Rq = Rp * Rq * (eg / hT - 1) := by
   have he : Rp * Rq * eg = (z4 hR p : ℝ) * (z4 hA q : ℝ) := by
    dsimp only [Rp, Rq, eg]; rw [div_mul_div_comm, div_mul_cancel₀ _ h9.ne']
   rw [mul_sub, mul_one, ← mul_div_assoc (Rp * Rq), he]
  rw [hJ, abs_mul, aon (mul_nonneg (dvn (ncn _) (pow_nonneg (sqrt_nonneg _) p))
     (dvn (ncn _) (pow_nonneg (sqrt_nonneg _) q)))]
  have hx : eg / hT ≤ 1 := (dlo h4).mpr hg; rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
  have hy := zLhy p q m g hR.card hA.card h0 eS hX hY
  exact (mul_le_mul hd hy (sub_nonneg.mpr hx) hf0).trans_eq (by ring)
 have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
 have hL : |Rp * Rq - ((gM p * gM q : ℕ) : ℝ)| ≤
  3 * (Cp * ((gM q : ℝ) + Cq) + Cq * (gM p : ℝ)) * ((g : ℝ) / (m : ℝ)) := by
  push_cast
  have eD : Rp * Rq - (gM p : ℝ) * (gM q : ℝ) = (Rp - (gM p : ℝ)) * Rq +
    (gM p : ℝ) * (Rq - (gM q : ℝ)) := by ring
  have eB : Cp / (hR.card : ℝ) ≤ 3 * Cp * ((g : ℝ) / (m : ℝ)) := (dll eu (half_pos h0) e4).trans (by
    rw [div_eq_mul_inv Cp, inv_div, ← mul_div_assoc, ← mul_div_assoc (3 * Cp)]
    exact dlr (by linarith only [eu, mll hg1 eu]) h0.le)
  have eE : Cq / (hA.card : ℝ) ≤ 3 * Cq * ((g : ℝ) / (m : ℝ)) := by
   by_cases h3g : 3 * g ≤ m
   · have e3 : (m : ℝ) / 2 ≤ (hA.card : ℝ) := by
      have : (m : ℝ) ≤ 2 * (hA.card : ℝ) := by
       exact_mod_cast (show m ≤ 2 * hA.card by rw [hY]; omega)
      linarith only [this]
     exact (dll en (half_pos h0) e3).trans (by
      rw [div_eq_mul_inv Cq, inv_div, ← mul_div_assoc, ← mul_div_assoc (3 * Cq)]
      exact dlr (by linarith only [en, mll hg1 en]) h0.le)
   · have h1u : (1 : ℝ) ≤ (hA.card : ℝ) := by exact_mod_cast hU
     have hm3 : (m : ℝ) ≤ 3 * (g : ℝ) := by exact_mod_cast (show m ≤ 3 * g by omega)
     exact (div_le_self en h1u).trans (by
      rw [← mul_div_assoc, le_div_iff₀ h0]; linarith only [mll hm3 en])
  have hRq0 : 0 ≤ Rq := dvn (ncn _) (pow_nonneg (sqrt_nonneg _) _)
  have hf : |Rq| ≤ (gM q : ℝ) + Cq := by
   rw [aon hRq0]; linarith only [(abs_le.mp eo).2, div_le_self en (Nat.one_le_cast.mpr hU)]
  rw [eD]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, aon (ncn _)]; have m1 := mul_le_mul (ev.trans eB) hf (abs_nonneg _)
    (mul_nonneg (by linarith only [eu]) (dvn (ncn g) h0.le))
  have m2 := mll (eo.trans eE) (ncn (gM p)); exact (add_le_add m1 m2).trans_eq (by ring)
 have es : (1 : ℝ) / (m : ℝ) ≤ (g : ℝ) / (m : ℝ) :=
  dlr (by exact_mod_cast (show 1 ≤ g by omega)) h0.le
 set V : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), ((∑ i ∈ hR, zl i k) / √(m : ℝ)) ^ p *
  ((∑ j ∈ hA, zl j ((P * 2 ^ m + k) ^ 2)) / √(2 * (m : ℝ))) ^ q
 set W : ℝ := ((z4 hR p : ℝ) * (z4 hA q : ℝ)) / hT; set eh : ℝ := ((gM p * gM q : ℕ) : ℝ)
 have hQ : |V - eh| ≤ |V - W| + |W - Rp * Rq| + |Rp * Rq - eh| := by
  have : V - eh = (V - W) + (W - Rp * Rq) + (Rp * Rq - eh) := by ring
  rw [this]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
 have eR : hW / (m : ℝ) ≤ hW * ((g : ℝ) / (m : ℝ)) :=
  (div_eq_mul_one_div hW (m : ℝ)).trans_le (mll es hw0)
 have hN : (hW + 4 * ((p + q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (p + q) * ef +
  3 * (Cp * ((gM q : ℝ) + Cq) + Cq * (gM p : ℝ))) *
  ((g : ℝ) / (m : ℝ)) ≤ e9 * ((g : ℝ) / (m : ℝ)) :=
  mlr (by dsimp only [e9]; linarith only) (dvn (zero_le_one.trans hg1) h0.le)
 linarith only [hQ, hE, eR, hI, hL, hN]
private lemma v5 (p q : ℕ) (hf h9 h7 h8 δ : ℝ)
 (hx : |hf - h7| ≤ δ) (hy : |h9 - h8| ≤ δ) (hd1 : δ ≤ 1) :
 |hf ^ p * h9 ^ q - h7 ^ p * h8 ^ q| ≤ ((p + q : ℕ) : ℝ) * (6 : ℝ) ^ (p + q) * δ *
  (1 + h7 ^ (2 * (p + q)) + h8 ^ (2 * (p + q))) := by
 have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hx; set M : ℝ := 1 + |h7| + |h8|
 have hp : 1 ≤ M := by dsimp only [M]; linarith only [abs_nonneg h7, abs_nonneg h8]
 have hm : |hf| ≤ 2 * M := by
  have h := abs_add_le h7 (hf - h7); rw [add_sub_cancel] at h
  dsimp only [M]; linarith only [h, hx, hd1, abs_nonneg h7, abs_nonneg h8]
 have hj : |h9| ≤ 2 * M := by
  have h := abs_add_le h8 (h9 - h8); rw [add_sub_cancel] at h
  dsimp only [M]; linarith only [h, hy, hd1, abs_nonneg h7, abs_nonneg h8]
 have hh : |h7| ≤ 2 * M := by dsimp only [M]; linarith only [abs_nonneg h7, abs_nonneg h8]
 have hk : |h8| ≤ 2 * M := by dsimp only [M]; linarith only [abs_nonneg h7, abs_nonneg h8]
 have h0 : ∀ (k : ℕ) {a b : ℝ}, |a| ≤ 2 * M → |b| ≤ 2 * M → |a - b| ≤ δ →
  |a ^ k - b ^ k| ≤ (k : ℝ) * δ * (2 * M) ^ k := by
  intro k a b ha hb hl
  induction k with
  | zero => simp
  | succ k ih =>
   have he : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by
    rw [pow_succ, pow_succ]; ring
   rw [he]; refine (abs_add_le _ _).trans ?_
   rw [abs_mul, abs_mul, abs_pow]
   have t1 : |a - b| * |a| ^ k ≤ δ * (2 * M) ^ (k + 1) :=
    (mul_le_mul hl (ppl (abs_nonneg a) ha k) (by positivity) hδ0).trans
     (mll (by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith)) hδ0)
   have t2 : |b| * |a ^ k - b ^ k| ≤ (k : ℝ) * δ * (2 * M) ^ (k + 1) :=
    (mul_le_mul hb ih (abs_nonneg _) (by linarith)).trans_eq (by rw [pow_succ]; ring)
   rw [Nat.cast_succ, add_mul, add_mul, one_mul]; linarith
 have h2 : |hf ^ p * h9 ^ q - h7 ^ p * h8 ^ q| ≤ ((p + q : ℕ) : ℝ) * δ * (2 * M) ^ (p + q) := by
  have he : hf ^ p * h9 ^ q - h7 ^ p * h8 ^ q =
   (hf ^ p - h7 ^ p) * h9 ^ q + h7 ^ p * (h9 ^ q - h8 ^ q) := by ring
  rw [he]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_pow, abs_pow]
  have t1 := mul_le_mul (h0 p hm hh hx) (ppl (abs_nonneg _) hj q)
   (by positivity) (by positivity)
  have t2 := mul_le_mul (ppl (abs_nonneg _) hh p) (h0 q hj hk hy)
   (abs_nonneg _) (by positivity)
  push_cast; rw [pow_add]; linarith
 have h3 : (2 * M) ^ (p + q) ≤
  (6 : ℝ) ^ (p + q) * (1 + h7 ^ (2 * (p + q)) + h8 ^ (2 * (p + q))) := by
  set d := p + q; set z : ℝ := max |h7| |h8|
  have hn : 2 * M ≤ 6 * max 1 z := by
   dsimp only [M, z]; rcases le_total |h7| |h8| with h | h
   · rw [max_eq_right h]
     rcases le_total 1 |h8| with h1 | h1
     · rw [max_eq_right h1]; linarith
     · rw [max_eq_left h1]; linarith
   · rw [max_eq_left h]
     rcases le_total 1 |h7| with h1 | h1
     · rw [max_eq_right h1]; linarith
     · rw [max_eq_left h1]; linarith
  have h4 : (max 1 z) ^ d ≤ 1 + h7 ^ (2 * d) + h8 ^ (2 * d) := by
   have h5 : 0 ≤ h7 ^ (2 * d) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg h7) d
   have h6 : 0 ≤ h8 ^ (2 * d) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg h8) d
   rcases le_total 1 z with h1 | h1
   · rw [max_eq_right h1]
     have ho : z ^ d ≤ z ^ (2 * d) := ppr h1 (by omega)
     have hg : z ^ (2 * d) = h7 ^ (2 * d) ∨ z ^ (2 * d) = h8 ^ (2 * d) := by
      dsimp only [z]; rcases max_cases |h7| |h8| with ⟨he, _⟩ | ⟨he, _⟩
      · left; rw [he, pow_mul, sq_abs, ← pow_mul]
      · right; rw [he, pow_mul, sq_abs, ← pow_mul]
     rcases hg with h | h <;> linarith
   · rw [max_eq_left h1, one_pow]; linarith
  refine (show _ ≤ (6 * max 1 z) ^ d from ppl (by positivity) hn d).trans ?_
  refine (show _ = (6 : ℝ) ^ d * (max 1 z) ^ d from mul_pow _ _ _).trans_le ?_
  exact mll h4 (by positivity)
 exact h2.trans ((mll h3 (by positivity)).trans_eq (by ring))
private lemma y7 :
 Tendsto (fun m : ℕ => ((Nat.log 2 m + 1 : ℕ) : ℝ) / √(m : ℝ))
  atTop (nhds 0) := by
 rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (16 / ε)
 refine ⟨max 16 (N ^ 4 + 1), fun m hm => ?_⟩
 have h5 : 16 ≤ m := (le_max_left _ _).trans hm
 have h8 : (N : ℝ) ^ 4 < (m : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self (N ^ 4)) ((le_max_right _ _).trans hm)
 have h0 : (0 : ℝ) < (m : ℝ) := ncp (by omega)
 rw [dist_eq, sub_zero, aon (dvn (ncn _) (sqrt_nonneg _))]; set k := Nat.log 2 m
 have h7 : (2 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
 have h2 : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) ^ 4 ≤ (16 : ℝ) ^ 4 * (2 : ℝ) ^ i := by
  intro i; induction i with
  | zero => norm_num
  | succ i ih =>
   by_cases hi : i < 6
   · interval_cases i <;> norm_num
   · have h9 : (6 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 6 ≤ i by omega)
     have hr : ((i + 1 + 1 : ℕ) : ℝ) ≤ (8 / 7 : ℝ) * ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
     have hp : ((i + 1 + 1 : ℕ) : ℝ) ^ 4 ≤ 2 * ((i + 1 : ℕ) : ℝ) ^ 4 :=
      (ppl (by positivity) hr 4).trans (by
       rw [mul_pow]; exact mlr (by norm_num : (8 / 7 : ℝ) ^ 4 ≤ 2) (pow_nonneg (ncn _) 4))
     refine (show _ ≤ 2 * ((16 : ℝ) ^ 4 * (2 : ℝ) ^ i) by linarith).trans_eq ?_
     rw [pow_succ]; ring
 have h3 : ((k + 1 : ℕ) : ℝ) ≤ 16 * √(√(m : ℝ)) := by
  have h4 : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ (16 * √(√(m : ℝ))) ^ 4 := by
   rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul (√(√(m : ℝ))),
    sq_sqrt (sqrt_nonneg _), sq_sqrt h0.le]
   exact (h2 k).trans (mll h7 (by positivity))
  by_contra hgt; push Not at hgt
  linarith [pow_lt_pow_left₀ hgt (by positivity) (show 4 ≠ 0 by omega)]
 have h6 : (N : ℝ) < √(√(m : ℝ)) := by
  by_contra hle; push Not at hle
  have h4 := ppl (sqrt_nonneg (√(m : ℝ))) hle 4
  have h4m : (√(√(m : ℝ))) ^ 4 = (m : ℝ) := by
   rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt h0.le]
  rw [h4m] at h4; linarith only [h4, h8]
 have h1 : 0 < √(√(m : ℝ)) := sqrt_pos.mpr (sqrt_pos.mpr h0)
 refine (show _ ≤ 16 * √(√(m : ℝ)) / (√(√(m : ℝ)) ^ 2) by
  rw [sq_sqrt (sqrt_nonneg _)]; exact dlr h3 (sqrt_nonneg _)).trans_lt ?_
 refine (show _ = 16 / √(√(m : ℝ)) by rw [sq, mul_div_mul_right _ _ h1.ne']).trans_lt ?_
 refine (show _ < 16 / (N : ℝ) from div_lt_div_of_pos_left (by norm_num)
   (by linarith [div_pos (show (0 : ℝ) < 16 by norm_num) hε]) h6).trans ?_
 exact (div_lt_iff₀ (by linarith [div_pos (show (0 : ℝ) < 16 by norm_num) hε])).mpr
  (by have := (div_lt_iff₀ hε).mp hN; linarith)
private lemma yG {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
 |√(a / b) - 1| ≤ |a - b| / b := by
 have hs : 0 ≤ √(a / b) := sqrt_nonneg _
 have h2 : (√(a / b) - 1) * (√(a / b) + 1) = (a - b) / b := by
  refine (show _ = √(a / b) ^ 2 - 1 by ring).trans ?_
  refine (show _ = a / b - 1 by rw [sq_sqrt (dvn ha hb.le)]).trans ?_; field_simp [hb.ne']
 have h1 := congr_arg abs h2; have h0 : 0 < √(a / b) + 1 := by linarith
 rw [abs_mul, aop h0, abs_div, aop hb] at h1
 exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith)).trans_eq h1
private lemma y8h9 (m g K P : ℕ) (L : ℝ) (h5 : (0 : ℝ) < (m : ℝ)) (h7 : 0 < L)
 (hLm : (m : ℝ) / 2 ≤ L) (hP : P < 2 ^ K) (hKg : K + 4 ≤ g) (h3k : 3 * K + 4 ≤ 2 * g)
 (em : 2 * g + 2 ≤ m) (hLd : |L - (m : ℝ)| ≤ ((K + 4 : ℕ) : ℝ)) :
 ∀ k ∈ range (2 ^ m),
  |((pC (P * 2 ^ m + k) : ℝ) - L / 2) / (√L / 2) - (∑ i ∈ fO g m, zl i k) / √L| ≤
   12 * (g : ℝ) / √(m : ℝ) ∧
  |((pC ((P * 2 ^ m + k) ^ 2) : ℝ) - L) / (√L / √2) -
   (∑ j ∈ y2 m g, zl j ((P * 2 ^ m + k) ^ 2)) / √(2 * L)| ≤ 12 * (g : ℝ) / √(m : ℝ) := by
 have h6 : 0 < √(m : ℝ) := sqrt_pos.mpr h5; have h0 : 0 < √L := sqrt_pos.mpr h7
 set δ : ℝ := 12 * (g : ℝ) / √(m : ℝ)
 set xF : ℕ → ℝ := fun k => ((pC (P * 2 ^ m + k) : ℝ) - L / 2) / (√L / 2)
 set yF : ℕ → ℝ := fun k => ((pC ((P * 2 ^ m + k) ^ 2) : ℝ) - L) / (√L / √2)
 set xL : ℕ → ℝ := fun k => (∑ i ∈ fO g m, zl i k) / √L
 set yL : ℕ → ℝ := fun k => (∑ j ∈ y2 m g, zl j ((P * 2 ^ m + k) ^ 2)) / √(2 * L)
 intro k hk; have er : k < 2 ^ m := mrp hk
 have hv : √(m : ℝ) / 2 ≤ √L := by
  have h1 : √((m : ℝ) / 4) ≤ √L := sqrt_le_sqrt (by linarith)
  have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  rwa [sqrt_div h5.le, h4] at h1
 have eH : ((K + 4 : ℕ) : ℝ) ≤ (g : ℝ) := Nat.cast_le.mpr hKg
 constructor
 · have eB : (pC (P * 2 ^ m + k) : ℝ) = (pC P : ℝ) + (pC k : ℝ) := by
    rw [zm m P k er, Nat.cast_add]
   have eO : (pC P : ℝ) ≤ (K : ℝ) := by exact_mod_cast yl K P hP
   have e9 := zN m m k (fO g m)
    (fun i hi => mrm (mem_Ico.mp hi).2) le_rfl er
   rw [Nat.card_Ico, show m - (m - g) = g by omega, Nat.sub_self, Nat.cast_zero,
    zero_div, add_zero] at e9
   have e6 : xF k - xL k = (2 * ((pC P : ℝ) +
    ((pC k : ℝ) - (m : ℝ) / 2 - (1 / 2 : ℝ) * ∑ i ∈ fO g m, zl i k) - (L - (m : ℝ)) / 2)) / √L := by
    dsimp only [xF, xL]; rw [eB]; field_simp [h0.ne']; ring
   have e7 : |2 * ((pC P : ℝ) + ((pC k : ℝ) - (m : ℝ) / 2 - (1 / 2 : ℝ) * ∑ i ∈ fO g m, zl i k) -
    (L - (m : ℝ)) / 2)| ≤ 4 * (g : ℝ) := by
    have ee : (K : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show K ≤ g by omega)
    have eF : (0 : ℝ) ≤ (pC P : ℝ) := ncn _; rw [abs_le] at e9 hLd ⊢
    constructor <;> linarith only [e9.1, e9.2, hLd.1, hLd.2, eO, ee, eH, eF]
   rw [e6, abs_div, aop h0]; refine (show _ ≤ 4 * (g : ℝ) / (√(m : ℝ) / 2) from (dlr e7 h0.le).trans
     (dll (by positivity) (by positivity) hv)).trans ?_
   refine (show _ = 8 * (g : ℝ) / √(m : ℝ) by ring).trans_le ?_
   dsimp only [δ]; exact dlr (by linarith) h6.le
 · have hq : (P * 2 ^ m + k) ^ 2 < 2 ^ (2 * m + 2 * K) := by
    have h1 : P * 2 ^ m + k < 2 ^ (m + K) := by
     have : (P + 1) * 2 ^ m ≤ 2 ^ K * 2 ^ m := Nat.mul_le_mul_right _ hP
     rw [← pow_add, add_comm K m] at this; linarith
    refine (show _ < (2 ^ (m + K)) ^ 2 from Nat.pow_lt_pow_left h1 (by omega)).trans_eq ?_
    rw [← pow_mul]; congr 1; ring
   have hw := zR m g (by omega); have hx : y2 m g ⊆ range (2 * m + 2 * K) := fun j hj =>
    mrm (by have := mrp (hw.1 hj); omega)
   have e9 := zN (2 * m) (2 * m + 2 * K) ((P * 2 ^ m + k) ^ 2)
    (y2 m g) hx (by omega) hq
   rw [hw.2, show 2 * m + 2 * K - (2 * m - 4 * g) = 4 * g + 2 * K by omega,
    show 2 * m + 2 * K - 2 * m = 2 * K by omega] at e9
   have hM : |(pC ((P * 2 ^ m + k) ^ 2) : ℝ) - (m : ℝ) -
    (1 / 2 : ℝ) * ∑ j ∈ y2 m g, zl j ((P * 2 ^ m + k) ^ 2)| ≤ 2 * (g : ℝ) + 2 * (K : ℝ) := by
    have ew : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    rw [ew] at e9; exact e9.trans_eq (by push_cast; ring)
   have hd : (0 : ℝ) < √2 := sqrt_pos.mpr two_pos
   have hr : √2 ≤ 3 / 2 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact sqrt_le_sqrt (by norm_num)
   have e6 : yF k - yL k = √2 * (((pC ((P * 2 ^ m + k) ^ 2) : ℝ) - (m : ℝ) -
    (1 / 2 : ℝ) * ∑ j ∈ y2 m g, zl j ((P * 2 ^ m + k) ^ 2)) - (L - (m : ℝ))) / √L := by
    dsimp only [yF, yL]
    rw [sqrt_mul zero_le_two, div_div_eq_mul_div, show (1 / 2 : ℝ) = (√2 * √2)⁻¹ by
      rw [mul_self_sqrt zero_le_two]; norm_num]
    field_simp [h0.ne', hd.ne']; ring
   have e7 : |(((pC ((P * 2 ^ m + k) ^ 2) : ℝ) - (m : ℝ) -
    (1 / 2 : ℝ) * ∑ j ∈ y2 m g, zl j ((P * 2 ^ m + k) ^ 2)) - (L - (m : ℝ)))| ≤ 4 * (g : ℝ) := by
    have ee : 2 * (K : ℝ) + ((K + 4 : ℕ) : ℝ) ≤ 2 * (g : ℝ) := by
     have ev : 3 * K + 4 ≤ 2 * g := h3k
     have hc : ((3 * K + 4 : ℕ) : ℝ) ≤ 2 * (g : ℝ) := by exact_mod_cast ev
     push_cast at hc ⊢; linarith
    rw [abs_le] at hM hLd ⊢; constructor <;> linarith
   rw [e6, abs_div, abs_mul, aop hd, aop h0]
   refine (show _ ≤ (3 / 2 : ℝ) * (4 * (g : ℝ)) / (√(m : ℝ) / 2) from
    (dlr (mul_le_mul hr e7 (abs_nonneg _) (by norm_num))
    h0.le).trans (dll (by positivity) (by positivity) hv)).trans_eq ?_
   dsimp only [δ]; ring
private lemma y8 (p q : ℕ) :
 ∀ {ε : ℝ}, 0 < ε → ∃ ea : ℕ, 64 ≤ ea ∧ ∀ (m K P : ℕ) (L : ℝ),
  ea ≤ m → K ≤ 2 * (p + q + 4) * (Nat.log 2 m + 1) → P < 2 ^ K →
  (m : ℝ) / 2 ≤ L → |L - (m : ℝ)| ≤ ((K + 4 : ℕ) : ℝ) →
   |((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), (((pC (P * 2 ^ m + k) : ℝ) - L / 2) / (√L / 2)) ^ p *
    (((pC ((P * 2 ^ m + k) ^ 2) : ℝ) - L) / (√L / √2)) ^ q) - ((gM p * gM q : ℕ) : ℝ)| < ε := by
 intro ε hε; set d := p + q; set hS : ℝ := ((gM p * gM q : ℕ) : ℝ)
 rcases zL p q with ⟨hV, ef, eb⟩; rcases zL (2 * d) 0 with ⟨ek, eh, ez⟩
 rcases zL 0 (2 * d) with ⟨el, ej, eD⟩
 obtain ⟨e5, ec, hZ⟩ : ∃ x : ℝ, 0 < x ∧ x = (2 : ℝ) ^ d * (1 + (gM (2 * d) : ℝ) * 2 + ek + el) :=
  ⟨_, mul_pos (p2p d) (by linarith only [ncn (gM (2 * d)), eh, ej]), rfl⟩
 obtain ⟨hR, hY, e0⟩ : ∃ x : ℝ, 0 < x ∧ x = (d : ℝ) * (6 : ℝ) ^ d * e5 + 1 :=
  ⟨_, add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (ncn d) (pow_nonneg (by norm_num) d))
   ec.le) zero_lt_one, rfl⟩
 obtain ⟨hQ, e1, e2⟩ : ∃ x : ℝ, 0 < x ∧ x = 2 * (d : ℝ) * (2 : ℝ) ^ d * (hS + hV) + 1 :=
  ⟨_, add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (ncn d)) (p2n d))
   (add_nonneg (ncn _) ef.le)) zero_lt_one, rfl⟩
 obtain ⟨hW, hO, e4⟩ : ∃ x : ℝ, 0 < x ∧ x = 250 * ((2 * d + 8 : ℕ) : ℝ) :=
  ⟨_, mul_pos (by norm_num) (ncp (by omega)), rfl⟩
 have et := y7; rw [Metric.tendsto_atTop] at et
 obtain ⟨η, hη, hη1, hη2⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ 1 / (4 * hW) ∧ x ≤ ε / (4 * (hV + hR + hQ) * hW) :=
  ⟨min (1 / (4 * hW)) (ε / (4 * (hV + hR + hQ) * hW)), lt_min (one_div_pos.mpr
   (mul_pos (by norm_num) hO)) (div_pos hε (mul_pos (by linarith only [ef, hY, e1]) hO)),
   min_le_left _ _, min_le_right _ _⟩
 rcases et η hη with ⟨en, ed⟩
 refine ⟨max 64 en, le_max_left _ _, fun m K P L hm hK hP hLm hLd => ?_⟩
 have ho : 64 ≤ m := (le_max_left _ _).trans hm
 have hu : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
 have h5 : (0 : ℝ) < (m : ℝ) := ncp (by omega); have h6 : 0 < √(m : ℝ) := sqrt_pos.mpr h5
 have h7 : 0 < L := lt_of_lt_of_le (half_pos h5) hLm; have h0 : 0 < √L := sqrt_pos.mpr h7
 have hh : ((Nat.log 2 m + 1 : ℕ) : ℝ) / √(m : ℝ) < η := by
  have h := ed m ((le_max_right _ _).trans hm)
  rwa [dist_eq, sub_zero, aon (dvn (ncn _) h6.le)] at h
 have hl : ((Nat.log 2 m + 1 : ℕ) : ℝ) / (m : ℝ) < η := by
  refine lt_of_le_of_lt (dll (ncn _) h6 ?_) hh
  refine (le_mul_of_one_le_right h6.le (one_le_sqrt.mpr hu)).trans_eq ?_
  exact mul_self_sqrt h5.le
 set hT : ℕ := Nat.log 2 m + 1; set r : ℕ := (2 * d + 3) * hT; set g : ℕ := 6 * r + K + 4
 have hG : 12 * (g : ℝ) ≤ hW * (hT : ℝ) := by
  have eN : 1 ≤ hT := Nat.succ_pos _
  have eG : K ≤ (2 * d + 8) * hT := by
   have : 2 * (p + q + 4) = 2 * d + 8 := by dsimp only [d]; omega
   rwa [← this]
  have ex : 12 * g ≤ 250 * ((2 * d + 8) * hT) := by
   have eC : 6 * r = (12 * d + 18) * hT := by dsimp only [r]; ring
   have eI : 4 ≤ 4 * hT := by omega
   have hH : g ≤ (14 * d + 30) * hT := by
    refine (show _ = (12 * d + 18) * hT + K + 4 by dsimp only [g]; rw [eC]).trans_le ?_
    refine (show _ ≤ (12 * d + 18) * hT + (2 * d + 8) * hT + 4 * hT by omega).trans_eq ?_
    ring
   refine (show _ ≤ 12 * ((14 * d + 30) * hT) from Nat.mul_le_mul_left 12 hH).trans ?_
   refine (show _ = (168 * d + 360) * hT by ring).trans_le ?_
   refine (show _ ≤ (250 * (2 * d + 8)) * hT from Nat.mul_le_mul_right hT (by omega)).trans_eq ?_
   ring
  rw [e4, mul_assoc]; exact_mod_cast ex
 have ha : (g : ℝ) / (m : ℝ) < hW * η := calc
  (g : ℝ) / (m : ℝ) ≤ hW * ((hT : ℝ) / (m : ℝ)) := by
   rw [← mul_div_assoc]; exact dlr (by linarith only [hG, ncn g])
    h5.le
  _ < hW * η := mlt hl hO
 have h8 : (g : ℝ) / (m : ℝ) < 1 / 4 := calc
  (g : ℝ) / (m : ℝ) < hW * (1 / (4 * hW)) := lt_of_lt_of_le ha (mll hη1 hO.le)
  _ = 1 / 4 := mdc hO.ne'
 have em : 2 * g + 2 ≤ m := by
  have h2 : 4 * (g : ℝ) < (m : ℝ) := by linarith only [(div_lt_iff₀ h5).mp h8]
  have h3 : 4 * g < m := by exact_mod_cast h2
  omega
 have hb := eb m K P r ho hP
  (Nat.mul_le_mul_right hT (show p + q + 3 ≤ 2 * d + 3 by dsimp only [d]; omega))
  (Nat.mul_le_mul_right hT (show 2 * d + 3 ≤ 2 * (p + q) + 4 by dsimp only [d]; omega)) em
 set xB : ℕ → ℝ := fun k => (∑ i ∈ fO g m, zl i k) / √(m : ℝ)
 set yB : ℕ → ℝ := fun k =>
  (∑ j ∈ y2 m g, zl j ((P * 2 ^ m + k) ^ 2)) / √(2 * (m : ℝ))
 set xF : ℕ → ℝ := fun k =>
  ((pC (P * 2 ^ m + k) : ℝ) - L / 2) / (√L / 2)
 set yF : ℕ → ℝ := fun k =>
  ((pC ((P * 2 ^ m + k) ^ 2) : ℝ) - L) / (√L / √2)
 set xL : ℕ → ℝ := fun k => (∑ i ∈ fO g m, zl i k) / √L
 set yL : ℕ → ℝ := fun k =>
  (∑ j ∈ y2 m g, zl j ((P * 2 ^ m + k) ^ 2)) / √(2 * L)
 set δ : ℝ := 12 * (g : ℝ) / √(m : ℝ)
 have hdl : δ < min (1 : ℝ) (ε / (2 * hR)) := by
  have hdc : δ < hW * η := calc
   δ ≤ hW * ((hT : ℝ) / √(m : ℝ)) := by dsimp only [δ]; rw [← mul_div_assoc]; exact dlr hG h6.le
   _ < hW * η := mlt hh hO
  refine lt_min ?_ ?_
  · calc δ < hW * (1 / (4 * hW)) := lt_of_lt_of_le hdc (mll hη1 hO.le)
     _ = 1 / 4 := mdc hO.ne'
     _ < 1 := by norm_num
  · calc δ < hW * (ε / (4 * (hV + hR + hQ) * hW)) := lt_of_lt_of_le hdc (mll hη2 hO.le)
     _ = ε / (4 * (hV + hR + hQ)) := mdc hO.ne'
     _ < ε / (2 * hR) := div_lt_div_of_pos_left hε (mul_pos two_pos hY)
       (by linarith only [ef, hY, e1])
 have h3k : 3 * K + 4 ≤ 2 * g := by
  have : K ≤ 12 * r := hK.trans (by
   rw [show 12 * r = 12 * (2 * d + 3) * hT by dsimp only [r]; ring]
   exact Nat.mul_le_mul_right hT (by dsimp only [d]; omega))
  dsimp only [g]; omega
 have h9 : ∀ k ∈ range (2 ^ m), |xF k - xL k| ≤ δ ∧ |yF k - yL k| ≤ δ :=
  y8h9 m g K P L h5 h7 hLm hP (by omega) h3k em hLd
 have ei : (g : ℝ) / (m : ℝ) ≤ 1 := by linarith only [h8]
 have hy : ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), xB k ^ (2 * d)) ≤ (gM (2 * d) : ℝ) + ek := by
  have h1 := ez m K P r ho hP le_rfl
   (Nat.mul_le_mul_right hT (by omega)) em
  simp only [pow_zero, mul_one, gM, stdGaussianMoment] at h1
  linarith only [(abs_le.mp h1).2, mlo eh.le ei]
 have hz : ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), yB k ^ (2 * d)) ≤ (gM (2 * d) : ℝ) + el := by
  have h1 := eD m K P r ho hP (Nat.mul_le_mul_right hT (by omega))
   (Nat.mul_le_mul_right hT (by omega)) em
  simp only [pow_zero, one_mul, gM, stdGaussianMoment] at h1
  linarith only [(abs_le.mp h1).2, mlo ej.le ei]
 set hN : ℝ := √((m : ℝ) / L)
 have hA : ∀ k : ℕ, xL k = hN * xB k := fun k => by
  dsimp only [xL, xB, hN]; rw [sqrt_div h5.le, mul_comm, div_mul_div_cancel₀ h6.ne']
 have hB : ∀ k : ℕ, yL k = hN * yB k := fun k => by
  dsimp only [yL, yB, hN]; rw [sqrt_div h5.le, sqrt_mul zero_le_two, sqrt_mul zero_le_two]
  have eA : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  field_simp [h6.ne', h0.ne', eA]
 have hf : (m : ℝ) / L ≤ 2 := (div_le_iff₀ h7).mpr (by linarith only [hLm])
 have hC : hN ^ 2 = (m : ℝ) / L := sq_sqrt (dvn h5.le h7.le)
 have hD : 1 + ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), xL k ^ (2 * d)) +
  ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), yL k ^ (2 * d)) ≤ e5 := by
  have es : hN ^ (2 * d) ≤ (2 : ℝ) ^ d := by
   rw [pow_mul, hC]; exact ppl (dvn h5.le h7.le) hf d
  have hE : ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), xL k ^ (2 * d)) ≤
   (2 : ℝ) ^ d * ((gM (2 * d) : ℝ) + ek) := by
   have he : ∑ k ∈ range (2 ^ m), xL k ^ (2 * d) =
    hN ^ (2 * d) * ∑ k ∈ range (2 ^ m), xB k ^ (2 * d) := by
    simp_rw [hA, mul_pow, ← mul_sum]
   have eg : 0 ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), xB k ^ (2 * d) :=
    mul_nonneg (p2i m) (sno fun k _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) d)
   rw [he, ← mul_assoc, mul_comm ((2 : ℝ) ^ m)⁻¹, mul_assoc]; exact mul_le_mul es hy eg (p2n d)
  have hF : ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), yL k ^ (2 * d)) ≤
   (2 : ℝ) ^ d * ((gM (2 * d) : ℝ) + el) := by
   have he : ∑ k ∈ range (2 ^ m), yL k ^ (2 * d) =
    hN ^ (2 * d) * ∑ k ∈ range (2 ^ m), yB k ^ (2 * d) := by
    simp_rw [hB, mul_pow, ← mul_sum]
   have eg : 0 ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), yB k ^ (2 * d) :=
    mul_nonneg (p2i m) (sno fun k _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) d)
   rw [he, ← mul_assoc, mul_comm ((2 : ℝ) ^ m)⁻¹, mul_assoc]; exact mul_le_mul es hz eg (p2n d)
  have eK : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two; rw [hZ]; linarith
 set e3 : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), xF k ^ p * yF k ^ q
 set hX : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), xL k ^ p * yL k ^ q
 set hU : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), xB k ^ p * yB k ^ q
 have eL : |e3 - hX| < ε / 2 := by
  have hd1 : δ ≤ 1 := (lt_min_iff.mp hdl).1.le
  have hδ0 : 0 ≤ δ := dvn (mul_nonneg (by norm_num) (ncn g)) h6.le
  have eo : |e3 - hX| ≤ (d : ℝ) * (6 : ℝ) ^ d * δ * e5 := by
   dsimp only [e3, hX]; rw [← mul_sub, ← sum_sub_distrib, abs_mul, aop (inv_pos.mpr (p2p m))]
   refine (show _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), ((d : ℝ) * (6 : ℝ) ^ d * δ * (1 + xL k ^
    (2 * d) + yL k ^ (2 * d))) from mll ((abs_sum_le_sum_abs _ _).trans (sls fun k hk =>
     v5 p q (xF k) (yF k) (xL k) (yL k) δ
      (h9 k hk).1 (h9 k hk).2 hd1)) (p2i m)).trans ?_
   refine (show _ = (d : ℝ) * (6 : ℝ) ^ d * δ * (1 + ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), xL k ^
    (2 * d)) + ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), yL k ^ (2 * d))) by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib,
     sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hI : (2 : ℝ) ^ m ≠ 0 := (p2p _).ne'
    field_simp [hI]).trans_le ?_
   exact mll hD (mul_nonneg (mul_nonneg (ncn d) (pow_nonneg (by norm_num) d)) hδ0)
  refine (show _ ≤ hR * δ from eo.trans (by rw [e0]; ring_nf; linarith only [hδ0])).trans_lt ?_
  refine (show _ < hR * (ε / (2 * hR)) from mlt (lt_min_iff.mp hdl).2 hY).trans_eq ?_
  exact mdc hY.ne'
 have hg : (g : ℝ) / (m : ℝ) < ε / (4 * (hV + hR + hQ)) := calc
  (g : ℝ) / (m : ℝ) < hW * (ε / (4 * (hV + hR + hQ) * hW)) := lt_of_lt_of_le ha (mll hη2 hO.le)
  _ = ε / (4 * (hV + hR + hQ)) := mdc hO.ne'
 have eJ : |hX - hU| < ε / 4 := by
  have hJ : hX = hN ^ d * hU := by
   dsimp only [hX, hU, d]
   have : ∀ k : ℕ, xL k ^ p * yL k ^ q = hN ^ (p + q) * (xB k ^ p * yB k ^ q) := fun k => by
    rw [hA, hB, mul_pow, mul_pow, pow_add]; ring
   simp_rw [this, ← mul_sum]; ring
  have hs : hN ≤ 2 := by
   rw [← sqrt_sq zero_le_two]; exact sqrt_le_sqrt (hf.trans (by norm_num))
  have ht : |hN - 1| ≤ 2 * ((g : ℝ) / (m : ℝ)) := by
   have ey : |(m : ℝ) - L| ≤ (g : ℝ) := by
    rw [abs_sub_comm]; exact hLd.trans (by exact_mod_cast (show K + 4 ≤ g by omega))
   refine (show _ ≤ |(m : ℝ) - L| / L from yG h5.le h7).trans ?_
   refine (show _ ≤ (g : ℝ) / ((m : ℝ) / 2) from (dlr ey h7.le).trans
     (dll (ncn g) (half_pos h5) hLm)).trans_eq ?_
   ring
  have hn : ∀ j : ℕ, |hN ^ j - 1| ≤ (j : ℝ) * (2 : ℝ) ^ j * |hN - 1| := fun j => by
   induction j with
   | zero => simp
   | succ j ih =>
    have he : hN ^ (j + 1) - 1 = (hN - 1) * hN ^ j + (hN ^ j - 1) := by rw [pow_succ]; ring
    have eu : 0 ≤ hN := sqrt_nonneg _; rw [he]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, aon (pow_nonneg eu j)]
    have t1 : |hN - 1| * hN ^ j ≤ (2 : ℝ) ^ (j + 1) * |hN - 1| := by
     have hp : hN ^ j ≤ (2 : ℝ) ^ (j + 1) := (ppl eu hs j).trans (p2r (Nat.le_succ j))
     linarith only [mll hp (abs_nonneg (hN - 1))]
    have t2 : (j : ℝ) * (2 : ℝ) ^ j * |hN - 1| ≤ (j : ℝ) * (2 : ℝ) ^ (j + 1) * |hN - 1| :=
     mlr (mll (p2r (Nat.le_succ j)) (ncn j)) (abs_nonneg _)
    rw [Nat.cast_succ]; linarith
  have hmu : |hU| ≤ hS + hV := by
   have h1 : |hU| - hS ≤ |hU - hS| := by
    have := abs_sub_abs_le_abs_sub hU hS; have eE : 0 ≤ hS := ncn _
    rwa [aon eE] at this
   linarith [hb, mlo ef.le ei]
  have eo : |hX - hU| ≤ hQ * ((g : ℝ) / (m : ℝ)) := by
   rw [hJ, show hN ^ d * hU - hU = (hN ^ d - 1) * hU by ring, abs_mul]
   refine (show _ ≤ ((d : ℝ) * (2 : ℝ) ^ d * (2 * ((g : ℝ) / (m : ℝ)))) * (hS + hV) from
    mul_le_mul ((hn d).trans (mll ht (mul_nonneg (ncn d) (p2n d))))
     hmu (abs_nonneg _) (by positivity)).trans ?_
   rw [e2]; have eg : 0 ≤ (g : ℝ) / (m : ℝ) := dvn (ncn g) (ncn m)
   linarith [show ((d : ℝ) * (2 : ℝ) ^ d * (2 * ((g : ℝ) / (m : ℝ)))) * (hS + hV) =
    2 * (d : ℝ) * (2 : ℝ) ^ d * (hS + hV) * ((g : ℝ) / (m : ℝ)) by ring]
  refine (show _ ≤ hQ * ((g : ℝ) / (m : ℝ)) from eo).trans_lt ?_
  refine (show _ < hQ * (ε / (4 * (hV + hR + hQ))) from mlt hg e1).trans ?_
  have ep : hQ < hV + hR + hQ := by linarith only [ef, hY]
  have e8 : 0 < 4 * (hV + hR + hQ) := by linarith only [ef, hY, e1]
  rw [← mul_div_assoc, div_lt_iff₀ e8]; linarith only [mul_lt_mul_of_pos_right ep hε]
 have eM : |hU - hS| < ε / 4 := calc
  |hU - hS| ≤ hV * ((g : ℝ) / (m : ℝ)) := hb
  _ < hV * (ε / (4 * (hV + hR + hQ))) := mlt hg ef
  _ < ε / 4 := by
   have ep : hV < hV + hR + hQ := by linarith only [hY, e1]
   have e8 : 0 < 4 * (hV + hR + hQ) := by linarith only [ef, hY, e1]
   rw [← mul_div_assoc, div_lt_iff₀ e8]; linarith only [mul_lt_mul_of_pos_right ep hε]
 have hL : |e3 - hS| ≤ |e3 - hX| + |hX - hU| + |hU - hS| := by
  have : e3 - hS = (e3 - hX) + (hX - hU) + (hU - hS) := by ring
  rw [this]
  linarith only [abs_add_le ((e3 - hX) + (hX - hU)) (hU - hS), abs_add_le (e3 - hX) (hX - hU)]
 linarith only [hL, eL, eJ, eM]
private lemma zV (M n m : ℕ) (hn : n < 2 ^ (M + 1)) (hm : m ≤ M) :
 z8 n m < 2 ^ (M - m + 1) := by
 have h1 : z8 n m * 2 ^ m < 2 ^ (M - m + 1) * 2 ^ m := by
  unfold z8
  have h2 : 2 * (n / 2 ^ (m + 1)) * 2 ^ m ≤ n := by
   have : 2 * (n / 2 ^ (m + 1)) * 2 ^ m = (n / 2 ^ (m + 1)) * 2 ^ (m + 1) := by rw [pow_succ]; ring
   rw [this]; exact Nat.div_mul_le_self n _
  have h0 : 2 ^ (M - m + 1) * 2 ^ m = 2 ^ (M + 1) := by rw [← pow_add]; congr 1; omega
  rw [h0]; omega
 exact Nat.lt_of_mul_lt_mul_right h1
private lemma zK (B : ℕ) (S : Finset ℕ) (hS : ∀ m ∈ S, m < B) :
 ∑ m ∈ S, (2 : ℝ) ^ m ≤ (2 : ℝ) ^ B := by
 have h0 : S ⊆ range B := fun m hm => mrm (hS m hm)
 have h1 : ∀ k : ℕ, ∑ m ∈ range k, (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k := fun k => by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ, mul_two]; exact add_le_add_left ih _
 exact (ssn h0 fun _ _ _ => p2n _).trans (h1 B)
private lemma ye (n : ℕ) (hn : 4 ≤ n) :
 let M : ℕ := Nat.log 2 (n + 1); let L : ℝ := log (n : ℝ) / log 2
 2 ≤ M ∧ (2 : ℝ) ^ (M - 1) ≤ (n : ℝ) ∧ (n + 1 : ℕ) < 2 ^ (M + 1) ∧
  (M : ℝ) - 1 ≤ L ∧ L ≤ (M : ℝ) + 1 := by
 intro M L; have h6 : 2 ^ M ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
 have h3 : n + 1 < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 1)
 have h8 : 2 ≤ M := by by_contra hlt; interval_cases M <;> omega
 have h0 : 2 ^ (M - 1) ≤ n := by
  have h1 : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', show M - 1 + 1 = M by omega]
  have h2 : 1 ≤ 2 ^ (M - 1) := n1p; omega
 have h7 : 0 < log 2 := log_pos one_lt_two
 have h4 : (M : ℝ) - 1 ≤ L := by
  rw [le_div_iff₀ h7]
  have h1 : log ((2 : ℝ) ^ (M - 1)) ≤ log (n : ℝ) := log_le_log (p2p _) (by exact_mod_cast h0)
  rwa [log_pow, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at h1
 have h5 : L ≤ (M : ℝ) + 1 := by
  rw [div_le_iff₀ h7]
  have h1 : log (n : ℝ) ≤ log ((2 : ℝ) ^ (M + 1)) :=
   log_le_log (ncp (by omega)) (by exact_mod_cast (show n ≤ 2 ^ (M + 1) by omega))
  rwa [log_pow, Nat.cast_add, Nat.cast_one] at h1
 exact ⟨h8, by exact_mod_cast h0, h3, h4, h5⟩
private lemma zM (n : ℕ) {E : Type*} [AddCommGroup E] (f : ℕ → E) :
 ∑ k ∈ fI 1 n, f k = (∑ k ∈ range (n + 1), f k) - f 0 := by
 have h1 : insert 0 (fI 1 n) = range (n + 1) := by
  ext k; simp only [mem_insert, mem_Icc, mem_range]; omega
 have h0 : (0 : ℕ) ∉ fI 1 n := by simp
 rw [← h1, sum_insert h0, add_sub_cancel_left]
private lemma jhe (r s M : ℕ) (L : ℝ) (h0 : (0 : ℝ) < (M : ℝ)) (h16 : 16 ≤ M)
 (hr : 2 ≤ L) (h7 : 0 < √L) (e9 : L ≤ (M : ℝ) + 1) :
 ∀ k < 2 ^ (M + 1), |(((pC k : ℝ) - L / 2) / (√L / 2)) ^ r *
  (((pC (k ^ 2) : ℝ) - L) / (√L / √2)) ^ s - ((gM r * gM s : ℕ) : ℝ)| ≤
  ((16 : ℝ) ^ (r + s) + ((gM r * gM s : ℕ) : ℝ)) * (M : ℝ) ^ (r + s) := by
 set d := r + s; set hE : ℝ := ((gM r * gM s : ℕ) : ℝ); set f : ℕ → ℝ := fun k =>
  (((pC k : ℝ) - L / 2) / (√L / 2)) ^ r * (((pC (k ^ 2) : ℝ) - L) / (√L / √2)) ^ s
 intro k hk; have ej : (pC k : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast yl (M + 1) k hk
 have hs : k ^ 2 < 2 ^ (2 * (M + 1)) := by
  rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left hk (by omega)
 have hl : (pC (k ^ 2) : ℝ) ≤ ((2 * (M + 1) : ℕ) : ℝ) := by
  exact_mod_cast yl (2 * (M + 1)) (k ^ 2) hs
 have ht : 1 ≤ √L := one_le_sqrt.mpr (by linarith only [hr])
 have hG : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h16
 have hx : |((pC k : ℝ) - L / 2) / (√L / 2)| ≤ 16 * (M : ℝ) := by
  rw [abs_div, aop (half_pos h7)]
  have hY : |(pC k : ℝ) - L / 2| ≤ 2 * (M : ℝ) := by
   have ef : (0 : ℝ) ≤ (pC k : ℝ) := ncn _
   push_cast at ej; rw [abs_le]; constructor <;> linarith only [ef, ej, hr, e9, hG]
  refine ((dlr hY (half_pos h7).le).trans
   (dll (mul_nonneg zero_le_two h0.le) (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith only [ht]))).trans ?_
  linarith only [h0]
 have hy : |((pC (k ^ 2) : ℝ) - L) / (√L / √2)| ≤ 16 * (M : ℝ) := by
  have eg : √2 ≤ 2 := by
   rw [← sqrt_sq zero_le_two]; exact sqrt_le_sqrt (by norm_num)
  rw [abs_div, aop (div_pos h7 (sqrt_pos.mpr two_pos)), div_div_eq_mul_div]
  have hY : |(pC (k ^ 2) : ℝ) - L| ≤ 4 * (M : ℝ) := by
   have ef : (0 : ℝ) ≤ (pC (k ^ 2) : ℝ) := ncn _
   push_cast at hl; rw [abs_le]; constructor <;> linarith only [ef, hl, hr, e9, hG]
  refine (show _ ≤ 4 * (M : ℝ) * 2 / 1 from
   (dlr (mul_le_mul hY eg (sqrt_nonneg _) (mul_nonneg (by norm_num) (ncn M)))
    h7.le).trans
    (dll (mul_nonneg (mul_nonneg zero_le_four (ncn M)) zero_le_two) zero_lt_one ht)).trans ?_
  linarith only [h0]
 have ek : |f k| ≤ (16 : ℝ) ^ d * (M : ℝ) ^ d := by
  dsimp only [f, d]; rw [abs_mul, abs_pow, abs_pow, ← mul_pow, pow_add]
  exact mul_le_mul (ppl (abs_nonneg _) hx r)
   (ppl (abs_nonneg _) hy s) (pow_nonneg (abs_nonneg _) s) (pow_nonneg (by norm_num) r)
 have hH : (1 : ℝ) ≤ (M : ℝ) ^ d := one_le_pow₀ (by linarith only [hG]); have hS : 0 ≤ hE := ncn _
 refine (abs_sub _ _).trans ?_
 dsimp only [f] at ek; rw [aon hS]
 have hle := le_mul_of_one_le_right hS hH; rw [add_mul]; linarith only [ek, hle]

/-- All empirical normalized joint moments of `(B(k), B(k ^ 2))` on `{1, ..., n}` converge as
`n → ∞` to the product of independent standard Gaussian moments `μ_r μ_s`. -/
theorem joint_gaussian_moments_tendsto (r s : ℕ) :
    Filter.Tendsto (normJointMoment r s) Filter.atTop
      (nhds ((stdGaussianMoment r * stdGaussianMoment s : ℕ) : ℝ)) := by
 rw [Metric.tendsto_atTop]; intro ε hε; set d := r + s; set hE : ℝ := ((gM r * gM s : ℕ) : ℝ)
 rcases y8 r s (div_pos hε four_pos) with ⟨hU, hT, e1⟩; have e7 := y7
 rw [Metric.tendsto_atTop] at e7; rcases e7 (1 / (4 * ((d + 3 : ℕ) : ℝ)))
   (one_div_pos.mpr (mul_pos four_pos (ncp (Nat.succ_pos _)))) with ⟨e4, hZ⟩
 obtain ⟨hO, hW⟩ := exists_nat_gt (16 * ((16 : ℝ) ^ d + hE + 1) / ε)
 set hR : ℕ := max (max (2 * hU + 16) e4) (hO + 16); refine ⟨2 ^ hR, fun n hn => ?_⟩
 have h8 : 16 ≤ hR := by
  have : 16 ≤ 2 * hU + 16 := by omega
  exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
 have ea : 4 ≤ n := (n2r ((show 2 ≤ 16 by omega).trans h8)).trans hn
 set M : ℕ := Nat.log 2 (n + 1); set L : ℝ := log (n : ℝ) / log 2
 obtain ⟨_, hV, hN, eb, e9⟩ := ye n ea
 have h9 : hR ≤ M := Nat.le_log_of_pow_le one_lt_two (hn.trans (Nat.le_succ n))
 have h0 : (0 : ℝ) < (M : ℝ) := ncp (by omega); have hb : (0 : ℝ) < (n : ℝ) := ncp (by omega)
 have hr : 2 ≤ L := by
  have h16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h8.trans h9
  linarith only [h16, eb]
 have h7 : 0 < √L := sqrt_pos.mpr (by linarith only [hr]); set K : ℕ := (d + 2) * (Nat.log 2 M + 1)
 have hg : 4 * K < M := by
  have h1 := hZ M (((le_max_right _ _).trans (le_max_left _ _)).trans h9)
  rw [dist_eq, sub_zero, aon (dvn (ncn _) (sqrt_nonneg _))] at h1
  have ee : √(M : ℝ) ≤ (M : ℝ) := by
   refine (show _ ≤ √(M : ℝ) * √(M : ℝ) from
    le_mul_of_one_le_right (sqrt_nonneg _) (one_le_sqrt.mpr (by linarith))).trans_eq ?_
   exact mul_self_sqrt h0.le
  have h2 : ((Nat.log 2 M + 1 : ℕ) : ℝ) / (M : ℝ) < 1 / (4 * ((d + 3 : ℕ) : ℝ)) :=
   lt_of_le_of_lt (dll (ncn _) (sqrt_pos.mpr h0) ee) h1
  have h3 := (div_lt_iff₀ h0).mp h2
  have h4 : 4 * (K : ℝ) < (M : ℝ) := by
   have ei : (0 : ℝ) < 4 * ((d + 3 : ℕ) : ℝ) := mul_pos four_pos (ncp (Nat.succ_pos _))
   have h5 : 4 * ((d + 3 : ℕ) : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) < (M : ℝ) := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ ei, mul_comm] at h3; exact h3
   have er : 4 * (K : ℝ) < 4 * ((d + 3 : ℕ) : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
    dsimp only [K]
    have : 4 * ((d + 2) * (Nat.log 2 M + 1)) < 4 * (d + 3) * (Nat.log 2 M + 1) := by
     rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos _)
    exact_mod_cast this
   linarith
  exact_mod_cast h4
 set f : ℕ → ℝ := fun k =>
  (((pC k : ℝ) - L / 2) / (√L / 2)) ^ r * (((pC (k ^ 2) : ℝ) - L) / (√L / √2)) ^ s
 have he := jhe r s M L h0 (h8.trans h9) hr h7 e9
 have hd : normJointMoment r s n - hE = (n : ℝ)⁻¹ * ((∑ m ∈ zH (M + 1) (n + 1),
  ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)) - (f 0 - hE)) := by
  have hu : ∀ k : ℕ, (((pC k : ℝ) - log (n : ℝ) / (2 * log 2)) / (√(log (n : ℝ) / log 2) / 2)) ^ r *
   (((pC (k ^ 2) : ℝ) - log (n : ℝ) / log 2) /
    (√(log (n : ℝ) / log 2) / √2)) ^ s = f k := fun k => by
   dsimp only [f, L]; congr 3; ring
  unfold normJointMoment; simp_rw [hu]
  have ho : (fI 1 n).card = n := by simp
  have h1 : (n : ℝ)⁻¹ * (∑ k ∈ fI 1 n, f k) - hE = (n : ℝ)⁻¹ * (∑ k ∈ fI 1 n, (f k - hE)) := by
   rw [sum_sub_distrib, sum_const, ho, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hb.ne']
  rw [h1, zM n (fun k => f k - hE), y9 (M + 1) (n + 1) hN (fun k => f k - hE)]
 set B := zH (M + 1) (n + 1); set hL := B.filter (fun m => M - K ≤ m)
 set hJ := B.filter (fun m => ¬ (M - K ≤ m))
 have hh := (sfn B (fun m => M - K ≤ m)
  (fun m => ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE))).symm
 have e2 : |∑ m ∈ hL, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)| ≤
  (ε / 4) * ((n : ℝ) + 1) := by
  have hQ : ∀ m ∈ hL,
   |∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)| ≤ (ε / 4) * (2 : ℝ) ^ m := by
   intro m hm; have e3 : m ∈ B := (mfp hm).1; have hD : M - K ≤ m := (mfp hm).2
   have hM : m ≤ M := Nat.lt_succ_iff.mp (mrp (mfp e3).1)
   have hf : hU ≤ m := by
    have : 2 * hU + 16 ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans h9; omega
   have hq : Nat.log 2 M ≤ Nat.log 2 m + 1 := by
    have hv : M < 2 ^ (Nat.log 2 m + 2) := calc
     M ≤ 2 * m := by omega
     _ < 2 * 2 ^ (Nat.log 2 m + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self one_lt_two m) (by omega)
     _ = 2 ^ (Nat.log 2 m + 2) := by rw [pow_succ]; ring
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hv)
   set Km : ℕ := M - m + 1
   have ec : Km ≤ 2 * (r + s + 4) * (Nat.log 2 m + 1) := by
    refine (show Km ≤ K + 1 by omega).trans ?_
    dsimp only [K, d]
    have h1 := Nat.mul_le_mul_left (r + s + 2) (show Nat.log 2 M + 1 ≤ 2 * (Nat.log 2 m + 1) by
     omega)
    have h2 := Nat.mul_le_mul_right (Nat.log 2 m + 1)
     (show 2 * (r + s + 2) + 2 ≤ 2 * (r + s + 4) by omega)
    have h3 : (2 * (r + s + 2) + 2) * (Nat.log 2 m + 1) =
     (r + s + 2) * (2 * (Nat.log 2 m + 1)) + 2 * (Nat.log 2 m + 1) := by ring
    omega
   have hP := zV M (n + 1) m hN hM
   have ed : (m : ℝ) / 2 ≤ L := by
    have hm1 : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
    have hm2 : (64 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hT.trans hf); linarith only [hm1, hm2, eb]
   have hi : |L - (m : ℝ)| ≤ ((Km + 4 : ℕ) : ℝ) := by
    have ep : (M : ℝ) - (m : ℝ) = ((M - m : ℕ) : ℝ) := (Nat.cast_sub hM).symm
    have hF : ((M - m : ℕ) : ℝ) + 1 = (Km : ℝ) := by dsimp only [Km]; push_cast; rfl
    push_cast; rw [abs_le]; constructor <;> linarith only [ep, hF, eb, e9, ncn (M - m)]
   have hp := e1 m Km (z8 (n + 1) m) L hf ec hP ed hi
   have hw : ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), f (z8 (n + 1) m * 2 ^ m + k)) - hE =
    ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hz : (2 : ℝ) ^ m ≠ 0 := (p2p _).ne'
    field_simp [hz]
   rw [hw, abs_mul, aop (inv_pos.mpr (p2p m)), inv_mul_lt_iff₀ (p2p m)] at hp
   exact hp.le.trans_eq (mul_comm _ _)
  refine ((abs_sum_le_sum_abs _ _).trans (sls hQ)).trans ?_
  refine (show _ = (ε / 4) * ∑ m ∈ hL, (2 : ℝ) ^ m from (mul_sum _ _ _).symm).trans_le ?_
  refine (show _ ≤ (ε / 4) * ∑ m ∈ B, (2 : ℝ) ^ m from mll
    (ssn (filter_subset _ _) fun _ _ _ => p2n _) (div_pos hε four_pos).le).trans_eq ?_
  have hc : (∑ m ∈ B, (2 ^ m : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
   exact_mod_cast yx (M + 1) (n + 1) hN
  push_cast at hc; rw [hc]
 have ha : ((2 : ℝ) ^ K)⁻¹ ≤ ((M : ℝ) ^ (d + 2))⁻¹ := by
  refine iva (pow_pos h0 _) ?_
  have eh : (M : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 M + 1) := by
   exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two M).le
  refine (show _ ≤ ((2 : ℝ) ^ (Nat.log 2 M + 1)) ^ (d + 2) from ppl h0.le eh _).trans_eq ?_
  dsimp only [K]; rw [← pow_mul, mul_comm]
 have h6 : 2 * (((16 : ℝ) ^ d + hE) / (M : ℝ)) < ε / 8 := by
  have hX : (hO : ℝ) < (M : ℝ) := by
   have : hO + 16 ≤ M := (le_max_right _ _).trans h9; exact_mod_cast (show hO < M by omega)
  have hnm : 0 < (16 : ℝ) ^ d + hE + 1 := add_pos_of_nonneg_of_pos
   (add_nonneg (pow_nonneg (by norm_num) d) (ncn _)) zero_lt_one
  have hK : (0 : ℝ) < (hO : ℝ) := lt_trans (div_pos (mul_pos (by norm_num) hnm) hε) hW
  refine (mlt (lt_of_le_of_lt (dlr (by linarith only) h0.le)
   (div_lt_div_of_pos_left hnm hK hX)) zero_lt_two).trans ?_
  have h1 := (div_lt_iff₀ hε).mp hW; rw [← mul_div_assoc, div_lt_iff₀ hK]; linarith only [h1]
 have e8 : (n : ℝ)⁻¹ * |∑ m ∈ hJ, ∑ k ∈ range (2 ^ m),
  (f (z8 (n + 1) m * 2 ^ m + k) - hE)| < ε / 8 := by
  have e0 : 0 ≤ ((16 : ℝ) ^ d + hE) * (M : ℝ) ^ d :=
   mul_nonneg (add_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) d) (ncn _))
    (pow_nonneg (ncn M) d)
  have hA : |∑ m ∈ hJ, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)| ≤
   (2 : ℝ) ^ (M - K) * (((16 : ℝ) ^ d + hE) * (M : ℝ) ^ d) := by
   have hQ : ∀ m ∈ hJ, |∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)| ≤
    (2 : ℝ) ^ m * (((16 : ℝ) ^ d + hE) * (M : ℝ) ^ d) := by
    intro m hm; have e3 : m ∈ B := (mfp hm).1; have hM : m ≤ M := Nat.lt_succ_iff.mp
     (mrp (mfp e3).1)
    have hP := zV M (n + 1) m hN hM; refine (abs_sum_le_sum_abs _ _).trans
     ((sls fun k hk => he _ ?_).trans ?_)
    · have el := mrp hk
      have : (z8 (n + 1) m + 1) * 2 ^ m ≤ 2 ^ (M - m + 1) * 2 ^ m := Nat.mul_le_mul_right _ hP
      rw [← pow_add, show M - m + 1 + m = M + 1 by omega, add_mul, one_mul] at this; omega
    · rw [sum_const, card_range, nsmul_eq_mul]; dsimp only [d, hE]; push_cast; rfl
   refine ((abs_sum_le_sum_abs _ _).trans (sls hQ)).trans ?_
   refine ((sum_mul _ _ _).symm).trans_le ?_
   exact mlr (zK (M - K) hJ fun m hm => by have := (mfp hm).2; omega) e0
  have hB : (n : ℝ)⁻¹ * (2 : ℝ) ^ (M - K) ≤ 2 * ((2 : ℝ) ^ K)⁻¹ := by
   exact (mlr (iva (p2p _) hV) (p2n _)).trans_eq (p2s (by omega) (by omega))
  have hI : ((M : ℝ) ^ (d + 2))⁻¹ * (M : ℝ) ^ d ≤ (M : ℝ)⁻¹ := by
   rw [pow_add, mul_inv, mul_comm ((M : ℝ) ^ d)⁻¹, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d h0.ne'), mul_one]
   have e5 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
   exact iva h0 (by simpa only [sq] using le_mul_of_one_le_right h0.le e5)
  refine (show _ ≤ (2 * ((2 : ℝ) ^ K)⁻¹) * (((16 : ℝ) ^ d + hE) * (M : ℝ) ^ d) by
   exact (mll hA (ivn hb.le)).trans
    ((mul_assoc _ _ _).symm.trans_le (mlr hB e0))).trans_lt ?_
  refine (show _ ≤ (2 * ((M : ℝ) ^ (d + 2))⁻¹) * (((16 : ℝ) ^ d + hE) * (M : ℝ) ^ d) from
   mlr (mll ha zero_le_two)
    (mul_nonneg (add_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) d) (ncn _))
     (pow_nonneg (ncn M) d))).trans_lt ?_
  refine (show _ = 2 * ((16 : ℝ) ^ d + hE) * (((M : ℝ) ^ (d + 2))⁻¹ * (M : ℝ) ^ d) by
   ring).trans_lt ?_
  refine (show _ ≤ 2 * (((16 : ℝ) ^ d + hE) / (M : ℝ)) by
   have e0 : 0 ≤ 2 * ((16 : ℝ) ^ d + hE) := mul_nonneg zero_le_two
    (add_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) d) (ncn _))
   rw [← mul_div_assoc, div_eq_mul_inv]; exact mll hI e0).trans_lt ?_
  exact h6
 have em : (n : ℝ)⁻¹ * |f 0 - hE| < ε / 8 := by
  have h1 : (n : ℝ)⁻¹ ≤ 2 * ((2 : ℝ) ^ K)⁻¹ := by
   have : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (M - 1) := p2r (by omega)
   refine (show _ ≤ ((2 : ℝ) ^ (M - 1))⁻¹ from iva (p2p _) hV).trans ?_
   refine (show _ ≤ ((2 : ℝ) ^ K)⁻¹ from iva (p2p K) this).trans ?_
   linarith only [p2i K]
  have hI : ((M : ℝ) ^ (d + 2))⁻¹ * (M : ℝ) ^ d ≤ (M : ℝ)⁻¹ := by
   rw [pow_add, mul_inv, mul_comm ((M : ℝ) ^ d)⁻¹, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d h0.ne'), mul_one]
   have e5 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
   exact iva h0 (by simpa only [sq] using le_mul_of_one_le_right h0.le e5)
  refine (show _ ≤ (2 * ((M : ℝ) ^ (d + 2))⁻¹) * (((16 : ℝ) ^ d + hE) * (M : ℝ) ^ d) from
   mul_le_mul (h1.trans (mll ha zero_le_two))
    (he 0 (n2p _)) (abs_nonneg _) (mul_nonneg zero_le_two (ivn (pow_nonneg h0.le _)))).trans_lt ?_
  refine (show _ = 2 * ((16 : ℝ) ^ d + hE) * (((M : ℝ) ^ (d + 2))⁻¹ * (M : ℝ) ^ d) by
   ring).trans_lt ?_
  refine (show _ ≤ 2 * (((16 : ℝ) ^ d + hE) / (M : ℝ)) by
   have e0 : 0 ≤ 2 * ((16 : ℝ) ^ d + hE) := mul_nonneg zero_le_two
    (add_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) d) (ncn _))
   rw [← mul_div_assoc, div_eq_mul_inv]; exact mll hI e0).trans_lt ?_
  exact h6
 have e6 : (n : ℝ)⁻¹ * |∑ m ∈ hL, ∑ k ∈ range (2 ^ m),
  (f (z8 (n + 1) m * 2 ^ m + k) - hE)| ≤ ε / 2 := by
  have hY : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
   have h4n : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ea; linarith only [h4n]
  refine (mll (e2.trans (mll hY (div_pos hε zero_lt_four).le)) (ivn hb.le)).trans_eq ?_
  rw [show (ε / 4) * (2 * (n : ℝ)) = (n : ℝ) * (ε / 2) by ring, inv_mul_cancel_left₀ hb.ne']
 rw [dist_eq, hd, hh, abs_mul, aop (inv_pos.mpr hb)]
 have hC : |(∑ m ∈ hL, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)) +
  (∑ m ∈ hJ, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)) - (f 0 - hE)| ≤
  |∑ m ∈ hL, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)| +
  |∑ m ∈ hJ, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)| + |f 0 - hE| := by
  have s1 := abs_sub ((∑ m ∈ hL, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)) +
   ∑ m ∈ hJ, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE)) (f 0 - hE)
  have s2 := abs_add_le
   (∑ m ∈ hL, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE))
   (∑ m ∈ hJ, ∑ k ∈ range (2 ^ m), (f (z8 (n + 1) m * 2 ^ m + k) - hE))
  linarith only [s1, s2]
 have hCm := mll hC (ivn (ncn n)); rw [mul_add, mul_add] at hCm; linarith only [hCm, e6, e8, em, hε]
private lemma yY (N : ℕ) (x : ℝ) :
 ‖cE ((x : ℂ) * cI) - ∑ j ∈ range N, ((x : ℂ) * cI) ^ j / (j.factorial : ℂ)‖ ≤
  |x| ^ N / (N.factorial : ℝ) := by
 have ha : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → ‖cE ((t : ℂ) * cI) -
  ∑ j ∈ range n, ((t : ℂ) * cI) ^ j / (j.factorial : ℂ)‖ ≤ t ^ n / (n.factorial : ℝ) := by
  intro n; induction n with
  | zero => intro t _; simp [Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
   intro t ht
   set g : ℝ → ℂ := fun u => cE ((u : ℂ) * cI) -
    ∑ j ∈ range (n + 1), ((u : ℂ) * cI) ^ j / (j.factorial : ℂ)
   set g' : ℝ → ℂ := fun u => cI * (cE ((u : ℂ) * cI) -
    ∑ j ∈ range n, ((u : ℂ) * cI) ^ j / (j.factorial : ℂ))
   have h4 : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u => by
    have he : HasDerivAt (fun s : ℝ => cE ((s : ℂ) * cI))
     (cE ((u : ℂ) * cI) * cI) u := by
     simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const cI).cexp
    have h5 : ∀ j : ℕ, HasDerivAt
     (fun s : ℝ => ((s : ℂ) * cI) ^ j / (j.factorial : ℂ))
     ((j : ℂ) * ((u : ℂ) * cI) ^ (j - 1) * cI / (j.factorial : ℂ)) u := fun j => by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const cI).pow j
      simpa [mul_assoc] using h1.div_const (j.factorial : ℂ)
    have h8 : HasDerivAt
     (fun s : ℝ => ∑ j ∈ range (n + 1), ((s : ℂ) * cI) ^ j / (j.factorial : ℂ))
     (∑ j ∈ range n, cI * (((u : ℂ) * cI) ^ j / (j.factorial : ℂ))) u := by
     refine (HasDerivAt.fun_sum (u := range (n + 1)) (fun j _ => h5 j)).congr_deriv ?_
     rw [sum_range_succ']
     simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
     refine scg rfl fun j _ => ?_
     rw [Nat.factorial_succ, Nat.cast_mul]
     have h1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
     have h2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
     field_simp [h1, h2]
    refine (he.sub h8).congr_deriv ?_
    dsimp only [g']; rw [← mul_sum]; ring
   have hb : g 0 = 0 := by
    change cE (((0 : ℝ) : ℂ) * cI) -
     ∑ j ∈ range (n + 1), (((0 : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ) = 0
    rw [sum_range_succ']; simp [zero_pow (Nat.succ_ne_zero _)]
   have h3 : Continuous g' := continuous_const.mul
    ((Complex.continuous_exp.comp (by fun_prop)).sub
     (continuous_finsetSum _ fun j _ => by fun_prop))
   have h9 : g t = ∫ u in (0 : ℝ)..t, g' u := by
    have := integral_eq_sub_of_hasDerivAt
     (fun u _ => h4 u) (h3.intervalIntegrable 0 t)
    rw [hb, sub_zero] at this; exact this.symm
   have h0 : IntervalIntegrable (fun u : ℝ => u ^ n / (n.factorial : ℝ)) volume 0 t :=
    (by fun_prop : Continuous fun u : ℝ => u ^ n / (n.factorial : ℝ)).intervalIntegrable 0 t
   have h6 : ∫ u in (0 : ℝ)..t, u ^ n / (n.factorial : ℝ) =
    t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have hd : ∀ u : ℝ, HasDerivAt (fun s : ℝ => s ^ (n + 1) / ((n + 1).factorial : ℝ))
     (u ^ n / (n.factorial : ℝ)) u := fun u => by
     refine ((hasDerivAt_pow (n + 1) u).div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
     rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
     have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := (ncp (Nat.succ_pos n)).ne'
     have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
     field_simp [h1, h2]
    rw [integral_eq_sub_of_hasDerivAt (fun u _ => hd u) h0]
    simp [zero_pow (Nat.succ_ne_zero n)]
   change ‖g t‖ ≤ _; rw [h9, ← h6]
   refine (intervalIntegral.norm_integral_le_integral_norm ht).trans
    (integral_mono_on ht (h3.norm.intervalIntegrable 0 t) h0 fun u hu => ?_)
   dsimp only [g']; rw [norm_mul, Complex.norm_I, one_mul]; exact ih hu.1
 rcases le_total 0 x with hx | hx
 · rw [aon hx]; exact ha N hx
 · rw [abs_of_nonpos hx]
   have h7 : star (cE ((x : ℂ) * cI) - ∑ j ∈ range N, ((x : ℂ) * cI) ^ j / (j.factorial : ℂ)) =
    cE (((-x : ℝ) : ℂ) * cI) - ∑ j ∈ range N, (((-x : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ) := by
    change (starRingEnd ℂ) _ = _; rw [map_sub, ← Complex.exp_conj, map_sum]
    simp [Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg]
   rw [← norm_star, h7]; exact ha N (neg_nonneg.mpr hx)
private lemma wk (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
 |rexp (-y) - ∑ l ∈ range N, (-y) ^ l / (l.factorial : ℝ)| ≤ y ^ N / (N.factorial : ℝ) := by
 induction N generalizing y with
 | zero =>
  simp only [range_zero, sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
   Nat.cast_one, div_one, aop (exp_pos _)]
  exact exp_le_one_iff.mpr (by linarith)
 | succ N ih =>
  set g : ℝ → ℝ := fun u => rexp (-u) - ∑ l ∈ range (N + 1), (-u) ^ l / (l.factorial : ℝ)
  set g' : ℝ → ℝ := fun u => -(rexp (-u) - ∑ l ∈ range N, (-u) ^ l / (l.factorial : ℝ))
  have h4 : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u => by
   have he : HasDerivAt (fun s : ℝ => rexp (-s)) (-rexp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
   have h5 : ∀ l : ℕ, HasDerivAt (fun s : ℝ => (-s) ^ l / (l.factorial : ℝ))
    (-(l : ℝ) * (-u) ^ (l - 1) / (l.factorial : ℝ)) u := fun l => by
    simpa [mul_comm, mul_assoc, neg_mul] using
     ((hasDerivAt_neg u).pow l).div_const (l.factorial : ℝ)
   have h7 : HasDerivAt (fun s : ℝ => ∑ l ∈ range (N + 1), (-s) ^ l / (l.factorial : ℝ))
    (-(∑ l ∈ range N, (-u) ^ l / (l.factorial : ℝ))) u := by
    refine (HasDerivAt.fun_sum (u := range (N + 1)) (fun l _ => h5 l)).congr_deriv ?_
    rw [sum_range_succ', ← sum_neg_distrib]
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
    refine scg rfl fun l _ => ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := (ncp (Nat.succ_pos l)).ne'
    have h2 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    field_simp [h1, h2]
   exact (he.sub h7).congr_deriv (by dsimp only [g']; ring)
  have h9 : g 0 = 0 := by
   change rexp (-(0 : ℝ)) - ∑ l ∈ range (N + 1), (-(0 : ℝ)) ^ l / (l.factorial : ℝ) = 0
   rw [sum_range_succ']; simp [zero_pow (Nat.succ_ne_zero _)]
  have h3 : Continuous g' := by dsimp only [g']; fun_prop
  have h0 : IntervalIntegrable (fun u : ℝ => u ^ N / (N.factorial : ℝ)) volume 0 y :=
   (by fun_prop : Continuous fun u : ℝ => u ^ N / (N.factorial : ℝ)).intervalIntegrable 0 y
  have h8 : g y = ∫ u in (0 : ℝ)..y, g' u := by
   have := integral_eq_sub_of_hasDerivAt
    (fun u _ => h4 u) (h3.intervalIntegrable 0 y)
   rw [h9, sub_zero] at this; exact this.symm
  have h6 : ∫ u in (0 : ℝ)..y, u ^ N / (N.factorial : ℝ) =
   y ^ (N + 1) / ((N + 1).factorial : ℝ) := by
   have hd : ∀ u : ℝ, HasDerivAt (fun s : ℝ => s ^ (N + 1) / ((N + 1).factorial : ℝ))
    (u ^ N / (N.factorial : ℝ)) u := fun u => by
    refine ((hasDerivAt_pow (N + 1) u).div_const ((N + 1).factorial : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := (ncp (Nat.succ_pos N)).ne'
    have h2 : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    field_simp [h1, h2]
   rw [integral_eq_sub_of_hasDerivAt (fun u _ => hd u) h0]
   simp [zero_pow (Nat.succ_ne_zero N)]
  change |g y| ≤ _; rw [h8, ← h6]; exact (intervalIntegral.norm_integral_le_integral_norm hy).trans
   (integral_mono_on hy (h3.norm.intervalIntegrable 0 y) h0
    fun u hu => by dsimp only [g']; rw [norm_eq_abs, abs_neg]; exact ih hu.1)
private lemma zB (l : ℕ) : gM (2 * l + 1) = 0 := by
 induction l with
 | zero => rfl
 | succ l ih => simp [Nat.mul_succ, stdGaussianMoment, ih]
private lemma zt (l : ℕ) :
 (2 : ℝ) ^ l * (l.factorial : ℝ) * (gM (2 * l) : ℝ) = ((2 * l).factorial : ℝ) := by
 induction l with
 | zero => simp [stdGaussianMoment]
 | succ l ih =>
  have h1 : 2 * (l + 1) = 2 * l + 2 := by ring
  unfold gM
  rw [h1, stdGaussianMoment, pow_succ, Nat.factorial_succ, Nat.factorial_succ (2 * l + 1),
   Nat.factorial_succ (2 * l)]
  push_cast; rw [← ih]; ring
private lemma wN (j : ℕ) :
 ∑ a ∈ range (j + 1), (Nat.choose j a : ℝ) * (-1 : ℝ) ^ a * ((√2)⁻¹) ^ (j - a) *
  ((gM a * gM (j - a) : ℕ) : ℝ) = (√(3 / 2 : ℝ)) ^ j * (gM j : ℝ) := by
 rcases Nat.even_or_odd' j with ⟨l, rfl | rfl⟩
 · have h0 : ∑ a ∈ range (2 * l + 1), (Nat.choose (2 * l) a : ℝ) * (-1 : ℝ) ^ a *
    ((√2)⁻¹) ^ (2 * l - a) * ((gM a * gM (2 * l - a) : ℕ) : ℝ) =
    ∑ b ∈ range (l + 1), (Nat.choose (2 * l) (2 * b) : ℝ) * (-1 : ℝ) ^ (2 * b) *
     ((√2)⁻¹) ^ (2 * (l - b)) * ((gM (2 * b) * gM (2 * (l - b)) : ℕ) : ℝ) := by
    rw [← sfn (range (2 * l + 1)) Even]
    have h1 : ∑ a ∈ (range (2 * l + 1)).filter (fun a => ¬ Even a),
     (Nat.choose (2 * l) a : ℝ) * (-1 : ℝ) ^ a * ((√2)⁻¹) ^ (2 * l - a) *
     ((gM a * gM (2 * l - a) : ℕ) : ℝ) = 0 :=
     sum_eq_zero fun a ha => by rcases Nat.not_even_iff_odd.mp (mfp ha).2 with ⟨c, rfl⟩; simp [zB]
    rw [h1, add_zero]
    have h4 : (range (2 * l + 1)).filter Even = (range (l + 1)).image (fun b => 2 * b) := by
     ext a; simp only [mem_filter, mem_range, mem_image]; constructor
     · rintro ⟨hlt, ⟨b, rfl⟩⟩; exact ⟨b, by omega, by ring⟩
     · rintro ⟨b, hlt, rfl⟩; exact ⟨by omega, ⟨b, by ring⟩⟩
    rw [h4, sum_image fun hg _ hj _ h => by omega]
    refine scg rfl fun b hb => ?_
    have : 2 * l - 2 * b = 2 * (l - b) := by have := mrp hb; omega
    rw [this]
   rw [h0]
   have h2 : ∀ b ∈ range (l + 1), (Nat.choose (2 * l) (2 * b) : ℝ) * (-1 : ℝ) ^ (2 * b) *
    ((√2)⁻¹) ^ (2 * (l - b)) * ((gM (2 * b) * gM (2 * (l - b)) : ℕ) : ℝ) =
    ((Nat.choose l b : ℝ) * (1 : ℝ) ^ b * ((2 : ℝ)⁻¹) ^ (l - b)) * (gM (2 * l) : ℝ) := by
    intro b hb; have he : b ≤ l := Nat.lt_succ_iff.mp (mrp hb)
    have h5 : (-1 : ℝ) ^ (2 * b) = 1 := by rw [pow_mul]; norm_num
    have hf : ((√2)⁻¹) ^ (2 * (l - b)) = ((2 : ℝ)⁻¹) ^ (l - b) := by
     rw [pow_mul, inv_pow, sq_sqrt zero_le_two]
    have h6 : (Nat.choose (2 * l) (2 * b) : ℝ) * ((2 * b).factorial : ℝ) *
     ((2 * (l - b)).factorial : ℝ) = ((2 * l).factorial : ℝ) := by
     have := Nat.choose_mul_factorial_mul_factorial (show 2 * b ≤ 2 * l by omega)
     rw [show 2 * l - 2 * b = 2 * (l - b) by omega] at this; exact_mod_cast this
    have h7 : (Nat.choose l b : ℝ) * (b.factorial : ℝ) * ((l - b).factorial : ℝ) =
     (l.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial he
    have h3 : (Nat.choose (2 * l) (2 * b) : ℝ) * ((gM (2 * b) * gM (2 * (l - b)) : ℕ) : ℝ) =
     (Nat.choose l b : ℝ) * (gM (2 * l) : ℝ) := by
     have h8 : (2 : ℝ) ^ l * (b.factorial : ℝ) * ((l - b).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (p2p l).ne' (ncp (Nat.factorial_pos b)).ne')
       (ncp (Nat.factorial_pos _)).ne'
     apply mul_right_cancel₀ h8
     have hh : (2 : ℝ) ^ l = (2 : ℝ) ^ b * (2 : ℝ) ^ (l - b) := by
      rw [← pow_add, Nat.add_sub_of_le he]
     push_cast
     refine (show _ = (Nat.choose (2 * l) (2 * b) : ℝ) * ((2 : ℝ) ^ b * (b.factorial : ℝ) * (gM (2 *
      b) : ℝ)) * ((2 : ℝ) ^ (l - b) * ((l - b).factorial : ℝ) * (gM (2 * (l - b)) : ℝ)) by
      rw [hh]; ring).trans ?_
     refine (show _ = ((2 * l).factorial : ℝ) by rw [zt, zt, h6]).trans ?_
     refine (show _ = (2 : ℝ) ^ l * ((Nat.choose l b : ℝ) * (b.factorial : ℝ) * ((l - b).factorial :
      ℝ)) * (gM (2 * l) : ℝ) by
      rw [h7, zt]).trans ?_
     ring
    rw [h5, mul_one, hf, one_pow, mul_one, mul_right_comm, h3]; ring
   rw [sum_congr rfl h2, ← sum_mul]
   have h9 : ∑ b ∈ range (l + 1),
    (Nat.choose l b : ℝ) * (1 : ℝ) ^ b * ((2 : ℝ)⁻¹) ^ (l - b) = (3 / 2 : ℝ) ^ l := by
    have := (add_pow (1 : ℝ) ((2 : ℝ)⁻¹) l).symm; convert this using 1
    · exact scg rfl fun b _ => by ring
    · norm_num
   rw [h9, pow_mul, sq_sqrt (by norm_num)]
 · rw [zB, Nat.cast_zero, mul_zero]
   refine sum_eq_zero fun a ha => ?_
   have hk : a ≤ 2 * l + 1 := Nat.lt_succ_iff.mp (mrp ha)
   rcases Nat.even_or_odd' a with ⟨c, rfl | rfl⟩
   · have : 2 * l + 1 - 2 * c = 2 * (l - c) + 1 := by omega
     simp [this, zB]
   · simp [zB]
private lemma yAhw (A ε : ℝ) (hA : 0 < A) (M : ℕ)
 (h : ((2 * π * √6 * A) ^ 2) ^ M / (M.factorial : ℝ) < ε / 6) :
 (2 * π * A) ^ (2 * M) / ((2 * M).factorial : ℝ) *
  ((3 / 2 : ℝ) ^ M * (gM (2 * M) : ℝ) + 1) < ε / 3 := by
 set hz : ℝ := 2 * π * √6 * A
 have hV : (3 / 2 : ℝ) ^ M * (gM (2 * M) : ℝ) / ((2 * M).factorial : ℝ) =
  (3 / 4 : ℝ) ^ M / (M.factorial : ℝ) := by
  have hS := zt M
  have hH : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_div_iff hH hN, ← hS, show (3 / 4 : ℝ) = (3 / 2 : ℝ) * (2 : ℝ)⁻¹ by norm_num,
   mul_pow, inv_pow]
  have hg : (2 : ℝ) ^ M ≠ 0 := (p2p _).ne'
  field_simp [hg]
 have hp : 1 ≤ (3 / 2 : ℝ) ^ M * (gM (2 * M) : ℝ) := by
  have hh : ∀ l : ℕ, 1 ≤ gM (2 * l) := fun l => by
   induction l with
   | zero => simp [stdGaussianMoment]
   | succ l ihl =>
    unfold gM; rw [show 2 * (l + 1) = 2 * l + 2 by ring, stdGaussianMoment]
    exact Nat.mul_pos (by omega) ihl
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast hh M)
 have hC : (2 * π * A) ^ (2 * M) / ((2 * M).factorial : ℝ) *
  (2 * ((3 / 2 : ℝ) ^ M * (gM (2 * M) : ℝ))) =
  2 * ((3 * π ^ 2 * A ^ 2) ^ M / (M.factorial : ℝ)) := by
  have h1 : (2 * π * A) ^ (2 * M) / ((2 * M).factorial : ℝ) *
   (2 * ((3 / 2 : ℝ) ^ M * (gM (2 * M) : ℝ))) = 2 * (((2 * π * A) ^ (2 * M) *
    ((3 / 2 : ℝ) ^ M * (gM (2 * M) : ℝ) / ((2 * M).factorial : ℝ)))) := by
   ring
  rw [h1, hV, pow_mul, ← mul_div_assoc, ← mul_pow]; congr 3; ring
 have hy : 3 * π ^ 2 * A ^ 2 ≤ hz ^ 2 := by
  dsimp only [hz]; rw [mul_pow, mul_pow, sq_sqrt (by norm_num)]; linarith [sq_nonneg (π * A)]
 refine (show _ ≤ (2 * π * A) ^ (2 * M) / ((2 * M).factorial : ℝ) * (2 * ((3 / 2 : ℝ) ^ M * (gM (2
  * M) : ℝ))) from mll (by linarith) (by positivity)).trans_lt ?_
 refine (show _ = 2 * ((3 * π ^ 2 * A ^ 2) ^ M / (M.factorial : ℝ)) from hC).trans_lt ?_
 refine (show _ ≤ 2 * ((hz ^ 2) ^ M / (M.factorial : ℝ)) from mll
   (dlr (ppl (by positivity) hy M) (by positivity)) zero_le_two).trans_lt ?_
 linarith
private lemma yAh3 (A u ε : ℝ) (M : ℕ) (h0 : |u| ≤ A)
 (hx : (3 * π ^ 2 * A ^ 2) ^ M / (M.factorial : ℝ) < ε / 3) :
 ‖(∑ j ∈ range (2 * M), (((2 * π * u : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ) *
  (((√(3 / 2 : ℝ)) ^ j * (gM j : ℝ) : ℝ) : ℂ)) - (rexp (-3 * π ^ 2 * u ^ 2) : ℂ)‖ < ε / 3 := by
 set hB : ℝ := 3 * π ^ 2 * A ^ 2
 set ht : ℂ := ∑ j ∈ range (2 * M), (((2 * π * u : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ) *
  (((√(3 / 2 : ℝ)) ^ j * (gM j : ℝ) : ℝ) : ℂ)
 have e4 : ht = ((∑ l ∈ range M, (-(3 * π ^ 2 * u ^ 2)) ^ l / (l.factorial : ℝ) : ℝ) : ℂ) := by
  dsimp only [ht]
  have h7 : ∀ n : ℕ, ∑ j ∈ range (2 * n), (((2 * π * u : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ) *
    (((√(3 / 2 : ℝ)) ^ j * (gM j : ℝ) : ℝ) : ℂ) =
   ((∑ l ∈ range n, (-(3 * π ^ 2 * u ^ 2)) ^ l / (l.factorial : ℝ) : ℝ) : ℂ) := by
   intro n; induction n with
   | zero => simp
   | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ,
     sum_range_succ, ih, zB, Nat.cast_zero, mul_zero,
     Complex.ofReal_zero, mul_zero, add_zero, sum_range_succ, Complex.ofReal_add]
    congr 1
    have hS := zt n
    have hI : (cI : ℂ) ^ (2 * n) = ((-1 : ℝ) : ℂ) ^ n := by
     rw [pow_mul, Complex.I_sq]; push_cast; rfl
    rw [mul_pow, hI, pow_mul (√(3 / 2 : ℝ)), sq_sqrt (by norm_num), pow_mul ((2 * π * u : ℝ) : ℂ)]
    have e2 : ((2 * π * u : ℝ) ^ 2) ^ n * (-1 : ℝ) ^ n *
     ((3 / 2 : ℝ) ^ n * (gM (2 * n) : ℝ)) / ((2 * n).factorial : ℝ) =
     (-(3 * π ^ 2 * u ^ 2)) ^ n / (n.factorial : ℝ) := by
     have hH : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
     have hN : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
     rw [div_eq_div_iff hH hN, ← hS]
     have : (-(3 * π ^ 2 * u ^ 2)) ^ n * (2 : ℝ) ^ n =
      ((2 * π * u) ^ 2) ^ n * (-1 : ℝ) ^ n * (3 / 2 : ℝ) ^ n := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
     linear_combination (n.factorial : ℝ) * (gM (2 * n) : ℝ) * this.symm
    rw [← e2]; push_cast; ring
  exact h7 M
 rw [e4, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, abs_sub_comm,
  show -3 * π ^ 2 * u ^ 2 = -(3 * π ^ 2 * u ^ 2) by ring]
 have hX : 3 * π ^ 2 * u ^ 2 ≤ hB := by
  dsimp only [hB]; have e5 : u ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact ppl (abs_nonneg u) h0 2
  exact mll e5 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg π))
 exact ((wk M (by positivity)).trans (dlr (ppl (by positivity) hX M) (by positivity))).trans_lt hx
private lemma yA (A : ℝ) (hA : 0 < A) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
 ∃ hF : ℕ, 1 ≤ hF ∧ ∀ (m P : ℕ) (u : ℝ), hF ≤ m → P < 2 ^ K → u ∈ Icc (-A) A →
  ‖pE m P (-2 * u / √(m : ℝ)) (u / √(m : ℝ)) - (rexp (-3 * π ^ 2 * u ^ 2) : ℂ)‖ < ε := by
 set hB : ℝ := 3 * π ^ 2 * A ^ 2; set hz : ℝ := 2 * π * √6 * A
 have hU := (Real.summable_pow_div_factorial hB).tendsto_atTop_zero
 have hT := (Real.summable_pow_div_factorial (hz ^ 2)).tendsto_atTop_zero
 rw [Metric.tendsto_atTop] at hU hT; rcases hU (ε / 3) (div_pos hε (by norm_num)) with ⟨hQ, hG⟩
 rcases hT (ε / 6) (div_pos hε (by norm_num)) with ⟨hO, hM⟩; set M : ℕ := max 1 (max hQ hO)
 have hx : hB ^ M / (M.factorial : ℝ) < ε / 3 := by
  have h := hG M ((le_max_left _ _).trans (le_max_right _ _))
  rwa [dist_eq, sub_zero, aon (dvn (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num)
   (sq_nonneg π)) (sq_nonneg A)) M) (ncn _))] at h
 have hw := yAhw A ε hA M (by
  have h := hM M ((le_max_right _ _).trans (le_max_right _ _))
  rwa [dist_eq, sub_zero, aon (dvn (pow_nonneg (sq_nonneg _) M) (ncn _))] at h)
 have htm : ∀ j : ℕ, 0 ≤ (1 + (2 * π * A) ^ j) * (2 : ℝ) ^ j := fun j =>
  mul_nonneg (add_nonneg zero_le_one (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two
   pi_pos.le) hA.le) j)) (p2n j)
 set hv : ℝ := 1 + ∑ j ∈ range (2 * M + 1), (1 + (2 * π * A) ^ j) * (2 : ℝ) ^ j
 have hhv : 0 < hv := add_pos_of_pos_of_nonneg zero_lt_one (sno fun j _ => htm j)
 set η : ℝ := min (1 / (2 : ℝ) ^ (2 * M + 1)) (ε / (3 * hv))
 have hη : 0 < η := lt_min (one_div_pos.mpr (p2p _)) (div_pos hε (mul_pos (by norm_num) hhv))
 have h5 : ∀ p q : ℕ, ∃ mpq : ℕ, 64 ≤ mpq ∧ ∀ (m P : ℕ),
  mpq ≤ m → K ≤ 2 * (p + q + 4) * (Nat.log 2 m + 1) → P < 2 ^ K →
   |((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m),
    (((pC (P * 2 ^ m + k) : ℝ) - (m : ℝ) / 2) / (√(m : ℝ) / 2)) ^ p *
    (((pC ((P * 2 ^ m + k) ^ 2) : ℝ) - (m : ℝ)) / (√(m : ℝ) / √2)) ^ q) -
    ((gM p * gM q : ℕ) : ℝ)| < η := fun p q => by
  rcases y8 p q hη with ⟨hR, hL, hf⟩
  refine ⟨hR, hL, fun m P hm hK hP => hf m K P (m : ℝ) hm hK hP ?_ ?_⟩
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := ncn m; linarith only [hm0]
  · rw [sub_self, abs_zero]; exact ncn _
 choose mfn hm6 hmf using h5
 set hD : Finset (ℕ × ℕ) := range (2 * M + 1) ×ˢ range (2 * M + 1)
 set hJ : ℕ := (insert (max 64 (2 ^ K)) (hD.image fun pq => mfn pq.1 pq.2)).max'
  (insert_nonempty _ _)
 refine ⟨hJ, (show 1 ≤ 64 by omega).trans ((le_max_left _ _).trans
  (le_max' _ _ (mem_insert_self _ _))), fun m P u hm hP hu => ?_⟩
 have hq : 64 ≤ m := ((le_max_left 64 (2 ^ K)).trans (le_max' _ _ (mem_insert_self _ _))).trans hm
 have h8 : (0 : ℝ) < (m : ℝ) := ncp (by omega); have h6 : 0 < √(m : ℝ) := sqrt_pos.mpr h8
 have hi : K ≤ Nat.log 2 m + 1 := by
  have hW : 2 ^ K ≤ m := ((le_max_right 64 (2 ^ K)).trans
   (le_max' _ _ (mem_insert_self _ _))).trans hm
  exact Nat.le_succ_of_le (Nat.le_log_of_pow_le one_lt_two hW)
 have h0 : |u| ≤ A := abs_le.mpr hu
 set X : ℕ → ℝ := fun k =>
  ((pC (P * 2 ^ m + k) : ℝ) - (m : ℝ) / 2) / (√(m : ℝ) / 2)
 set Y : ℕ → ℝ := fun k =>
  ((pC ((P * 2 ^ m + k) ^ 2) : ℝ) - (m : ℝ)) / (√(m : ℝ) / √2)
 set Z : ℕ → ℝ := fun k => -X k + (√2)⁻¹ * Y k
 have h4 : ∀ j : ℕ, j ≤ 2 * M → |((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), Z k ^ j) -
   (√(3 / 2 : ℝ)) ^ j * (gM j : ℝ)| ≤ (2 : ℝ) ^ j * η := by
  intro j hj
  have hk : ∀ k : ℕ, Z k ^ j = ∑ a ∈ range (j + 1),
   (Nat.choose j a : ℝ) * (-1 : ℝ) ^ a * ((√2)⁻¹) ^ (j - a) *
    (X k ^ a * Y k ^ (j - a)) := fun k => by
   dsimp only [Z]; rw [add_pow]; refine scg rfl fun a _ => ?_
   rw [neg_eq_neg_one_mul, mul_pow, mul_pow]; ring
  simp_rw [hk]; rw [sum_comm, mul_sum, ← wN j, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ a ∈ range (j + 1), |((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m),
    (Nat.choose j a : ℝ) * (-1 : ℝ) ^ a * ((√2)⁻¹) ^ (j - a) * (X k ^ a * Y k ^ (j - a))) -
    (Nat.choose j a : ℝ) * (-1 : ℝ) ^ a * ((√2)⁻¹) ^ (j - a) * ((gM a * gM (j - a) : ℕ) : ℝ)| ≤
   (Nat.choose j a : ℝ) * η := by
   intro a ha; have e6 : a ≤ j := Nat.lt_succ_iff.mp (mrp ha)
   rw [← mul_sum, mul_left_comm ((2 : ℝ) ^ m)⁻¹, ← mul_sub, abs_mul]
   have hd : |(Nat.choose j a : ℝ) * (-1 : ℝ) ^ a * ((√2)⁻¹) ^ (j - a)| ≤ (Nat.choose j a : ℝ) := by
    rw [abs_mul, abs_mul, abs_neg_one_pow, mul_one, aon (ncn _),
     aon (pow_nonneg (ivn (sqrt_nonneg 2)) _)]
    refine mlo (ncn _) (pow_le_one₀ (ivn (sqrt_nonneg 2)) ?_)
    exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr one_le_two)
   have he : mfn a (j - a) ≤ m := (le_max' _ _ (mem_insert_of_mem
    (mem_image.mpr ⟨(a, j - a), mem_product.mpr ⟨mrm (by omega), mrm (by omega)⟩, rfl⟩))).trans hm
   have hl := (hmf a (j - a) m P he (hi.trans (Nat.le_mul_of_pos_left _ (by omega))) hP).le
   exact mul_le_mul hd hl (abs_nonneg _) (ncn _)
  refine (show _ ≤ ∑ a ∈ range (j + 1), (Nat.choose j a : ℝ) * η from sls hb).trans_eq ?_
  refine ((sum_mul _ _ _).symm).trans ?_
  congr 1; exact_mod_cast Nat.sum_range_choose j
 have h9 : ∀ k : ℕ, uC (-2 * u / √(m : ℝ) * (pC (P * 2 ^ m + k) : ℝ) +
  u / √(m : ℝ) * (pC ((P * 2 ^ m + k) ^ 2) : ℝ)) =
  cE (((2 * π * u * Z k : ℝ) : ℂ) * cI) := fun k => by
  unfold uC unitChar
  suffices h : -2 * u / √(m : ℝ) * (pC (P * 2 ^ m + k) : ℝ) +
   u / √(m : ℝ) * (pC ((P * 2 ^ m + k) ^ 2) : ℝ) = u * Z k by
   rw [h]; congr 2; push_cast; ring
  dsimp only [Z, X, Y]; have hY : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr two_pos).ne'
  field_simp [h6.ne', hY]; ring
 set hs : ℂ := ∑ j ∈ range (2 * M), (((2 * π * u : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ) *
   ((((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), Z k ^ j : ℝ) : ℂ)
 set ht : ℂ := ∑ j ∈ range (2 * M), (((2 * π * u : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ) *
   (((√(3 / 2 : ℝ)) ^ j * (gM j : ℝ) : ℝ) : ℂ)
 have h1 : ‖pE m P (-2 * u / √(m : ℝ)) (u / √(m : ℝ)) - hs‖ < ε / 3 := by
  have hC : pE m P (-2 * u / √(m : ℝ)) (u / √(m : ℝ)) - hs = ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
    (cE (((2 * π * u * Z k : ℝ) : ℂ) * cI) - ∑ j ∈ range (2 * M),
     (((2 * π * u * Z k : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ)) := by
   unfold pE prefixExpSum; simp_rw [h9]; rw [sum_sub_distrib, mul_sub]; congr 1
   dsimp only [hs]
   conv_rhs => rw [sum_comm, mul_sum]
   refine scg rfl fun j _ => ?_
   have : ∀ k : ℕ, (((2 * π * u * Z k : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ) =
    (((2 * π * u : ℝ) : ℂ) * cI) ^ j / (j.factorial : ℂ) * ((Z k ^ j : ℝ) : ℂ) := fun k => by
    push_cast; rw [mul_right_comm _ _ cI, mul_pow]; ring
   simp_rw [this, ← mul_sum]; push_cast; ring
  have hn : ((2 : ℝ) ^ m)⁻¹ * (∑ k ∈ range (2 ^ m), Z k ^ (2 * M)) ≤
   (3 / 2 : ℝ) ^ M * (gM (2 * M) : ℝ) + 1 := by
   have e0 := (abs_le.mp (h4 (2 * M) le_rfl)).2; rw [pow_mul, sq_sqrt (by norm_num)] at e0
   have hη1 : (2 : ℝ) ^ (2 * M) * η ≤ 1 := calc
    (2 : ℝ) ^ (2 * M) * η ≤ (2 : ℝ) ^ (2 * M) * (1 / (2 : ℝ) ^ (2 * M + 1)) :=
     mll (min_le_left _ _) (p2n (2 * M))
    _ = 1 / 2 := by rw [one_div, pow_succ, mul_inv, mul_inv_cancel_left₀ (p2p _).ne', one_div]
    _ ≤ 1 := by norm_num
   linarith
  rw [hC, norm_mul, norm_inv, norm_pow, Complex.norm_two]
  calc
   ((2 : ℝ) ^ m)⁻¹ * ‖∑ k ∈ range (2 ^ m), _‖
    ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m),
     |2 * π * u * Z k| ^ (2 * M) / ((2 * M).factorial : ℝ) :=
     mll ((nsl _ _).trans (sls fun k _ => yY (2 * M) _)) (p2i m)
   _ = |2 * π * u| ^ (2 * M) / ((2 * M).factorial : ℝ) *
    (((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), Z k ^ (2 * M)) := by
    have : ∀ k : ℕ, |2 * π * u * Z k| ^ (2 * M) / ((2 * M).factorial : ℝ) =
     |2 * π * u| ^ (2 * M) / ((2 * M).factorial : ℝ) * Z k ^ (2 * M) := fun k => by
     rw [abs_mul, mul_pow, pow_mul (|Z k|), sq_abs, ← pow_mul]; ring
    simp_rw [this, ← mul_sum]; ring
   _ ≤ (2 * π * A) ^ (2 * M) / ((2 * M).factorial : ℝ) *
    ((3 / 2 : ℝ) ^ M * (gM (2 * M) : ℝ) + 1) := by
    have hE : |2 * π * u| ≤ 2 * π * A := by
     rw [abs_mul, aop (mul_pos two_pos pi_pos)]; exact mll h0 (mul_pos two_pos pi_pos).le
    have e1 : 0 ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), Z k ^ (2 * M) :=
     mul_nonneg (p2i m) (sno fun k _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) M)
    exact mul_le_mul (dlr (ppl (abs_nonneg _) hE _) (ncn _)) hn e1
     (dvn (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two pi_pos.le) hA.le) _) (ncn _))
   _ < ε / 3 := hw
 have h2 : ‖hs - ht‖ < ε / 3 := by
  have e3 : ‖hs - ht‖ ≤ (∑ j ∈ range (2 * M), (1 + (2 * π * A) ^ j) * (2 : ℝ) ^ j) * η := by
   dsimp only [hs, ht]; rw [← sum_sub_distrib, sum_mul]; refine (nsl _ _).trans (sls fun j hj => ?_)
   rw [← mul_sub, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, norm_eq_abs, Complex.norm_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, norm_eq_abs]
   have hZ : |2 * π * u| ^ j / (j.factorial : ℝ) ≤ 1 + (2 * π * A) ^ j := by
    have hE : |2 * π * u| ≤ 2 * π * A := by
     rw [abs_mul, aop (mul_pos two_pos pi_pos)]; exact mll h0 (mul_pos two_pos pi_pos).le
    have hH : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hle := (div_le_self (pow_nonneg (abs_nonneg _) j) hH).trans (ppl (abs_nonneg _) hE j)
    linarith only [hle]
   exact (mul_le_mul hZ (h4 j (le_of_lt (mrp hj)))
    (abs_nonneg _) (add_nonneg zero_le_one (pow_nonneg (mul_nonneg
     (mul_nonneg zero_le_two pi_pos.le) hA.le) j))).trans_eq (mul_assoc _ _ _).symm
  have ho : ∑ j ∈ range (2 * M), (1 + (2 * π * A) ^ j) * (2 : ℝ) ^ j < hv := by
   dsimp only [hv]; have hss := ssn (range_mono (Nat.le_succ (2 * M)))
    (fun j _ _ => htm j)
   linarith only [hss]
  refine (e3.trans_lt (mul_lt_mul_of_pos_right ho hη)).trans_le
   ((mll (min_le_right _ _) hhv.le).trans_eq (mdc hhv.ne'))
 have h3 : ‖ht - (rexp (-3 * π ^ 2 * u ^ 2) : ℂ)‖ < ε / 3 := yAh3 A u ε M h0 hx
 have hr : ‖pE m P (-2 * u / √(m : ℝ)) (u / √(m : ℝ)) - (rexp (-3 * π ^ 2 * u ^ 2) : ℂ)‖ ≤
  ‖pE m P (-2 * u / √(m : ℝ)) (u / √(m : ℝ)) - hs‖ +
  ‖hs - ht‖ + ‖ht - (rexp (-3 * π ^ 2 * u ^ 2) : ℂ)‖ := by
  have : pE m P (-2 * u / √(m : ℝ)) (u / √(m : ℝ)) - (rexp (-3 * π ^ 2 * u ^ 2) : ℂ) =
   (pE m P (-2 * u / √(m : ℝ)) (u / √(m : ℝ)) - hs) +
   (hs - ht) + (ht - (rexp (-3 * π ^ 2 * u ^ 2) : ℂ)) := by ring
  rw [this]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
 linarith only [hr, h1, h2, h3]

end JointGaussianMoments
/-! ## Uniform Gaussian local limit theorem, Melfi asymptotic, disproof, and phase transitions -/

section LocalLimitAndMelfiTheorems
open Filter MeasureTheory Real
open Set (Icc Ico Ioc Ioo Ici Ioi)
open Finset hiding Icc Ico Ioc Ioo Ici Ioi mem_univ
open intervalIntegral (integral_add_adjacent_intervals norm_integral_le_integral_norm
 integral_comp_add_right integral_comp_mul_add integral_comp_mul_left integral_comp_mul_right
 integral_comp_neg integral_eq_sub_of_hasDerivAt integral_finsetSum integral_mono_on
 integral_nonneg integral_ofReal integral_symm)
private lemma ws (v : ℝ) :
 ∫ u : ℝ, (rexp (-3 * π ^ 2 * u ^ 2) : ℂ) * uC (-v * u) =
  ((√(1 / (3 * π)) * rexp (-v ^ 2 / 3) : ℝ) : ℂ) := by
 have hb : 0 < ((3 * π ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact p3p
 have hf := fourierIntegral_gaussian (b := ((3 * π ^ 2 : ℝ) : ℂ)) hb
  ((-2 * π * v : ℝ) : ℂ)
 have h3 : (fun u : ℝ => (rexp (-3 * π ^ 2 * u ^ 2) : ℂ) * uC (-v * u)) =
  (fun u : ℝ => cE (cI * ((-2 * π * v : ℝ) : ℂ) * (u : ℂ)) *
   cE (-((3 * π ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ 2)) := by
  ext u; unfold uC unitChar; rw [Complex.ofReal_exp, mul_comm]; congr 2 <;> push_cast <;> ring
 rw [h3, hf]; have h5 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
 have h1 : ((π : ℂ) / ((3 * π ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (√(1 / (3 * π)) : ℂ) := by
  have h4 : (π : ℂ) / ((3 * π ^ 2 : ℝ) : ℂ) =
   ((1 / (3 * π) : ℝ) : ℂ) := by push_cast; field_simp [h5]
  have h0 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  rw [h4, h0, ← Complex.ofReal_cpow (one_div_nonneg.mpr (by linarith [pi_pos])), Real.sqrt_eq_rpow]
 have h2 : -((-2 * π * v : ℝ) : ℂ) ^ 2 / (4 * ((3 * π ^ 2 : ℝ) : ℂ)) =
  ((-v ^ 2 / 3 : ℝ) : ℂ) := by push_cast; field_simp [h5]; ring
 rw [h1, h2, ← Complex.ofReal_exp, Complex.ofReal_mul]
private lemma yT {A R : ℝ} (hA : 0 < A) (h0 : A ≤ R) :
 (∫ u in A..R, (u ^ 2)⁻¹ ≤ A⁻¹) ∧ (∫ u in (-R)..(-A), (u ^ 2)⁻¹ ≤ A⁻¹) := by
 have hd : ∀ u : ℝ, u ≠ 0 → HasDerivAt (fun x : ℝ => -x⁻¹) ((u ^ 2)⁻¹) u := fun u hu =>
  (hasDerivAt_inv hu).neg.congr_deriv (neg_neg _)
 have hR : 0 < R := lt_of_lt_of_le hA h0; constructor
 · have hi : IntervalIntegrable (fun u : ℝ => (u ^ 2)⁻¹) volume A R :=
    (ContinuousOn.inv₀ (by fun_prop) fun u hu => by
     rw [Set.uIcc_of_le h0] at hu; exact pow_ne_zero 2 (by linarith [hu.1])).intervalIntegrable
   rw [integral_eq_sub_of_hasDerivAt (fun u hu => by
    rw [Set.uIcc_of_le h0] at hu; exact hd u (by linarith [hu.1])) hi]
   linarith [ivn hR.le]
 · have hi : IntervalIntegrable (fun u : ℝ => (u ^ 2)⁻¹) volume (-R) (-A) :=
    (ContinuousOn.inv₀ (by fun_prop) fun u hu => by
     rw [Set.uIcc_of_le (by linarith)] at hu
     exact pow_ne_zero 2 (by linarith [hu.2])).intervalIntegrable
   rw [integral_eq_sub_of_hasDerivAt (fun u hu => by
    rw [Set.uIcc_of_le (by linarith)] at hu; exact hd u (by linarith [hu.2])) hi]
   rw [inv_neg, neg_neg, inv_neg, neg_neg]; linarith [ivn hR.le]
private lemma yC (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
 ∃ hn : ℕ, 1 ≤ hn ∧ ∀ (m P : ℕ) (t : ℤ), hn ≤ m → P < 2 ^ K →
  |√(m : ℝ) * (((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
   2 * (pC (P * 2 ^ m + k) : ℤ) = t)).card : ℝ) / (2 : ℝ) ^ m -
   √(1 / (3 * π)) * rexp (-(t : ℝ) ^ 2 / (3 * (m : ℝ)))| < ε := by
 rcases prefixExpSum_uniform_bound with ⟨C₀, hl, hA⟩; set A : ℝ := max 1 (6 * (C₀ + 1) / ε)
 have hE : 1 ≤ A := le_max_left _ _; have hk : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
 have h8 : 2 * (C₀ + (3 * π ^ 2)⁻¹) * A⁻¹ < 2 * ε / 3 := by
  have hf : (3 * π ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
   have hp2 := ppl zero_le_two two_le_pi 2; linarith only [hp2])
  have hx : 6 * (C₀ + 1) / ε ≤ A := le_max_right _ _
  have hd : A⁻¹ ≤ ε / (6 * (C₀ + 1)) := by
   simpa only [one_div, inv_div] using iva (div_pos (mul_pos (by norm_num)
    (by linarith only [hl])) hε) hx
  refine (show _ < 2 * (C₀ + 1) * (ε / (6 * (C₀ + 1))) by
   have := mll hd (show 0 ≤ 2 * (C₀ + (3 * π ^ 2)⁻¹) by
    positivity)
   exact lt_of_le_of_lt this (mul_lt_mul_of_pos_right (by linarith only [hf])
    (div_pos hε (by linarith only [hl])))).trans ?_
  refine (show _ = ε / 3 by field_simp; ring).trans_lt (by linarith only [hε])
 rcases yA A hk K (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 6) hk)) with
  ⟨hp, hm₁, hcent⟩
 obtain ⟨ho, hr⟩ := exists_nat_gt (4 * A ^ 2); set hn : ℕ := max (max hp (ho + 1)) (100 * K + 1)
 refine ⟨hn, (show 1 ≤ 100 * K + 1 by omega).trans (le_max_right _ _), fun m P t hm hP => ?_⟩
 have h3 : (0 : ℝ) < (m : ℝ) := ncp (by omega)
 have h2 : 0 < √(m : ℝ) := sqrt_pos.mpr h3; set R : ℝ := √(m : ℝ) / 2
 have hv : A ≤ R := by
  have h4 : 4 * A ^ 2 < (m : ℝ) := lt_of_lt_of_le hr (by
   exact_mod_cast (show ho ≤ m by
   have := ((le_max_right hp (ho + 1)).trans (le_max_left _ _)).trans hm; omega))
  have := sqrt_le_sqrt h4.le
  rw [show (4 : ℝ) * A ^ 2 = (2 * A) ^ 2 by ring, sqrt_sq (mul_nonneg zero_le_two hk.le)] at this
  dsimp only [R]; linarith only [this]
 have h5 : P < 2 ^ (m / 100) := by
  have : 100 * K + 1 ≤ m := (le_max_right _ _).trans hm; exact lt_of_lt_of_le hP (n2r (by omega))
 set v : ℝ := (t : ℝ) / √(m : ℝ); set F : ℝ → ℂ := fun u =>
  pE m P (-2 * u / √(m : ℝ)) (u / √(m : ℝ)) * uC (-v * u)
 set G : ℝ → ℂ := fun u => (rexp (-3 * π ^ 2 * u ^ 2) : ℂ) * uC (-v * u)
 have h1 : Continuous F := by
  dsimp only [F]; unfold pE prefixExpSum
  exact (continuous_const.mul (continuous_finsetSum _ fun k _ =>
   z7.comp (by fun_prop))).mul (z7.comp (by fun_prop))
 have h0 : Continuous G := by
  dsimp only [G]; exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
   (z7.comp (by fun_prop))
 have he : √(m : ℝ) * (((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
  2 * (pC (P * 2 ^ m + k) : ℤ) = t)).card : ℝ) / (2 : ℝ) ^ m = (∫ u in (-R)..R, F u).re := by
  rw [mul_div_assoc, yh]; have h6 := integral_comp_mul_right F h2.ne'
   (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
  have hD : (∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), pE m P (-2 * θ) θ * uC (-(t : ℝ) * θ)) =
   ∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), F (θ * √(m : ℝ)) := by
   congr 1; ext θ; dsimp only [F, v]; congr 2 <;> field_simp [h2.ne']
  rw [hD, h6, show -(1 / 2 : ℝ) * √(m : ℝ) = -R by dsimp only [R]; ring,
   show (1 / 2 : ℝ) * √(m : ℝ) = R by dsimp only [R]; ring,
   Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
   zero_mul, sub_zero, ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
 have hg : ‖(∫ u in (-A)..A, F u) - ∫ u in (-A)..A, G u‖ ≤ ε / 3 := by
  rw [← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h0.intervalIntegrable _ _)]
  have hj : hp ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  calc
    ‖∫ u in (-A)..A, (F u - G u)‖
     ≤ ∫ u in (-A)..A, ‖F u - G u‖ := norm_integral_le_integral_norm (by linarith only [hk])
    _ ≤ ∫ _u in (-A)..A, (ε / (6 * A)) := integral_mono_on (by linarith only [hk])
     ((h1.sub h0).norm.intervalIntegrable _ _) intervalIntegrable_const
     fun u hu => by
      dsimp only [F, G]; rw [← sub_mul, norm_mul, z5, mul_one]; exact (hcent m P u hj hP hu).le
    _ = ε / 3 := by rw [intervalIntegral.integral_const, smul_eq_mul, show A - -A = 2 * A by ring,
     show (6 : ℝ) * A = 3 * (2 * A) by ring, mdc (mul_ne_zero two_ne_zero hk.ne')]
 have h9 : ‖(∫ u in (-R)..R, F u) - ∫ u in (-A)..A, F u‖ ≤ 2 * C₀ * A⁻¹ := by
  have hw : (∫ u in (-R)..R, F u) - (∫ u in (-A)..A, F u) =
   (∫ u in (-R)..(-A), F u) + ∫ u in A..R, F u := by
   have s1 := (iai (h1.intervalIntegrable (μ := volume) (-R) (-A))
    (h1.intervalIntegrable (μ := volume) (-A) A)).symm
   have s2 := (iai (h1.intervalIntegrable (μ := volume) (-R) A)
    (h1.intervalIntegrable (μ := volume) A R)).symm
   rw [s2, s1]; ring
  have hs : ∀ u : ℝ, A ≤ |u| → |u| ≤ R → ‖F u‖ ≤ C₀ * (u ^ 2)⁻¹ := fun u huA huR => by
   dsimp only [F]; rw [norm_mul, z5, mul_one]
   have hθ : u / √(m : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    rw [Set.mem_Icc, ← abs_le, abs_div, aop h2, div_le_iff₀ h2]
    dsimp only [R] at huR; linarith only [huR]
   have hb := hA m P (-2 * u / √(m : ℝ)) (u / √(m : ℝ)) (by omega) h5 hθ
   have hy : (m : ℝ) * (u / √(m : ℝ)) ^ 2 = u ^ 2 := by
    rw [div_pow, sq_sqrt h3.le, mul_div_cancel₀ _ h3.ne']
   rw [hy] at hb; have hz : 0 < u ^ 2 := by rw [← sq_abs]; exact pow_pos (lt_of_lt_of_le hk huA) 2
   refine hb.trans ((dll hl.le hz ?_).trans_eq (div_eq_mul_inv _ _))
   exact (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (by linarith only [sq_nonneg u]) two_ne_zero)
  have ⟨hiR, hiL⟩ := yT hk hv
  have ht : ‖∫ u in A..R, F u‖ ≤ C₀ * A⁻¹ := by
   have hi : IntervalIntegrable (fun u : ℝ => (u ^ 2)⁻¹) volume A R :=
    (ContinuousOn.inv₀ (by fun_prop) fun u hu => by
     rw [Set.uIcc_of_le hv] at hu
     exact pow_ne_zero 2 (by linarith only [hk, hu.1])).intervalIntegrable
   refine (show _ ≤ ∫ u in A..R, ‖F u‖ from norm_integral_le_integral_norm hv).trans ?_
   refine (show _ ≤ ∫ u in A..R, C₀ * (u ^ 2)⁻¹ from integral_mono_on hv
     (h1.norm.intervalIntegrable _ _) (hi.const_mul C₀) fun u hu =>
      hs u (by rw [aop (lt_of_lt_of_le hk hu.1)]; exact hu.1)
       (by rw [aop (lt_of_lt_of_le hk hu.1)]; exact hu.2)).trans ?_
   refine (intervalIntegral.integral_const_mul _ _).trans_le ?_
   exact mll hiR hl.le
  have hq : ‖∫ u in (-R)..(-A), F u‖ ≤ C₀ * A⁻¹ := by
   have hi : IntervalIntegrable (fun u : ℝ => (u ^ 2)⁻¹) volume (-R) (-A) :=
    (ContinuousOn.inv₀ (by fun_prop) fun u hu => by
     rw [Set.uIcc_of_le (neg_le_neg hv)] at hu
     exact pow_ne_zero 2 (by linarith only [hk, hu.2])).intervalIntegrable
   refine (show _ ≤ ∫ u in (-R)..(-A), ‖F u‖ from
    norm_integral_le_integral_norm (neg_le_neg hv)).trans ?_
   refine (show _ ≤ ∫ u in (-R)..(-A), C₀ * (u ^ 2)⁻¹ from integral_mono_on (neg_le_neg hv)
     (h1.norm.intervalIntegrable _ _) (hi.const_mul C₀) fun u hu =>
      hs u (by rw [abs_of_neg (by linarith only [hk, hu.2])]; linarith only [hu.2])
       (by rw [abs_of_neg (by linarith only [hk, hu.2])]; linarith only [hu.1])).trans ?_
   refine (intervalIntegral.integral_const_mul _ _).trans_le ?_
   exact mll hiL hl.le
  rw [hw]; exact (norm_add_le _ _).trans (by linarith)
 have ha : ‖(∫ u in (-A)..A, G u) - ∫ u : ℝ, G u‖ ≤ 2 * (3 * π ^ 2)⁻¹ * A⁻¹ := by
  have hB : Integrable G volume := by
   refine (integrable_exp_neg_mul_sq (b := 3 * π ^ 2) p3p).mono'
    h0.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
   dsimp only [G]; rw [norm_mul, z5, mul_one, Complex.norm_real, norm_eq_abs,
    aop (exp_pos _), show -3 * π ^ 2 * u ^ 2 = -(3 * π ^ 2) * u ^ 2 by
     ring]
  have h7 : Tendsto
   (fun T : ℝ => ‖(∫ u in (-A)..A, G u) - ∫ u in (-T)..T, G u‖) atTop
   (nhds ‖(∫ u in (-A)..A, G u) - ∫ u : ℝ, G u‖) :=
   ((tendsto_const_nhds.sub (intervalIntegral_tendsto_integral hB
    Filter.tendsto_neg_atTop_atBot Filter.tendsto_id))).norm
  refine le_of_tendsto h7 (eventually_atTop.mpr ⟨A, fun T hAT => ?_⟩)
  have hw : (∫ u in (-A)..A, G u) - (∫ u in (-T)..T, G u) =
   -((∫ u in (-T)..(-A), G u) + ∫ u in A..T, G u) := by
   have s1 := (iai (h0.intervalIntegrable (μ := volume) (-T) (-A))
    (h0.intervalIntegrable (μ := volume) (-A) A)).symm
   have s2 := (iai (h0.intervalIntegrable (μ := volume) (-T) A)
    (h0.intervalIntegrable (μ := volume) A T)).symm
   rw [s2, s1]; ring
  have hs : ∀ u : ℝ, u ≠ 0 → ‖G u‖ ≤ (3 * π ^ 2)⁻¹ * (u ^ 2)⁻¹ := fun u hu => by
   dsimp only [G]; rw [norm_mul, z5, mul_one, Complex.norm_real, norm_eq_abs,
    aop (exp_pos _), ← mul_inv,
    show -3 * π ^ 2 * u ^ 2 = -(3 * π ^ 2 * u ^ 2) by ring, exp_neg]
   refine iva (by positivity) ?_
   linarith only [add_one_le_exp (3 * π ^ 2 * u ^ 2)]
  have ⟨hiR, hiL⟩ := yT hk hAT
  have ht : ‖∫ u in A..T, G u‖ ≤ (3 * π ^ 2)⁻¹ * A⁻¹ := by
   have hi : IntervalIntegrable (fun u : ℝ => (u ^ 2)⁻¹) volume A T :=
    (ContinuousOn.inv₀ (by fun_prop) fun u hu => by
     rw [Set.uIcc_of_le hAT] at hu
     exact pow_ne_zero 2 (by linarith only [hk, hu.1])).intervalIntegrable
   refine (show _ ≤ ∫ u in A..T, ‖G u‖ from norm_integral_le_integral_norm hAT).trans ?_
   refine (show _ ≤ ∫ u in A..T, (3 * π ^ 2)⁻¹ * (u ^ 2)⁻¹ from integral_mono_on hAT
     (h0.norm.intervalIntegrable _ _) (hi.const_mul _) fun u hu =>
      hs u (by linarith only [hk, hu.1])).trans ?_
   refine (intervalIntegral.integral_const_mul _ _).trans_le ?_
   exact mll hiR (ivn (mul_nonneg (by norm_num) (sq_nonneg π)))
  have hq : ‖∫ u in (-T)..(-A), G u‖ ≤ (3 * π ^ 2)⁻¹ * A⁻¹ := by
   have hi : IntervalIntegrable (fun u : ℝ => (u ^ 2)⁻¹) volume (-T) (-A) :=
    (ContinuousOn.inv₀ (by fun_prop) fun u hu => by
     rw [Set.uIcc_of_le (neg_le_neg hAT)] at hu
     exact pow_ne_zero 2 (by linarith only [hk, hu.2])).intervalIntegrable
   refine (show _ ≤ ∫ u in (-T)..(-A), ‖G u‖ from
    norm_integral_le_integral_norm (neg_le_neg hAT)).trans ?_
   refine (show _ ≤ ∫ u in (-T)..(-A), (3 * π ^ 2)⁻¹ * (u ^ 2)⁻¹ from
    integral_mono_on (neg_le_neg hAT) (h0.norm.intervalIntegrable _ _)
     (hi.const_mul _) fun u hu => hs u (by linarith only [hk, hu.2])).trans ?_
   refine (intervalIntegral.integral_const_mul _ _).trans_le ?_
   exact mll hiL (ivn (mul_nonneg (by norm_num) (sq_nonneg π)))
  rw [hw, norm_neg]; exact (norm_add_le _ _).trans (by linarith only [ht, hq])
 have hC : (∫ u : ℝ, G u).re = √(1 / (3 * π)) * rexp (-(t : ℝ) ^ 2 / (3 * (m : ℝ))) := by
  dsimp only [G]; rw [ws v, Complex.ofReal_re]
  dsimp only [v]; rw [div_pow, sq_sqrt h3.le]; congr 2; ring
 rw [he, ← hC, ← Complex.sub_re]; refine (Complex.abs_re_le_norm _).trans_lt ?_
 have hh : ‖(∫ u in (-R)..R, F u) - ∫ u : ℝ, G u‖ ≤ ‖(∫ u in (-R)..R, F u) - ∫ u in (-A)..A, F u‖ +
  ‖(∫ u in (-A)..A, F u) - ∫ u in (-A)..A, G u‖ + ‖(∫ u in (-A)..A, G u) - ∫ u : ℝ, G u‖ := by
  have : (∫ u in (-R)..R, F u) - (∫ u : ℝ, G u) = ((∫ u in (-R)..R, F u) - ∫ u in (-A)..A, F u) +
   ((∫ u in (-A)..A, F u) - ∫ u in (-A)..A, G u) + ((∫ u in (-A)..A, G u) - ∫ u : ℝ, G u) := by ring
  rw [this]
  have s1 := norm_add_le (((∫ u in (-R)..R, F u) - ∫ u in (-A)..A, F u) +
   ((∫ u in (-A)..A, F u) - ∫ u in (-A)..A, G u)) ((∫ u in (-A)..A, G u) - ∫ u : ℝ, G u)
  have s2 := norm_add_le ((∫ u in (-R)..R, F u) - ∫ u in (-A)..A, F u)
   ((∫ u in (-A)..A, F u) - ∫ u in (-A)..A, G u)
  linarith only [s1, s2]
 linarith
private lemma w4 (i : ℕ) : (i : ℝ) ^ 2 ≤ (16 : ℝ) ^ 4 * (2 : ℝ) ^ i := by
 induction i with
 | zero => norm_num
 | succ i ih =>
  by_cases hi : i < 4
  · interval_cases i <;> norm_num
  · have h0 : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 4 ≤ i by omega)
    have h2 : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (i : ℝ) ^ 2 := by
     push_cast; linarith [sq_nonneg ((i : ℝ) - 2)]
    refine (show _ ≤ 2 * ((16 : ℝ) ^ 4 * (2 : ℝ) ^ i) from h2.trans (by linarith)).trans_eq ?_
    rw [pow_succ]; ring
private lemma wa {ε hl2_r L mr Mr Kr blk_r qm h6 gm gt mc : ℝ}
 (hε : 0 < ε) (hn : 0 < hl2_r) (hL : 0 < L) (hm : 0 < mr) (hM : 0 < Mr)
 (hK : 0 ≤ Kr) (hp : Mr ≤ 2 * mr) (ho : |L - mr| ≤ Kr) (he : Mr / 2 ≤ min (3 * mr) (3 * L))
 (hl : |qm - h6 * gm| ≤ ε / (16 * (1 + √hl2_r)))
 (h9 : √(L / mr) ≤ 2)
 (hg : |gm - gt| ≤ |3 * mr - 3 * L| / min (3 * mr) (3 * L))
 (hh : 0 ≤ gm) (hk : gm ≤ 1) (hf : 0 ≤ mc) (hb : mc ≤ 1)
 (hq : 8 * Kr / Mr ≤ ε / 8) (h8 : √hl2_r * h6 = mc)
 (h7 : qm = √mr * blk_r)
 (ha : √(hl2_r * L) * blk_r - mc * gt = √hl2_r * √(L / mr) * (qm - h6 * gm) +
  mc * (√(L / mr) - 1) * gm + mc * (gm - gt)) :
 |√(hl2_r * L) * blk_r - mc * gt| ≤ ε / 4 := by
 let _ := h7
 have h4 : |√(L / mr) - 1| ≤ 2 * Kr / Mr := calc
  |√(L / mr) - 1| ≤ |L - mr| / mr := yG hL.le hm
  _ ≤ Kr / (Mr / 2) := (dlr ho hm.le).trans
   (dll hK (half_pos hM) (by linarith))
  _ = 2 * Kr / Mr := by ring
 have h0 : |gm - gt| ≤ 6 * Kr / Mr := by
  have h3 : |3 * mr - 3 * L| ≤ 3 * Kr := by
   rw [show 3 * mr - 3 * L = -(3 * (L - mr)) by ring, abs_neg, abs_mul,
    aop (by norm_num : (0 : ℝ) < 3)]; linarith
  refine hg.trans (((dlr h3 (lt_of_lt_of_le (half_pos hM) he).le).trans
   (dll (by positivity) (half_pos hM) he)).trans_eq (by ring))
 have h1 : |√hl2_r * √(L / mr) * (qm - h6 * gm)| ≤ ε / 8 := by
  have hj : 0 ≤ √hl2_r := sqrt_nonneg _; rw [abs_mul, abs_mul, aon hj, aon (sqrt_nonneg _)]
  refine (show _ ≤ √hl2_r * 2 * (ε / (16 * (1 + √hl2_r))) from
   mul_le_mul (mll h9 hj) hl (abs_nonneg _) (by positivity)).trans ?_
  have hd : 0 < 16 * (1 + √hl2_r) := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith [mul_pos hε (show 0 < 1 + √hl2_r by linarith), mul_nonneg hj hε.le]
 have h2 : |mc * (√(L / mr) - 1) * gm| ≤ 2 * Kr / Mr := by
  rw [abs_mul, abs_mul, aon hf, aon hh]; exact (mlo (by positivity) hk).trans
   ((mul_le_of_le_one_left (abs_nonneg _) hb).trans h4)
 have h3 : |mc * (gm - gt)| ≤ 6 * Kr / Mr := by
  rw [abs_mul, aon hf]; exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans h0
 have _ := h8; rw [ha]
 have s1 := abs_add_le (√hl2_r * √(L / mr) * (qm - h6 * gm) +
  mc * (√(L / mr) - 1) * gm) (mc * (gm - gt))
 have s2 := abs_add_le (√hl2_r * √(L / mr) * (qm - h6 * gm))
  (mc * (√(L / mr) - 1) * gm)
 have h5 : 2 * Kr / Mr + 6 * Kr / Mr = 8 * Kr / Mr := by ring
 linarith
private lemma wQ {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 ≤ s) :
 |rexp (-s / α) - rexp (-s / β)| ≤ |α - β| / min α β := by
 have h0 : ∀ {a b : ℝ}, 0 < a → a ≤ b →
  |rexp (-s / a) - rexp (-s / b)| ≤ (b - a) / a := fun {a b} ha hab => by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h4 : -s / a ≤ -s / b := by simp_rw [neg_div, neg_le_neg_iff]; exact dll hs ha hab
  rw [abs_sub_comm, aon (sub_nonneg.mpr (exp_le_exp.mpr h4))]
  have h3 : rexp (-s / b) - rexp (-s / a) =
   rexp (-s / b) * (1 - rexp (-(s * (b - a) / (a * b)))) := by
   rw [mul_sub, mul_one, ← exp_add]; congr 2; field_simp [ha.ne', hb.ne']; ring
  have h1 : 1 - rexp (-(s * (b - a) / (a * b))) ≤ (s / b) * ((b - a) / a) := by
   have := add_one_le_exp (-(s * (b - a) / (a * b)))
   have he : s * (b - a) / (a * b) = (s / b) * ((b - a) / a) := by ring
   linarith
  have h2 : rexp (-s / b) * (s / b) ≤ 1 := by
   rw [show -s / b = -(s / b) by ring, exp_neg]; exact (inv_mul_le_iff₀ (exp_pos _)).mpr
    (by linarith [add_one_le_exp (s / b)])
  rw [h3]
  refine (show _ ≤ rexp (-s / b) * ((s / b) * ((b - a) / a)) from mll h1 (exp_pos _).le).trans ?_
  refine (show _ = (rexp (-s / b) * (s / b)) * ((b - a) / a) by ring).trans_le ?_
  refine (show _ ≤ 1 * ((b - a) / a) from mlr h2 (dvn (by linarith) ha.le)).trans_eq ?_
  exact one_mul _
 rcases le_total α β with h | h
 · rw [min_eq_left h, abs_sub_comm α β, aon (sub_nonneg.mpr h)]; exact h0 hα h
 · rw [min_eq_right h, aon (sub_nonneg.mpr h), abs_sub_comm (rexp (-s / α))]
   exact h0 hβ h

/-- Uniform Gaussian local limit theorem for `B(k ^ 2) - 2 B(k) = t`: as `n → ∞`, the rescaled
counting function `(√(log n) / n) * shiftedCountFunc t n` approaches
`√(log 2 / (3 π)) * exp(-(log 2) t ^ 2 / (3 log n))` uniformly over all `t ∈ ℤ`. -/
theorem shiftedCountFunc_uniform_local_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℤ,
      |(Real.sqrt (Real.log (n : ℝ)) / (n : ℝ)) * (shiftedCountFunc t n : ℝ) -
        melfiConst * Real.exp (-(Real.log 2 * (t : ℝ) ^ 2) / (3 * Real.log (n : ℝ)))| < ε := by
 rcases yK with ⟨hC, u0, eJ⟩; obtain ⟨K, hK⟩ := exists_nat_gt (16 * (2 * hC + 4) / ε)
 have eI : 0 < log 2 := log_pos one_lt_two; set η : ℝ := ε / (16 * (1 + √(log 2)))
 rcases yC (K + 1) (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 16)
  (by linarith [sqrt_nonneg (log 2)] : 0 < 1 + √(log 2)))) with ⟨eF, eX, eT⟩
 obtain ⟨er, eC⟩ := exists_nat_gt (64 * ((K + 4 : ℕ) : ℝ) / ε)
 obtain ⟨es, eD⟩ := exists_nat_gt (64 * (103 : ℝ) * (16 : ℝ) ^ 4 / ε)
 obtain ⟨ej, eW, eH, eV, eY⟩ : ∃ x : ℕ, eF + K + 20400 ≤ x ∧ 2 * K + 32 ≤ x ∧ er ≤ x ∧ es ≤ x :=
  ⟨max (max (eF + K + 20400) (2 * K + 32)) (max er es),
   (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
   (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
 refine eventually_atTop.mpr ⟨2 ^ ej, fun n hn t => ?_⟩
 have h6 : 20400 ≤ ej := by omega
 have eZ : 4 ≤ n := (n2r ((show 2 ≤ 20400 by omega).trans h6)).trans hn
 set M : ℕ := Nat.log 2 (n + 1); set L : ℝ := log (n : ℝ) / log 2
 obtain ⟨_, em, ec, u2, eP⟩ := ye n eZ
 have h7 : ej ≤ M := Nat.le_log_of_pow_le one_lt_two (hn.trans (Nat.le_succ n))
 have hd : (0 : ℝ) < (M : ℝ) := ncp (by omega); have h5 : (0 : ℝ) < (n : ℝ) := ncp (by omega)
 have hp : 0 < L := by
  have h16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 16 ≤ M by omega)
  linarith only [h16, u2]
 have h8 : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
 obtain ⟨eb, ey⟩ : ∃ x : ℝ, x = rexp (-(t : ℝ) ^ 2 / (3 * L)) := ⟨_, rfl⟩
 have hi : 0 < eb := ey ▸ exp_pos _
 have hL : rexp (-(log 2 * (t : ℝ) ^ 2) / (3 * log (n : ℝ))) = eb := by
  rw [ey]; dsimp only [L]; congr 1; field_simp [eI.ne', h8.ne']
 have hF : eb ≤ 1 := ey ▸ exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
  (neg_nonpos.mpr (sq_nonneg (t : ℝ))) (mul_nonneg (by norm_num) hp.le))
 have hb : √(log 2) * √(1 / (3 * π)) = melfiConst := by
  unfold melfiConst; rw [← sqrt_mul eI.le]; congr 1; ring
 have h9 : melfiConst ≤ 1 := by
  unfold melfiConst; refine sqrt_le_one.mpr ((dlo (mul_pos (by norm_num) pi_pos)).mpr ?_)
  have hl2 : log 2 ≤ 1 := (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  linarith only [hl2, two_le_pi]
 set eA : ℕ → ℝ := fun k =>
  if (pC (k ^ 2) : ℤ) - 2 * (pC k : ℤ) = t then 1 else 0
 obtain ⟨hE, e8⟩ : ∃ x : ℕ → ℝ,
  x = fun m => ∑ k ∈ range (2 ^ m), eA (z8 (n + 1) m * 2 ^ m + k) := ⟨_, rfl⟩
 have h3 : ∀ m : ℕ, hE m = (((range (2 ^ m)).filter (fun k =>
  (pC ((z8 (n + 1) m * 2 ^ m + k) ^ 2) : ℤ) -
   2 * (pC (z8 (n + 1) m * 2 ^ m + k) : ℤ) = t)).card : ℝ) := fun m => by
  rw [e8]; dsimp only [eA]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
 obtain ⟨B, eR⟩ : ∃ s, s = zH (M + 1) (n + 1) := ⟨_, rfl⟩
 have hG : (shiftedCountFunc t n : ℝ) = (∑ m ∈ B, hE m) - eA 0 := by
  rw [e8]; unfold shiftedCountFunc
  have : (((fI 1 n).filter (fun k => (pC (k ^ 2) : ℤ) - 2 * (pC k : ℤ) = t)).card : ℝ) =
   ∑ k ∈ fI 1 n, eA k := by
   dsimp only [eA]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [this, zM, eR, y9 (M + 1) (n + 1) ec]
 obtain ⟨hr, e6⟩ : ∃ s, s = B.filter (fun m => M - K ≤ m) := ⟨_, rfl⟩
 obtain ⟨e3, ea⟩ : ∃ s, s = B.filter (fun m => ¬ (M - K ≤ m) ∧ M - M / 102 ≤ m) := ⟨_, rfl⟩
 obtain ⟨e7, eh⟩ : ∃ s, s = B.filter (fun m => ¬ (M - K ≤ m) ∧ ¬ (M - M / 102 ≤ m)) := ⟨_, rfl⟩
 have hq : ∑ m ∈ B, hE m = (∑ m ∈ hr, hE m) + (∑ m ∈ e3, hE m) + ∑ m ∈ e7, hE m := by
  rw [e6, ea, eh, ← sfn B (fun m => M - K ≤ m), add_assoc]; congr 1
  have := (sfn (B.filter fun m => ¬ (M - K ≤ m)) (fun m => M - M / 102 ≤ m) hE).symm
  simpa only [filter_filter] using this
 have hz : ∑ m ∈ B, (2 : ℝ) ^ m = (n : ℝ) + 1 := by
  have : (∑ m ∈ B, (2 ^ m : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
   rw [eR]; exact_mod_cast yx (M + 1) (n + 1) ec
  push_cast at this; exact this
 obtain ⟨hM, ew⟩ : ∃ x : ℝ, x = √(log (n : ℝ)) / (n : ℝ) := ⟨_, rfl⟩
 have hf : 0 < hM := ew ▸ div_pos (sqrt_pos.mpr h8) h5
 have he : √(log (n : ℝ)) ≤ 2 * √(M : ℝ) := by
  have hN : log 2 ≤ 1 := (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  have h1 : log (n : ℝ) ≤ 4 * (M : ℝ) := by
   have eS : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
   exact ((div_le_iff₀ eI).mp eP).trans
    ((mll hN (add_nonneg (ncn _) zero_le_one)).trans (by linarith only [eS]))
  have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  exact (sqrt_le_sqrt h1).trans_eq (by rw [sqrt_mul (by norm_num), h4])
 have ef : |hM * (∑ m ∈ hr, hE m) -
  (n : ℝ)⁻¹ * (∑ m ∈ hr, (2 : ℝ) ^ m) * (melfiConst * eb)| < ε / 2 := by
  have ei : ∀ m ∈ hr, |√(log (n : ℝ)) * hE m -
   (2 : ℝ) ^ m * (melfiConst * eb)| ≤ (2 : ℝ) ^ m * (ε / 4) := by
   intro m hm; obtain ⟨eU, eN⟩ := mfp (e6 ▸ hm); have e9 : m ≤ M := Nat.lt_succ_iff.mp
    (mrp (mfp (eR ▸ eU)).1)
   have hO : eF ≤ m := by have := eW.trans h7; omega
   have e1 : 2 * K + 32 ≤ M := eH.trans h7
   have hA : (M : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show M ≤ 2 * m by omega)
   have hg : (0 : ℝ) < (m : ℝ) := ncp (by omega); have hB : 0 < √(m : ℝ) := sqrt_pos.mpr hg
   have ua : z8 (n + 1) m < 2 ^ (K + 1) := lt_of_lt_of_le (zV M (n + 1) m ec e9)
    (n2r (by omega))
   have hl := (eT m (z8 (n + 1) m) t hO ua).le; rw [← h3] at hl
   have ub : √(log (n : ℝ)) = √(log 2) * √L := by
    dsimp only [L]; rw [sqrt_div h8.le, mul_div_cancel₀ _ (sqrt_pos.mpr eI).ne']
   have ht : |L - (m : ℝ)| ≤ ((K + 4 : ℕ) : ℝ) := by
    have h1 : (M : ℝ) - (m : ℝ) ≤ (K : ℝ) := by
     rw [← Nat.cast_sub e9]; exact_mod_cast (show M - m ≤ K by omega)
    have h2 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast e9
    push_cast; rw [abs_le]; constructor <;> linarith only [h1, h2, u2, eP, ncn K]
   have u7 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 16 ≤ M by omega)
   have hD : (M : ℝ) / 2 ≤ min (3 * (m : ℝ)) (3 * L) :=
    le_min (by linarith only [hA, hd]) (by linarith only [u7, u2])
   have hv : √(L / (m : ℝ)) ≤ 2 := by
    have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    exact (sqrt_le_sqrt ((div_le_iff₀ hg).mpr (by linarith only [hA, eP, u7]))).trans_eq h4
   have hj : 8 * ((K + 4 : ℕ) : ℝ) / (M : ℝ) ≤ ε / 8 := by
    have eE : (er : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (eV.trans h7)
    have e5 : (0 : ℝ) < (er : ℝ) := lt_trans (div_pos (mul_pos (by norm_num)
     (ncp (Nat.succ_pos _))) hε) eC
    refine (dll (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (ncn _)) e5 eE).trans ?_
    exact (div_le_iff₀ e5).mpr (by linarith only [(div_lt_iff₀ hε).mp eC])
   have hP : |(√(log (n : ℝ)) * hE m - (2 : ℝ) ^ m * (melfiConst * eb)) / (2 : ℝ) ^ m| ≤ ε / 4 := by
    have hH : log (n : ℝ) = log 2 * L := by dsimp only [L]; rw [mul_div_cancel₀ _ eI.ne']
    have hW : (2 : ℝ) ^ m ≠ 0 := (p2p _).ne'
    rw [sub_div, mul_div_cancel_left₀ _ hW, mul_div_assoc, hH]; exact wa hε eI hp hg hd (ncn _) hA
     ht hD (by simpa only [η, mul_div_assoc] using hl) hv
     (by rw [ey]; exact wQ (mul_pos (by norm_num) hg) (mul_pos (by norm_num) hp) (sq_nonneg _))
     (exp_pos _).le (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg (t : ℝ))) (mul_nonneg (by norm_num) hg.le)))
     (sqrt_nonneg _) h9 hj hb rfl (by
      rw [sqrt_mul eI.le, ← hb, sqrt_div hp.le]
      field_simp [hB.ne']; ring)
   have u1 : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos _
   rw [abs_div, aop u1, div_le_iff₀ u1] at hP; exact hP.trans_eq (mul_comm _ _)
  have ev : |√(log (n : ℝ)) * (∑ m ∈ hr, hE m) -
   (∑ m ∈ hr, (2 : ℝ) ^ m) * (melfiConst * eb)| ≤ ((n : ℝ) + 1) * (ε / 4) := by
   rw [mul_sum, sum_mul, ← sum_sub_distrib]
   refine ((abs_sum_le_sum_abs _ _).trans (sls ei)).trans ?_
   refine (show _ = (∑ m ∈ hr, (2 : ℝ) ^ m) * (ε / 4) from (sum_mul _ _ _).symm).trans_le ?_
   exact mlr
    ((ssn (e6 ▸ filter_subset _ _) fun _ _ _ => p2n _).trans_eq hz) (div_pos hε four_pos).le
  have hQ : hM * (∑ m ∈ hr, hE m) - (n : ℝ)⁻¹ * (∑ m ∈ hr, (2 : ℝ) ^ m) * (melfiConst * eb) =
   (n : ℝ)⁻¹ * (√(log (n : ℝ)) * (∑ m ∈ hr, hE m) -
    (∑ m ∈ hr, (2 : ℝ) ^ m) * (melfiConst * eb)) := by rw [ew]; ring
  rw [hQ, abs_mul, aop (inv_pos.mpr h5)]
  refine (show _ ≤ (n : ℝ)⁻¹ * (((n : ℝ) + 1) * (ε / 4)) from mll ev (ivn h5.le)).trans_lt ?_
  refine (show _ < (n : ℝ)⁻¹ * ((2 * (n : ℝ)) * (ε / 4)) from mlt
    (mul_lt_mul_of_pos_right (by linarith only [show (4 : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr eZ])
     (div_pos hε zero_lt_four)) (inv_pos.mpr h5)).trans_eq ?_
  rw [show 2 * (n : ℝ) * (ε / 4) = (n : ℝ) * (ε / 2) by ring, inv_mul_cancel_left₀ h5.ne']
 have ed : hM * (∑ m ∈ e3, hE m) ≤ 8 * hC * ((2 : ℝ) ^ K)⁻¹ := by
  have ei : ∀ m ∈ e3, hE m ≤ 2 * hC * (2 : ℝ) ^ m / √(M : ℝ) := by
   intro m hm; obtain ⟨eU, _, eN⟩ := mfp (ea ▸ hm); have e9 : m ≤ M := Nat.lt_succ_iff.mp
    (mrp (mfp (eR ▸ eU)).1)
   have hR : z8 (n + 1) m < 2 ^ (m / 100) := lt_of_lt_of_le (zV M (n + 1) m ec e9)
    (n2r (by have := h6.trans h7; omega))
   have hu := eJ m (z8 (n + 1) m) t (by have := h6.trans h7; omega) hR; rw [← h3] at hu
   have u4 : √(M : ℝ) / 2 ≤ √(m : ℝ) := by
    have : (M : ℝ) / 4 ≤ (m : ℝ) := by
     have : M ≤ 4 * m := by omega
     have hM4 : (M : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast this
     linarith only [hM4]
    have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    exact (by rw [sqrt_div hd.le, h4] : √(M : ℝ) / 2 = √((M : ℝ) / 4)).trans_le (sqrt_le_sqrt this)
   exact hu.trans ((dll (mul_nonneg u0.le (p2n m))
    (half_pos (sqrt_pos.mpr hd)) u4).trans_eq (by ring))
  have ev : ∑ m ∈ e3, hE m ≤ 2 * hC * (2 : ℝ) ^ (M - K) / √(M : ℝ) := calc
   ∑ m ∈ e3, hE m ≤ ∑ m ∈ e3, 2 * hC * (2 : ℝ) ^ m / √(M : ℝ) := sls ei
   _ = 2 * hC * (∑ m ∈ e3, (2 : ℝ) ^ m) / √(M : ℝ) := by
    simp_rw [mul_div_assoc (2 * hC), ← mul_sum, ← sum_div]
   _ ≤ _ := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mll (dlr (zK (M - K) e3 fun m hm => by
     have := (mfp (ea ▸ hm)).2.1; omega)
     (sqrt_nonneg _)) (mul_nonneg zero_le_two u0.le)
  have eu : (n : ℝ)⁻¹ * (2 : ℝ) ^ (M - K) ≤ 2 * ((2 : ℝ) ^ K)⁻¹ := by
   have : 2 * K + 32 ≤ M := eH.trans h7
   exact (mlr (iva (p2p _) em) (p2n _)).trans_eq (p2s (by omega) (by omega))
  rw [ew]
  refine (show _ ≤ (2 * √(M : ℝ) / (n : ℝ)) * (2 * hC * (2 : ℝ) ^ (M - K) / √(M : ℝ)) from
   mul_le_mul (dlr he h5.le) ev
    (sno fun m _ => by rw [h3]; exact ncn _)
     (dvn (mul_nonneg zero_le_two (sqrt_nonneg _)) h5.le)).trans ?_
  refine (show _ = 4 * hC * ((n : ℝ)⁻¹ * (2 : ℝ) ^ (M - K)) by
   have hX : √(M : ℝ) ≠ 0 := (sqrt_pos.mpr hd).ne'
   rw [div_mul_div_comm, mul_comm (2 : ℝ) (√(M : ℝ)), mul_assoc (√(M : ℝ)),
    mul_comm (n : ℝ) (√(M : ℝ)), mul_div_mul_left _ _ hX]; ring).trans_le ?_
  have heu := mll eu (mul_nonneg zero_le_four u0.le); linarith only [heu]
 have ee : hM * ((∑ m ∈ e7, hE m) + 1) < ε / 8 := by
  have hk : ∀ m : ℕ, hE m ≤ (2 : ℝ) ^ m := fun m => by
   rw [h3]; exact_mod_cast (cfl (range (2 ^ m)) _).trans_eq (card_range _)
  have ev : (∑ m ∈ e7, hE m) + 1 ≤ 2 * (2 : ℝ) ^ (M - M / 102) := by
   have h1 := (sls fun m _ => hk m).trans
    (zK (M - M / 102) e7 fun m hm => by have := (mfp (eh ▸ hm)).2.2; omega)
   have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (M - M / 102) := one_le_pow₀ one_le_two
   exact (add_le_add h1 h2).trans_eq (two_mul _).symm
  set q := M / 102
  have eu : (n : ℝ)⁻¹ * (2 * (2 : ℝ) ^ (M - q)) ≤ 4 * ((2 : ℝ) ^ q)⁻¹ := by
   exact (mlr (iva (p2p _) em) (mul_nonneg zero_le_two (p2n _))).trans_eq
    (p2q (by omega) (Nat.div_le_self M 102))
  have ha : (0 : ℝ) < (q : ℝ) := ncp (by have := h6.trans h7; dsimp only [q]; omega)
  have hI : ((2 : ℝ) ^ q)⁻¹ ≤ (16 : ℝ) ^ 4 / (q : ℝ) ^ 2 := by
   rw [inv_le_iff_one_le_mul₀ (p2p q), div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha 2), one_mul]
   exact w4 q
  have hw : (M : ℝ) ≤ 103 * (q : ℝ) := by
   exact_mod_cast (show M ≤ 103 * q by have := h6.trans h7; dsimp only [q]; omega)
  have hJ : √(M : ℝ) ≤ (q : ℝ) := by
   refine (sqrt_le_sqrt ?_).trans_eq (sqrt_sq ha.le)
   have u9 : (103 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (show 103 ≤ q by have := h6.trans h7; dsimp only [q]; omega)
   exact hw.trans ((mlr u9 ha.le).trans_eq (sq _).symm)
  have eG : (es : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (eY.trans h7)
  have e4 : (0 : ℝ) < (es : ℝ) := lt_trans (div_pos (by norm_num) hε) eD; rw [ew]
  refine (show _ ≤ 2 * √(M : ℝ) * (4 * ((2 : ℝ) ^ q)⁻¹) by
   rw [div_eq_mul_inv, mul_assoc]
   have u5 : 0 ≤ (∑ m ∈ e7, hE m) + 1 :=
    add_nonneg (sno fun m _ => by rw [h3]; exact ncn _) zero_le_one
   have eO : 0 ≤ (n : ℝ)⁻¹ := ivn h5.le; exact mul_le_mul he ((mll ev eO).trans eu)
    (mul_nonneg eO u5) (mul_nonneg zero_le_two (sqrt_nonneg _))).trans_lt ?_
  refine (show _ ≤ 8 * (q : ℝ) * ((16 : ℝ) ^ 4 / (q : ℝ) ^ 2) by
   have hu := mul_le_mul hJ hI (p2i q) ha.le; linarith only [hu]).trans_lt ?_
  refine (show _ = 8 * (16 : ℝ) ^ 4 / (q : ℝ) by
   rw [← mul_div_assoc, mul_right_comm, sq, mul_div_mul_right _ _ ha.ne']).trans_lt ?_
  refine (show _ ≤ 8 * 103 * (16 : ℝ) ^ 4 / (M : ℝ) by
   rw [div_le_div_iff₀ ha hd]; have hu := mll hw
    ((by norm_num : (0 : ℝ) ≤ 8 * (16 : ℝ) ^ 4))
   linarith only [hu]).trans_lt ?_
  refine (show _ ≤ 8 * 103 * (16 : ℝ) ^ 4 / (es : ℝ) from dll (by norm_num) e4 eG).trans_lt ?_
  exact (div_lt_iff₀ e4).mpr (by have hu := (div_lt_iff₀ hε).mp eD; linarith only [hu])
 have ho : |((n : ℝ)⁻¹ * (∑ m ∈ hr, (2 : ℝ) ^ m) - 1) * (melfiConst * eb)| ≤
  4 * ((2 : ℝ) ^ K)⁻¹ := by
  have e2 : (∑ m ∈ B, (2 : ℝ) ^ m) - ∑ m ∈ hr, (2 : ℝ) ^ m =
   ∑ m ∈ B.filter (fun m => ¬ (M - K ≤ m)), (2 : ℝ) ^ m := by
   have hs := sfn B (fun m => M - K ≤ m)
    (fun m => (2 : ℝ) ^ m)
   rw [← e6] at hs; linarith only [hs]
  have hS : ∑ m ∈ B.filter (fun m => ¬ (M - K ≤ m)), (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (M - K) :=
   zK (M - K) _ fun m hm => by have := (mfp hm).2; omega
  have hT : |(∑ m ∈ hr, (2 : ℝ) ^ m) - (n : ℝ)| ≤ 2 * (2 : ℝ) ^ (M - K) := by
   have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (M - K) := one_le_pow₀ one_le_two
   have h0 : 0 ≤ ∑ m ∈ B.filter (fun m => ¬ (M - K ≤ m)), (2 : ℝ) ^ m := sno fun _ _ => p2n _
   rw [abs_le]; constructor <;> linarith
  have eu : (n : ℝ)⁻¹ * (2 * (2 : ℝ) ^ (M - K)) ≤ 4 * ((2 : ℝ) ^ K)⁻¹ := by
   have : 2 * K + 32 ≤ M := eH.trans h7
   exact (mlr (iva (p2p _) em) (mul_nonneg zero_le_two (p2n _))).trans_eq
    (p2q (by omega) (by omega))
  have hY : |melfiConst * eb| ≤ 1 := by
   rw [abs_mul, aon (show 0 ≤ melfiConst from sqrt_nonneg _), aop hi]
   exact (mul_le_mul h9 hF hi.le zero_le_one).trans_eq (one_mul 1)
  have hZ : (n : ℝ)⁻¹ * (∑ m ∈ hr, (2 : ℝ) ^ m) - 1 =
   (n : ℝ)⁻¹ * ((∑ m ∈ hr, (2 : ℝ) ^ m) - (n : ℝ)) := by rw [mul_sub, inv_mul_cancel₀ h5.ne']
  rw [abs_mul, hZ, abs_mul, aop (inv_pos.mpr h5)]; have eO : 0 ≤ (n : ℝ)⁻¹ := ivn h5.le
  exact (mlo (mul_nonneg eO (abs_nonneg _)) hY).trans
   ((mll hT eO).trans eu)
 have ex : 0 ≤ ∑ m ∈ e3, hE m := sno fun m _ => by rw [h3]; exact ncn _
 have ek : 0 ≤ ∑ m ∈ e7, hE m := sno fun m _ => by rw [h3]; exact ncn _
 have hU : |eA 0| ≤ 1 := by
  dsimp only [eA]
  by_cases h0 : (pC (0 ^ 2) : ℤ) - 2 * (pC 0 : ℤ) = t
  · rw [if_pos h0, abs_one]
  · rw [if_neg h0, abs_zero]; exact zero_le_one
 rw [hL, hG, hq]
 obtain ⟨eB, et⟩ : ∃ x, x = hM * (∑ m ∈ hr, hE m) -
  (n : ℝ)⁻¹ * (∑ m ∈ hr, (2 : ℝ) ^ m) * (melfiConst * eb) := ⟨_, rfl⟩
 obtain ⟨en, el⟩ : ∃ x, x = ((n : ℝ)⁻¹ * (∑ m ∈ hr, (2 : ℝ) ^ m) - 1) *
  (melfiConst * eb) := ⟨_, rfl⟩
 obtain ⟨eg, eo⟩ : ∃ x, x = hM * (∑ m ∈ e3, hE m) := ⟨_, rfl⟩
 obtain ⟨ez, ep⟩ : ∃ x, x = hM * ((∑ m ∈ e7, hE m) - eA 0) := ⟨_, rfl⟩
 have hh : hM * ((∑ m ∈ hr, hE m) + (∑ m ∈ e3, hE m) + (∑ m ∈ e7, hE m) - eA 0) -
  melfiConst * eb = eB + en + eg + ez := by rw [et, el, eo, ep]; ring
 have eM : |eB| < ε / 2 := et ▸ ef; have eK : |en| ≤ 4 * ((2 : ℝ) ^ K)⁻¹ := el ▸ ho
 have eL : |ez| < ε / 8 := by
  rw [ep, abs_mul, aop hf]; refine (mll ((abs_sub _ _).trans ?_) hf.le).trans_lt ee
  rw [aon ek]; linarith only [hU]
 have eQ : |eg| ≤ 8 * hC * ((2 : ℝ) ^ K)⁻¹ := by rw [eo, aon (mul_nonneg hf.le ex)]; exact ed
 have hx : |en| + |eg| < 3 * ε / 8 := by
  have : 4 * ((2 : ℝ) ^ K)⁻¹ + 8 * hC * ((2 : ℝ) ^ K)⁻¹ ≤ 4 * ((2 * hC + 4) * ((2 : ℝ) ^ K)⁻¹) := by
   have u3 : (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹ := p2i K; linarith only [u3]
  have u8 : (2 * hC + 4) * ((2 : ℝ) ^ K)⁻¹ < ε / 16 := by
   have hV : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
   have hy : (0 : ℝ) < (K : ℝ) := lt_trans (div_pos (by linarith only [u0]) hε) hK
   refine (show _ < (2 * hC + 4) * (K : ℝ)⁻¹ from
    mlt (inv_strictAnti₀ hy hV) (by linarith only [u0])).trans ?_
   rw [← div_eq_mul_inv, div_lt_iff₀ hy]; have hu := (div_lt_iff₀ hε).mp hK; linarith only [hu]
  linarith only [this, eK, eQ, u8, hε]
 rw [← ew, hh]
 have e0 : |eB + en + eg + ez| ≤ |eB| + |en| + |eg| + |ez| := (abs_add_le _ _).trans (add_le_add
   ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
 linarith only [e0, eM, hx, eL]
private lemma wA (n : ℕ) : shiftedCountFunc 0 n = countFunc n := by
 unfold shiftedCountFunc countFunc
 congr 1; ext k; simp only [mem_filter, and_congr_right_iff]; intro _; omega

/-- Exact asymptotic for OEIS A083567, resolving Melfi's Conjecture 3 (2004, Section 5, p. 6) at
`k = 2`: `countFunc n / (n / √(log n)) → √(log 2 / (3 π))` as `n → ∞`. -/
theorem countFunc_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => (countFunc n : ℝ) / ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))))
      Filter.atTop (nhds melfiConst) := by
 rw [Metric.tendsto_atTop]; intro ε hε
 obtain ⟨h1, h0⟩ := eventually_atTop.mp (shiftedCountFunc_uniform_local_limit ε hε)
 refine ⟨max 2 h1, fun n hn => ?_⟩
 have h := h0 n ((le_max_right _ _).trans hn) 0
 rw [wA, Int.cast_zero, zero_pow (by omega), mul_zero, neg_zero, zero_div, exp_zero, mul_one] at h
 rw [dist_eq]; convert h using 2
 have h2 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := le_max_left 2 h1; omega)
 field_simp [h2]
private lemma zS (k : ℕ) (hk : k < 32) :
 pC k = k % 2 + (k / 2) % 2 + (k / 4) % 2 + (k / 8) % 2 + (k / 16) % 2 := by
 have hs : ∀ m : ℕ, pC m = m % 2 + pC (m / 2) := fun m => by
  rcases eq_or_ne m 0 with rfl | hm
  · rfl
  · unfold pC popcount; rw [Nat.digits_def' (by omega) (by omega), List.sum_cons]
 rw [hs k, hs (k / 2), hs (k / 2 / 2), hs (k / 2 / 2 / 2), hs (k / 2 / 2 / 2 / 2)]
 simp only [Nat.div_div_eq_div_mul]; have h0 : pC (k / 32) = 0 := by rw [Nat.div_eq_of_lt hk]; rfl
 change k % 2 + (k / 2 % 2 + (k / 4 % 2 + (k / 8 % 2 + (k / 16 % 2 + pC (k / 32))))) = _
 rw [h0]; ring
private lemma wl (k : ℕ) :
 pC k = pC (k / 32) + pC (k % 32) := by
 have he : k = (k / 32) * 2 ^ 5 + k % 32 := by have := Nat.div_add_mod k 32; omega
 conv_lhs => rw [he]
 exact zm 5 (k / 32) (k % 32) (Nat.mod_lt k (by omega))

/-- Exact initial values and global two-sided `Θ(n / √(log n))` bounds for `countFunc`: `21` is the
least positive integer with `2 B(k) = B(k ^ 2)`, and there exist `0 < c₁ ≤ c₂` bounding
`countFunc n` on both sides for every `n ≥ 21`. -/
theorem countFunc_initial_and_global_bounds :
    (∀ n : ℕ, n ≤ 20 → countFunc n = 0) ∧ countFunc 21 = 1 ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, 21 ≤ n →
        c₁ * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ≤ (countFunc n : ℝ) ∧
        (countFunc n : ℝ) ≤ c₂ * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
 have hl : ∀ k : ℕ, 1 ≤ k → k ≤ 20 → 2 * pC k ≠ pC (k ^ 2) := fun k hk1 hk20 => by
  have ht : k ^ 2 < 1024 := (Nat.pow_le_pow_left hk20 2).trans_lt (by norm_num)
  rw [zS k (by omega), wl (k ^ 2), zS (k ^ 2 / 32) (by omega), zS (k ^ 2 % 32) (by omega)]
  interval_cases k <;> (intro h; cases h)
 have hr : 2 * pC 21 = pC (21 ^ 2) := by
  rw [zS 21 (by omega), wl (21 ^ 2), zS (21 ^ 2 / 32) (by omega), zS (21 ^ 2 % 32) (by omega)]; rfl
 have h5 : ∀ n : ℕ, n ≤ 20 → countFunc n = 0 := fun n hn => by
  unfold countFunc; rw [card_eq_zero, filter_eq_empty_iff]
  intro k hk; rw [mem_Icc] at hk; exact hl k hk.1 (hk.2.trans hn)
 have h6 : countFunc 21 = 1 := by
  unfold countFunc
  have : (fI 1 21).filter (fun k => 2 * pC k = pC (k ^ 2)) = {21} := by
   ext k; simp only [mem_filter, mem_Icc, mem_singleton]; constructor
   · rintro ⟨⟨h1, h2⟩, he⟩
     by_contra hne; exact hl k h1 (by omega) he
   · rintro rfl; exact ⟨⟨by omega, by omega⟩, hr⟩
  rw [this, card_singleton]
 have hg : 0 < melfiConst := by
  unfold melfiConst
  exact sqrt_pos.mpr (div_pos (log_pos one_lt_two) (mul_pos (by norm_num) pi_pos))
 have hf := countFunc_asymptotic; rw [Metric.tendsto_atTop] at hf
 rcases hf (melfiConst / 2) (half_pos hg) with ⟨hj, hh⟩; set hb : ℕ := max 21 hj
 set ratio : ℕ → ℝ := fun n => (countFunc n : ℝ) / ((n : ℝ) / √(log (n : ℝ)))
 have h0 : ∀ n : ℕ, 21 ≤ n → 0 < (n : ℝ) / √(log (n : ℝ)) := fun n hn =>
  div_pos (Nat.cast_pos.mpr (by omega))
   (sqrt_pos.mpr (log_pos (by exact_mod_cast (show 1 < n by omega))))
 have h3 : ∀ n : ℕ, 21 ≤ n → 1 ≤ countFunc n := fun n hn => by
  rw [← h6]; unfold countFunc; exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hn))
 set S : Finset ℝ := insert (melfiConst / 2) ((fI 21 hb).image ratio)
 set T : Finset ℝ := insert (2 * melfiConst) ((fI 21 hb).image ratio)
 have h9 : S.Nonempty := insert_nonempty _ _; have h4 : T.Nonempty := insert_nonempty _ _
 have h8 : 0 < S.min' h9 := by
  rcases mem_insert.mp (min'_mem S h9) with h | h
  · rw [h]; exact half_pos hg
  · rcases mem_image.mp h with ⟨n, hn, hq⟩
    rw [← hq]; dsimp only [ratio]
    exact div_pos (Nat.cast_pos.mpr (by have := h3 n (mem_Icc.mp hn).1; omega))
     (h0 n (mem_Icc.mp hn).1)
 have ha : S.min' h9 ≤ T.max' h4 := (min'_le S _ (mem_insert_self _ _)).trans
  ((by linarith : melfiConst / 2 ≤ 2 * melfiConst).trans (le_max' T _ (mem_insert_self _ _)))
 refine ⟨h5, h6, S.min' h9, T.max' h4, h8, ha, fun n hn => ?_⟩
 have hm := h0 n hn
 suffices h : S.min' h9 ≤ ratio n ∧ ratio n ≤ T.max' h4 by
  exact ⟨(le_div_iff₀ hm).mp h.1, (div_le_iff₀ hm).mp h.2⟩
 by_cases hp : n ≤ hb
 · have h7 : ratio n ∈ (fI 21 hb).image ratio := mem_image.mpr ⟨n, mem_Icc.mpr ⟨hn, hp⟩, rfl⟩
   exact ⟨min'_le S _ (mem_insert_of_mem h7), le_max' T _ (mem_insert_of_mem h7)⟩
 · have hd := hh n ((le_max_right 21 hj).trans (by omega))
   rw [dist_eq] at hd
   have ho : melfiConst / 2 ≤ ratio n := by dsimp only [ratio]; linarith [(abs_lt.mp hd).1]
   have hs : ratio n ≤ 2 * melfiConst := by dsimp only [ratio]; linarith [(abs_lt.mp hd).2]
   exact ⟨(min'_le S _ (mem_insert_self _ _)).trans ho,
    hs.trans (le_max' T _ (mem_insert_self _ _))⟩

/-- Divergence of `countFunc n / (n / log n)` to `+∞` and refutation of every finite asymptotic
constant `c ∈ ℝ` in the OEIS A083567 conjecture `p(n) = c n / log n + o(n / log n)`. -/
theorem countFunc_div_n_div_log_tendsto_atTop_and_disproof :
    Filter.Tendsto
      (fun n : ℕ => (countFunc n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      Filter.atTop Filter.atTop ∧
    ¬ ∃ c : ℝ, Filter.Tendsto
      (fun n : ℕ => (countFunc n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      Filter.atTop (nhds c) := by
 have ha : Tendsto
  (fun n : ℕ => (countFunc n : ℝ) / ((n : ℝ) / log (n : ℝ)))
  atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro B
  have h7 : 0 < melfiConst := by
   unfold melfiConst
   exact sqrt_pos.mpr (div_pos (log_pos one_lt_two) (mul_pos (by norm_num) pi_pos))
  have ht := countFunc_asymptotic; rw [Metric.tendsto_atTop] at ht
  rcases ht (melfiConst / 2) (half_pos h7) with ⟨h5, h6⟩
  set K : ℝ := max 1 (2 * max 0 B / melfiConst); obtain ⟨h9, h8⟩ := exists_nat_gt (rexp (K ^ 2))
  refine ⟨max (max 2 h5) h9, fun n hn => ?_⟩
  have hb : 2 ≤ n := ((le_max_left 2 h5).trans (le_max_left _ _)).trans hn
  have h0 : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hd := h6 n (((le_max_right 2 h5).trans (le_max_left _ _)).trans hn)
  rw [dist_eq, abs_lt] at hd
  have h3 : K ≤ √(log (n : ℝ)) := by
   have he : rexp (K ^ 2) < (n : ℝ) :=
    lt_of_lt_of_le h8 (by exact_mod_cast (le_max_right _ _).trans hn)
   have hl : K ^ 2 ≤ log (n : ℝ) := by
    rw [← Real.log_exp (K ^ 2)]; exact log_le_log (exp_pos _) he.le
   exact (sqrt_sq (by dsimp only [K]; positivity)).symm.trans_le (sqrt_le_sqrt hl)
  have h4 : (countFunc n : ℝ) / ((n : ℝ) / log (n : ℝ)) =
   ((countFunc n : ℝ) / ((n : ℝ) / √(log (n : ℝ)))) * √(log (n : ℝ)) := by
   have hg : (n : ℝ) ≠ 0 := (ncp (by omega)).ne'
   have hf : √(log (n : ℝ)) ≠ 0 := (sqrt_pos.mpr h0).ne'
   rw [div_div_eq_mul_div, div_div_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_self_sqrt h0.le]
  rw [h4]; refine (show _ ≤ max 0 B from le_max_right 0 B).trans ?_
  refine (show _ = (melfiConst / 2) * (2 * max 0 B / melfiConst) by field_simp [h7.ne']).trans_le ?_
  refine (show _ ≤ (melfiConst / 2) * K from mll (le_max_right _ _) (half_pos h7).le).trans ?_
  exact mul_le_mul (by linarith [hd.1]) h3 (by dsimp only [K]; positivity)
   (by linarith [hd.1])
 refine ⟨ha, ?_⟩
 rintro ⟨c, hc⟩; rw [Metric.tendsto_atTop] at hc; rcases hc 1 zero_lt_one with ⟨h5, h6⟩
 rcases Filter.tendsto_atTop_atTop.mp ha (c + 2) with ⟨h9, h8⟩
 have h1 := h6 (max h5 h9) (le_max_left _ _); have h2 := h8 (max h5 h9) (le_max_right _ _)
 rw [dist_eq, abs_lt] at h1; linarith
private lemma ln3 (p q t : ℤ) (hS : p ≠ 2 * q) (R : ℕ) :
 Tendsto (fun n : ℕ => (linearCountFunc p q t n : ℝ) /
  ((n : ℝ) / (log (n : ℝ)) ^ R)) atTop (nhds 0) := by
 set m : ℕ := R + 1; have hG : 0 < log 2 := log_pos one_lt_two
 have hI := joint_gaussian_moments_tendsto (2 * m) 0
 have hH := joint_gaussian_moments_tendsto 0 (2 * m); rw [Metric.tendsto_atTop] at hI hH ⊢
 rcases hI 1 zero_lt_one with ⟨ht, hu⟩; rcases hH 1 zero_lt_one with ⟨hs, hw⟩
 set hA : ℝ := (8 : ℝ) ^ (2 * m) * ((|p| : ℝ) + (|q| : ℝ) + 1) ^ (2 * m) *
  (2 * (gM (2 * m) : ℝ) + 2) * (log 2) ^ m
 intro ε hε; obtain ⟨hC, hD⟩ := exists_nat_gt
  (rexp (max (max 1 (4 * |(t : ℝ)| * log 2)) (hA / ε)))
 refine ⟨max (max 3 ht) (max hs hC), fun n hn => ?_⟩
 have hX : 3 ≤ n := ((le_max_left 3 ht).trans (le_max_left _ _)).trans hn
 have ha : (0 : ℝ) < (n : ℝ) := ncp (by omega)
 have h6 : max (max 1 (4 * |(t : ℝ)| * log 2)) (hA / ε) < log (n : ℝ) := by
  have he : rexp (max (max 1 (4 * |(t : ℝ)| * log 2)) (hA / ε)) < (n : ℝ) :=
   lt_of_lt_of_le hD (by exact_mod_cast ((le_max_right hs hC).trans (le_max_right _ _)).trans hn)
  rw [← Real.log_exp (max (max 1 (4 * |(t : ℝ)| * log 2)) (hA / ε))]
  exact log_lt_log (exp_pos _) he
 have h3 : 0 < log (n : ℝ) := lt_of_lt_of_le zero_lt_one
  (((le_max_left _ _).trans (le_max_left _ _)).trans h6.le)
 set L : ℝ := log (n : ℝ) / log 2; have h5 : 0 < L := div_pos h3 hG
 have h4 : 0 < √L := sqrt_pos.mpr h5; have e0 : 4 * |(t : ℝ)| ≤ L := (le_div_iff₀ hG).mpr
  (((le_max_right _ _).trans (le_max_left _ _)).trans h6.le)
 have hh : (1 : ℝ) ≤ |(p : ℝ) - 2 * (q : ℝ)| := by
  have : (1 : ℤ) ≤ |p - 2 * q| := Int.one_le_abs (sub_ne_zero.mpr hS)
  have hc : ((1 : ℤ) : ℝ) ≤ ((|p - 2 * q| : ℤ) : ℝ) := by exact_mod_cast this
  simpa [Int.cast_abs] using hc
 set X : ℕ → ℝ := fun k =>
  ((pC k : ℝ) - log (n : ℝ) / (2 * log 2)) / (√L / 2)
 set Y : ℕ → ℝ := fun k =>
  ((pC (k ^ 2) : ℝ) - L) / (√L / √2)
 have hP : ∀ k ∈ (fI 1 n).filter
  (fun k => p * (pC k : ℤ) = q * (pC (k ^ 2) : ℤ) + t),
  ((1 / 4 : ℝ) ^ (2 * m)) * L ^ m ≤ (2 : ℝ) ^ (2 * m) * ((|p| : ℝ) + (|q| : ℝ) + 1) ^ (2 * m) *
    (X k ^ (2 * m) + Y k ^ (2 * m)) := by
  intro k hk; have hb := (mfp hk).2
  have hd : (p : ℝ) * (pC k : ℝ) - (q : ℝ) * (pC (k ^ 2) : ℝ) = (t : ℝ) := by
   have : ((p * (pC k : ℤ) : ℤ) : ℝ) = ((q * (pC (k ^ 2) : ℤ) + t : ℤ) : ℝ) := by exact_mod_cast hb
   push_cast at this; linarith only [this]
  have hQ : ((p : ℝ) - 2 * (q : ℝ)) / 2 * L - (t : ℝ) =
   √L * (-(p : ℝ) / 2 * X k + (q : ℝ) / √2 * Y k) := by
   have hN : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr two_pos).ne'
   have hq : log 2 ≠ 0 := hG.ne'; have hr : √L ≠ 0 := h4.ne'
   have hJ : (pC k : ℝ) = L / 2 + (√L / 2) * X k := by
    dsimp only [X]; rw [mul_div_cancel₀ _ (half_pos h4).ne']; dsimp only [L]; ring
   have hi : (pC (k ^ 2) : ℝ) = L + (√L / √2) * Y k := by
    dsimp only [Y]; rw [mul_div_cancel₀ _ (div_pos h4 (sqrt_pos.mpr two_pos)).ne']; ring
   rw [← hd, hJ, hi]; field_simp [hN]; ring
  have hF : (1 / 4 : ℝ) * L ≤ |((p : ℝ) - 2 * (q : ℝ)) / 2 * L - (t : ℝ)| := by
   have h1 : (1 / 2 : ℝ) * L ≤ |((p : ℝ) - 2 * (q : ℝ)) / 2 * L| := by
    rw [abs_mul, abs_div, aop two_pos, aop h5]; have h1m := mlr hh h5.le; linarith only [h1m]
   have h2 := abs_sub_abs_le_abs_sub (((p : ℝ) - 2 * (q : ℝ)) / 2 * L) (t : ℝ)
   linarith only [h1, h2, e0]
  have hj : (1 / 4 : ℝ) * √L ≤ |-(p : ℝ) / 2 * X k + (q : ℝ) / √2 * Y k| := by
   rw [hQ, abs_mul, aop h4] at hF
   have : (1 / 4 : ℝ) * L = √L * ((1 / 4 : ℝ) * √L) := by
    refine (show _ = (1 / 4 : ℝ) * (√L * √L) by
     rw [mul_self_sqrt h5.le]).trans ?_
    ring
   rw [this] at hF; exact le_of_mul_le_mul_left hF h4
  set hv : ℝ := (|p| : ℝ) + (|q| : ℝ) + 1
  have hT : |-(p : ℝ) / 2 * X k + (q : ℝ) / √2 * Y k| ≤ 2 * hv * max |X k| |Y k| := by
   have hL : |-(p : ℝ) / 2| ≤ hv := by
    rw [abs_div, abs_neg, aop two_pos]; dsimp only [hv]
    linarith only [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)]
   have hR : |(q : ℝ) / √2| ≤ hv := by
    rw [abs_div, aop (sqrt_pos.mpr zero_lt_two)]
    have hO : |(q : ℝ)| / √2 ≤ |(q : ℝ)| := div_le_self (abs_nonneg _) (one_le_sqrt.mpr one_le_two)
    dsimp only [hv]; linarith only [abs_nonneg (p : ℝ), hO]
   refine (abs_add_le _ _).trans ?_
   rw [abs_mul, abs_mul]
   have hhv : 0 ≤ hv := by
    dsimp only [hv]; linarith only [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)]
   have m1 := mul_le_mul hL (le_max_left |X k| |Y k|) (abs_nonneg _) hhv
   have m2 := mul_le_mul hR (le_max_right |X k| |Y k|) (abs_nonneg _) hhv; linarith only [m1, m2]
  have h7 : (max |X k| |Y k|) ^ (2 * m) ≤ X k ^ (2 * m) + Y k ^ (2 * m) := by
   have hZ : 0 ≤ X k ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
   have hY : 0 ≤ Y k ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
   rcases max_cases |X k| |Y k| with ⟨he, _⟩ | ⟨he, _⟩ <;>
    (rw [he, pow_mul, sq_abs, ← pow_mul]; linarith only [hZ, hY])
  have hf := ppl (by positivity) (hj.trans hT) (2 * m)
  rw [mul_pow, pow_mul (√L), sq_sqrt h5.le, mul_pow, mul_pow] at hf
  exact hf.trans (mll h7 (by positivity))
 have h8 : (n : ℝ)⁻¹ * (∑ k ∈ fI 1 n, (X k ^ (2 * m) + Y k ^ (2 * m))) ≤
  2 * (gM (2 * m) : ℝ) + 2 := by
  have hx := hu n (((le_max_right 3 ht).trans (le_max_left _ _)).trans hn)
  have hy := hw n (((le_max_left hs hC).trans (le_max_right _ _)).trans hn)
  rw [dist_eq, abs_lt] at hx hy; simp only [stdGaussianMoment, mul_one, one_mul] at hx hy
  have he : (n : ℝ)⁻¹ * (∑ k ∈ fI 1 n, (X k ^ (2 * m) + Y k ^ (2 * m))) =
   normJointMoment (2 * m) 0 n + normJointMoment 0 (2 * m) n := by
   unfold normJointMoment; rw [sum_add_distrib, mul_add]
   simp only [pow_zero, mul_one, one_mul]; rfl
  rw [he]; linarith only [hx.2, hy.2]
 have h9 : (linearCountFunc p q t n : ℝ) / (n : ℝ) * L ^ m ≤ hA / (log 2) ^ m := by
  have hl : ((1 / 4 : ℝ) ^ (2 * m) * L ^ m) * (linearCountFunc p q t n : ℝ) ≤
   (2 : ℝ) ^ (2 * m) * ((|p| : ℝ) + (|q| : ℝ) + 1) ^ (2 * m) *
    ∑ k ∈ fI 1 n, (X k ^ (2 * m) + Y k ^ (2 * m)) := by
   unfold linearCountFunc
   calc
     _ = ∑ _k ∈ (fI 1 n).filter
      (fun k => p * (pC k : ℤ) = q * (pC (k ^ 2) : ℤ) + t),
      ((1 / 4 : ℝ) ^ (2 * m) * L ^ m) := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
     _ ≤ ∑ k ∈ fI 1 n, (2 : ℝ) ^ (2 * m) *
      ((|p| : ℝ) + (|q| : ℝ) + 1) ^ (2 * m) * (X k ^ (2 * m) + Y k ^ (2 * m)) :=
      (sls hP).trans (ssn (filter_subset _ _) fun k _ _ =>
       mul_nonneg (mul_nonneg (p2n _) (pow_nonneg (by positivity) _))
        (add_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
         (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)))
     _ = _ := (mul_sum _ _ _).symm
  have hg := mll hl (mul_nonneg (pow_nonneg zero_le_four (2 * m)) (ivn ha.le))
  have hm : (4 : ℝ) ^ (2 * m) * (n : ℝ)⁻¹ *
   (((1 / 4 : ℝ) ^ (2 * m) * L ^ m) * (linearCountFunc p q t n : ℝ)) =
   (linearCountFunc p q t n : ℝ) / (n : ℝ) * L ^ m := by
   have : (4 : ℝ) ^ (2 * m) * (1 / 4 : ℝ) ^ (2 * m) = 1 := by rw [← mul_pow]; norm_num
   rw [div_eq_mul_inv]
   linear_combination (n : ℝ)⁻¹ * L ^ m * (linearCountFunc p q t n : ℝ) * this
  have ho : (4 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m) = (8 : ℝ) ^ (2 * m) := by
   rw [← mul_pow]; norm_num
  rw [hm] at hg
  refine (hg.trans_eq (show _ = (8 : ℝ) ^ (2 * m) * ((|p| : ℝ) + (|q| : ℝ) + 1) ^ (2 * m) *
   ((n : ℝ)⁻¹ * ∑ k ∈ fI 1 n, (X k ^ (2 * m) + Y k ^ (2 * m))) by rw [← ho]; ring)).trans ?_
  dsimp only [hA]; rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hG.ne')]
  exact mll h8 (mul_nonneg (pow_nonneg (by norm_num) _)
   (pow_nonneg (by linarith only [abs_nonneg (p : ℝ), abs_nonneg (q : ℝ)]) _))
 rw [dist_eq, sub_zero, aon (dvn (ncn _) (dvn ha.le (pow_nonneg h3.le R)))]
 have hB : (linearCountFunc p q t n : ℝ) / ((n : ℝ) / log (n : ℝ) ^ R) =
  ((linearCountFunc p q t n : ℝ) / (n : ℝ) * L ^ m) * (log 2) ^ m / log (n : ℝ) := by
  dsimp only [L, m]; rw [div_pow, pow_succ]
  have hp : (log 2) ^ (R + 1) ≠ 0 := pow_ne_zero _ (log_pos one_lt_two).ne'
  field_simp [ha.ne', h3.ne', hp]
 rw [hB]
 refine (show _ ≤ (hA / (log 2) ^ m) * (log 2) ^ m / log (n : ℝ) from
  dlr (mlr h9 (pow_nonneg hG.le m))
   h3.le).trans_lt ?_
 refine (show _ = hA / log (n : ℝ) by rw [div_mul_cancel₀ _ (pow_ne_zero _ hG.ne')]).trans_lt ?_
 exact (div_lt_iff₀ h3).mpr
  (by have hlt := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) h6); linarith only [hlt])

/-- Complete phase-transition dichotomy for the linear binary-weight relation
`p B(k) = q B(k ^ 2) + t` across all `(p, q) ≠ (0, 0)`: along the critical line `p = 2 q`,
divisibility `q ∣ t` yields the universal `√(log 2 / (3 π)) n / √(log n)` asymptotic while
`¬ q ∣ t` yields identically zero solutions; off the critical line (`p ≠ 2 q`), the solution set
decays faster than `(log n) ^ (-R)` for every `R : ℕ`. -/
theorem linearCountFunc_phase_transition (p q t : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    (p = 2 * q ∧ q ∣ t →
      Filter.Tendsto
        (fun n : ℕ => (linearCountFunc p q t n : ℝ) / ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))))
        Filter.atTop (nhds melfiConst)) ∧
    (p = 2 * q ∧ ¬ q ∣ t → ∀ n : ℕ, linearCountFunc p q t n = 0) ∧
    (p ≠ 2 * q → ∀ R : ℕ,
      Filter.Tendsto
        (fun n : ℕ => (linearCountFunc p q t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ) ^ R))
        Filter.atTop (nhds 0)) := by
 refine ⟨?_, ?_, ?_⟩
 · rintro ⟨rfl, ⟨u, rfl⟩⟩
   have hM : q ≠ 0 := by
    intro h0; rcases hpq with h | h
    · exact h (by rw [h0, mul_zero])
    · exact h h0
   have hK : ∀ n : ℕ, linearCountFunc (2 * q) q (q * u) n = shiftedCountFunc (-u) n := fun n => by
    unfold linearCountFunc shiftedCountFunc
    congr 1; ext k; simp only [mem_filter, and_congr_right_iff]; intro _; constructor
    · intro h
      have : q * ((pC (k ^ 2) : ℤ) - 2 * (pC k : ℤ) - (-u)) = 0 := by linarith only [h]
      have h0' := (mul_eq_zero.mp this).resolve_left hM; dsimp only [pC] at h0' ⊢; omega
    · intro h
      have : (pC (k ^ 2) : ℤ) = 2 * (pC k : ℤ) - u := by dsimp only [pC] at h ⊢; omega
      rw [this]; ring
   rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨ht, hu⟩ := eventually_atTop.mp
    (shiftedCountFunc_uniform_local_limit (ε / 2) (half_pos hε))
   set hE : ℝ := log 2 * ((-u : ℤ) : ℝ) ^ 2
   have hW : 0 ≤ hE := mul_nonneg (log_pos one_lt_two).le (sq_nonneg _); have hz : Tendsto
    (fun n : ℕ => melfiConst * rexp (-hE / (3 * log (n : ℝ))))
    atTop (nhds melfiConst) := by
    have h0 : Tendsto (fun n : ℕ => -hE / (3 * log (n : ℝ)))
     atTop (nhds 0) := tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num)
       (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    simpa using ((Real.continuous_exp.tendsto 0).comp h0).const_mul melfiConst
   rw [Metric.tendsto_atTop] at hz; rcases hz (ε / 2) (half_pos hε) with ⟨hs, hw⟩
   refine ⟨max 2 (max ht hs), fun n hn => ?_⟩
   have hU : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := le_max_left 2 (max ht hs); omega)
   have h1 := hu n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) (-u)
   have h2 := hw n (((le_max_right _ _).trans (le_max_right _ _)).trans hn); rw [hK, dist_eq]
   rw [dist_eq] at h2
   have hB : (shiftedCountFunc (-u) n : ℝ) / ((n : ℝ) / √(log (n : ℝ))) =
    (√(log (n : ℝ)) / (n : ℝ)) * (shiftedCountFunc (-u) n : ℝ) := by
    field_simp [hU]
   rw [hB]; dsimp only [hE] at h2; have hV := abs_sub_le
    ((√(log (n : ℝ)) / (n : ℝ)) * (shiftedCountFunc (-u) n : ℝ))
    (melfiConst * rexp (-(log 2 * ((-u : ℤ) : ℝ) ^ 2) / (3 * log (n : ℝ))))
    melfiConst
   linarith
 · rintro ⟨rfl, hnd⟩ n
   unfold linearCountFunc; rw [card_eq_zero, filter_eq_empty_iff]; intro k hk h
   exact hnd ⟨2 * (pC k : ℤ) - (pC (k ^ 2) : ℤ), by linarith⟩
 · exact ln3 p q t
private lemma wB (C₀ : ℝ) (ho : 0 < C₀)
 (hr : ∀ (m P : ℕ) (θ₁ θ₂ : ℝ), 1 ≤ m → P < 2 ^ (m / 100) → θ₂ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) →
   ‖pE m P θ₁ θ₂‖ ≤ C₀ / (1 + (m : ℝ) * θ₂ ^ 2) ^ 2)
 (d m P : ℕ) (a : ℤ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hP : P < 2 ^ (m / 100)) :
 |(((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
  2 * (pC (P * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
  (2 : ℝ) ^ m * (d : ℝ)⁻¹| ≤ C₀ * (d : ℝ) ^ 4 * (2 : ℝ) ^ m / (m : ℝ) ^ 2 := by
 have hn : (0 : ℝ) < (d : ℝ) := ncp (by omega); have h0 : (0 : ℝ) < (m : ℝ) := ncp (by omega)
 have h5 : ((((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
  2 * (pC (P * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) / (2 : ℝ) ^ m : ℂ) =
  (d : ℂ)⁻¹ * ∑ j ∈ range d, pE m P (-2 * ((j : ℝ) / (d : ℝ))) ((j : ℝ) / (d : ℝ)) *
   uC (-(a : ℝ) * ((j : ℝ) / (d : ℝ))) := by
  have h9 : ∀ k ∈ range (2 ^ m), (d : ℂ)⁻¹ * (∑ j ∈ range d,
   uC (-2 * ((j : ℝ) / (d : ℝ)) * (pC (P * 2 ^ m + k) : ℝ) +
    ((j : ℝ) / (d : ℝ)) * (pC ((P * 2 ^ m + k) ^ 2) : ℝ)) * uC (-(a : ℝ) * ((j : ℝ) / (d : ℝ)))) =
   if (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
    2 * (pC (P * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)] then 1 else 0 := by
   intro k _; set dk : ℤ := (pC ((P * 2 ^ m + k) ^ 2) : ℤ) - 2 * (pC (P * 2 ^ m + k) : ℤ) - a
   have h1 : ∀ j : ℕ, uC (-2 * ((j : ℝ) / (d : ℝ)) * (pC (P * 2 ^ m + k) : ℝ) +
    ((j : ℝ) / (d : ℝ)) * (pC ((P * 2 ^ m + k) ^ 2) : ℝ)) * uC (-(a : ℝ) * ((j : ℝ) / (d : ℝ))) =
    uC ((dk : ℝ) * (j : ℝ) / (d : ℝ)) := fun j => by
    rw [← zc]; congr 1; dsimp only [dk]; push_cast; ring
   simp_rw [h1]; rw [wb d hd dk]
   have ha : (d : ℤ) ∣ dk ↔ (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
    2 * (pC (P * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have he : a - ((pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
     2 * (pC (P * 2 ^ m + k) : ℤ)) = -dk := by dsimp only [dk]; ring
    rw [he, dvd_neg]
   by_cases h : (d : ℤ) ∣ dk
   · rw [if_pos h, if_pos (ha.mp h)]
   · rw [if_neg h, if_neg (mt ha.mpr h)]
  symm; unfold pE prefixExpSum
  refine (by
   simp_rw [mul_sum, sum_mul]; rw [sum_comm]; congr 1; ext k
   simp_rw [mul_sum]; congr 1; ext j; ring : _ =
   ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ range (2 ^ m), (d : ℂ)⁻¹ * ∑ j ∈ range d,
    uC (-2 * ((j : ℝ) / (d : ℝ)) * (pC (P * 2 ^ m + k) : ℝ) +
     ((j : ℝ) / (d : ℝ)) * (pC ((P * 2 ^ m + k) ^ 2) : ℝ)) *
     uC (-(a : ℝ) * ((j : ℝ) / (d : ℝ)))).trans ?_
  rw [sum_congr rfl h9, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]; push_cast; ring
 have h7 : 0 ∈ range d := mrm (by omega)
 have hq : pE m P (-2 * ((0 : ℕ) / (d : ℝ))) ((0 : ℕ) / (d : ℝ)) *
  uC (-(a : ℝ) * ((0 : ℕ) / (d : ℝ))) = 1 := by
  unfold pE prefixExpSum
  simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, add_zero, zW, mul_one,
   sum_const, card_range, nsmul_eq_mul]
  have : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num); push_cast; exact inv_mul_cancel₀ this
 rw [← Finset.add_sum_erase _ _ h7, hq, mul_add, mul_one] at h5
 have h8 : (((((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
  2 * (pC (P * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) / (2 : ℝ) ^ m - (d : ℝ)⁻¹ : ℝ) : ℂ) =
  (d : ℂ)⁻¹ * ∑ j ∈ (range d).erase 0, pE m P (-2 * ((j : ℝ) / (d : ℝ))) ((j : ℝ) / (d : ℝ)) *
    uC (-(a : ℝ) * ((j : ℝ) / (d : ℝ))) := by
  have ht : (((((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
   2 * (pC (P * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) / (2 : ℝ) ^ m :
   ℝ) : ℂ) = (d : ℂ)⁻¹ + (d : ℂ)⁻¹ * ∑ j ∈ (range d).erase 0,
    pE m P (-2 * ((j : ℝ) / (d : ℝ))) ((j : ℝ) / (d : ℝ)) *
     uC (-(a : ℝ) * ((j : ℝ) / (d : ℝ))) := by
   push_cast; exact h5
  rw [Complex.ofReal_sub, ht]; push_cast; ring
 have h3 : ∀ j ∈ (range d).erase 0, ‖pE m P (-2 * ((j : ℝ) / (d : ℝ))) ((j : ℝ) / (d : ℝ)) *
   uC (-(a : ℝ) * ((j : ℝ) / (d : ℝ)))‖ ≤ C₀ * (d : ℝ) ^ 4 / (m : ℝ) ^ 2 := by
  intro j hj; have hl : j ≠ 0 := (Finset.mem_erase.mp hj).1
  have h4 : j < d := mrp (Finset.mem_erase.mp hj).2; rw [norm_mul, z5, mul_one]
  set θ : ℝ := if 2 * j ≤ d then (j : ℝ) / (d : ℝ) else (j : ℝ) / (d : ℝ) - 1
  have hf : pE m P (-2 * ((j : ℝ) / (d : ℝ))) ((j : ℝ) / (d : ℝ)) = pE m P (-2 * θ) θ := by
   dsimp only [θ]; split_ifs
   · rfl
   · unfold pE prefixExpSum; congr 1; refine scg rfl fun k _ => ?_
     have : -2 * ((j : ℝ) / (d : ℝ)) * (pC (P * 2 ^ m + k) : ℝ) +
      ((j : ℝ) / (d : ℝ)) * (pC ((P * 2 ^ m + k) ^ 2) : ℝ) =
      (-2 * ((j : ℝ) / (d : ℝ) - 1) * (pC (P * 2 ^ m + k) : ℝ) +
       ((j : ℝ) / (d : ℝ) - 1) * (pC ((P * 2 ^ m + k) ^ 2) : ℝ)) +
      (((pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
       2 * (pC (P * 2 ^ m + k) : ℤ) : ℤ) : ℝ) := by push_cast; ring
     change uC _ = uC _; rw [this, zw]
  have hθ_mem : θ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
   dsimp only [θ]; split_ifs with h2
   · refine ⟨by linarith [dvn (ncn j) (ncn d)], (div_le_iff₀ hn).mpr ?_⟩
     have : 2 * (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
     linarith
   · refine ⟨?_, by linarith [(dlo hn).mpr (show (j : ℝ) ≤ (d : ℝ) by
      exact_mod_cast h4.le)]⟩
     have : (d : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (show d ≤ 2 * j by omega)
     have : (1 / 2 : ℝ) ≤ (j : ℝ) / (d : ℝ) := (le_div_iff₀ hn).mpr (by linarith); linarith
  have hθ_lo : ((d : ℝ)⁻¹) ^ 2 ≤ θ ^ 2 := by
   rw [← sq_abs θ, ← sq_abs ((d : ℝ)⁻¹)]; refine ppl (abs_nonneg _) ?_ 2
   rw [aop (inv_pos.mpr hn)]; dsimp only [θ]; split_ifs with h2
   · rw [aon (dvn (ncn j) (ncn d)), ← one_div]
     exact dlr (by exact_mod_cast (show 1 ≤ j by omega)) hn.le
   · have hp : (j : ℝ) / (d : ℝ) - 1 ≤ 0 := sub_nonpos.mpr ((dlo hn).mpr (by exact_mod_cast h4.le))
     rw [abs_of_nonpos hp, show -((j : ℝ) / (d : ℝ) - 1) = ((d : ℝ) - (j : ℝ)) / (d : ℝ) by
      field_simp [hn.ne']; ring, ← one_div]
     refine dlr ?_ hn.le
     have : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h4
     linarith
  rw [hf]; refine (hr m P (-2 * θ) θ hm hP hθ_mem).trans ?_
  have hg : ((m : ℝ) / (d : ℝ) ^ 2) ^ 2 ≤ (1 + (m : ℝ) * θ ^ 2) ^ 2 := ppl (by positivity) (by
    have := mll hθ_lo h0.le; rw [inv_pow, ← div_eq_mul_inv] at this; linarith) 2
  exact (dll ho.le (by positivity) hg).trans_eq
   (by field_simp [hn.ne', h0.ne'])
 have h6 := congr_arg norm h8
 rw [Complex.norm_real, norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at h6
 have hh : |(((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
  2 * (pC (P * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) / (2 : ℝ) ^ m -
  (d : ℝ)⁻¹| ≤ C₀ * (d : ℝ) ^ 4 / (m : ℝ) ^ 2 := by
  rw [h6]
  refine (show _ ≤ (d : ℝ)⁻¹ * ∑ _j ∈ (range d).erase 0, (C₀ * (d : ℝ) ^ 4 / (m : ℝ) ^ 2) from
   mll ((nsl _ _).trans (sls h3))
    (by positivity)).trans ?_
  refine (show _ ≤ (d : ℝ)⁻¹ * ((d : ℝ) * (C₀ * (d : ℝ) ^ 4 / (m : ℝ) ^ 2)) by
   rw [sum_const, nsmul_eq_mul]
   have hs : (((range d).erase 0).card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast card_erase_le.trans_eq (card_range d)
   exact mll (mlr hs (dvn (mul_nonneg ho.le (pow_nonneg (ncn d) 4)) (sq_nonneg _)))
    (ivn hn.le)).trans_eq ?_
  exact inv_mul_cancel_left₀ hn.ne' _
 have hb := mll hh (p2n m); have hi : (2 : ℝ) ^ m ≠ 0 := (p2p _).ne'
 have hk : (2 : ℝ) ^ m * |(((range (2 ^ m)).filter (fun k => (pC ((P * 2 ^ m + k) ^ 2) : ℤ) -
  2 * (pC (P * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) / (2 : ℝ) ^ m -
  (d : ℝ)⁻¹| = |(((range (2 ^ m)).filter (fun k =>
  (pC ((P * 2 ^ m + k) ^ 2) : ℤ) - 2 * (pC (P * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
  (2 : ℝ) ^ m * (d : ℝ)⁻¹| := by
  nth_rw 1 [← aop (p2p m)]; rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hi]
 rw [hk] at hb; exact hb.trans_eq (by ring)
private lemma md2 (d : ℕ) (a : ℤ) (hd : 1 ≤ d) (C₀ C : ℝ) (hF : 0 < C₀)
 (hU : ∀ (m P : ℕ) (θ₁ θ₂ : ℝ), 1 ≤ m → P < 2 ^ (m / 100) →
  θ₂ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) → ‖pE m P θ₁ θ₂‖ ≤ C₀ / (1 + (m : ℝ) * θ₂ ^ 2) ^ 2)
 (hB : C = 32 * C₀ * (d : ℝ) ^ 4 + (20400 : ℝ) ^ 2 + 24 * (103 : ℝ) ^ 2 * (16 : ℝ) ^ 4)
 (n : ℕ) (h0 : (0 : ℝ) < (n : ℝ)) (hv : 0 < log (n : ℝ))
 (hf : log 2 ≤ 1) (hs : 20400 ≤ Nat.log 2 (n + 1)) :
 |(modCountFunc d a n : ℝ) / (n : ℝ) - (d : ℝ)⁻¹| ≤ C / log (n : ℝ) ^ 2 := by
 set M : ℕ := Nat.log 2 (n + 1)
 have hP : 4 ≤ n := by
  have h1 : 2 ^ 3 ≤ 2 ^ M := n2r (by omega)
  have h2 : 2 ^ M ≤ n + 1 := Nat.pow_log_le_self 2 (by omega); omega
 obtain ⟨_, hG, hA, _, hI⟩ := ye n hP; have hg : (0 : ℝ) < (M : ℝ) := ncp (by omega)
 set hy : ℕ → ℝ := fun k =>
  if (pC (k ^ 2) : ℤ) - 2 * (pC k : ℤ) ≡ a [ZMOD (d : ℤ)] then 1 else 0
 set hx : ℕ → ℝ := fun m =>
  (∑ k ∈ range (2 ^ m), (hy (z8 (n + 1) m * 2 ^ m + k) - (d : ℝ)⁻¹))
 set B := zH (M + 1) (n + 1)
 have h9 : (modCountFunc d a n : ℝ) / (n : ℝ) - (d : ℝ)⁻¹ =
  (n : ℝ)⁻¹ * ((∑ m ∈ B, hx m) - (hy 0 - (d : ℝ)⁻¹)) := by
  unfold modCountFunc
  have hc : (((fI 1 n).filter (fun k =>
   (pC (k ^ 2) : ℤ) - 2 * (pC k : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) = ∑ k ∈ fI 1 n, hy k := by
   dsimp only [hy]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have h1 : (∑ k ∈ fI 1 n, hy k) / (n : ℝ) - (d : ℝ)⁻¹ =
   (n : ℝ)⁻¹ * ∑ k ∈ fI 1 n, (hy k - (d : ℝ)⁻¹) := by
   rw [div_eq_inv_mul, sum_sub_distrib, sum_const,
    show (fI 1 n).card = n by simp only [Nat.card_Icc]; omega,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ h0.ne']
  rw [hc, h1, zM n (fun k => hy k - (d : ℝ)⁻¹), y9 (M + 1) (n + 1) hA (fun k => hy k - (d : ℝ)⁻¹)]
 have h5 : ∀ m : ℕ, hx m = (((range (2 ^ m)).filter (fun k =>
  (pC ((z8 (n + 1) m * 2 ^ m + k) ^ 2) : ℤ) -
   2 * (pC (z8 (n + 1) m * 2 ^ m + k) : ℤ) ≡ a [ZMOD (d : ℤ)])).card : ℝ) -
  (2 : ℝ) ^ m * (d : ℝ)⁻¹ := fun m => by
  dsimp only [hx, hy]
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const,
   card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one]; push_cast; rfl
 set hw := B.filter (fun m => M - M / 102 ≤ m); set hz := B.filter (fun m => ¬ (M - M / 102 ≤ m))
 have hQ : (n : ℝ)⁻¹ * |∑ m ∈ hw, hx m| ≤ 8 * C₀ * (d : ℝ) ^ 4 / (M : ℝ) ^ 2 := by
  have hk : ∀ m ∈ hw, |hx m| ≤ 4 * C₀ * (d : ℝ) ^ 4 / (M : ℝ) ^ 2 * (2 : ℝ) ^ m := by
   intro m hm; obtain ⟨hR, hM⟩ := mfp hm; have hl : m ≤ M := Nat.lt_succ_iff.mp (mrp (mfp hR).1)
   have ho : z8 (n + 1) m < 2 ^ (m / 100) := lt_of_lt_of_le (zV M (n + 1) m hA hl)
    (n2r (by omega))
   rw [h5]; have hb := wB C₀ hF hU d m (z8 (n + 1) m) a hd
    (by omega) ho
   have hJ : ((M : ℝ) / 2) ^ 2 ≤ (m : ℝ) ^ 2 := ppl (dvn (ncn M) zero_le_two) (by
    have : (M : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show M ≤ 2 * m by omega)
    linarith) 2
   exact hb.trans ((dll (mul_nonneg (mul_nonneg hF.le (pow_nonneg (ncn d) 4)) (p2n m))
     (pow_pos (half_pos (ncp (by omega))) 2) hJ).trans_eq (by ring))
  have hE : |∑ m ∈ hw, hx m| ≤ 4 * C₀ * (d : ℝ) ^ 4 / (M : ℝ) ^ 2 * (2 * (n : ℝ)) := calc
   |∑ m ∈ hw, hx m| ≤ ∑ m ∈ hw, 4 * C₀ * (d : ℝ) ^ 4 / (M : ℝ) ^ 2 * (2 : ℝ) ^ m :=
    (abs_sum_le_sum_abs _ _).trans (sls hk)
   _ = 4 * C₀ * (d : ℝ) ^ 4 / (M : ℝ) ^ 2 * ∑ m ∈ hw, (2 : ℝ) ^ m := (mul_sum _ _ _).symm
   _ ≤ 4 * C₀ * (d : ℝ) ^ 4 / (M : ℝ) ^ 2 * ∑ m ∈ B, (2 : ℝ) ^ m := mll (ssn
     (filter_subset _ _) fun _ _ _ => p2n _)
     (dvn (mul_nonneg (by linarith only [hF]) (pow_nonneg (ncn d) 4)) (sq_nonneg _))
   _ ≤ _ := mll (by
    have hc : (∑ m ∈ B, (2 ^ m : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
     exact_mod_cast yx (M + 1) (n + 1) hA
    push_cast at hc; rw [hc]
    linarith only [show (4 : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hP])
     (dvn (mul_nonneg (by linarith only [hF]) (pow_nonneg (ncn d) 4)) (sq_nonneg _))
  exact (mll hE (ivn h0.le)).trans_eq
   (by field_simp [h0.ne']; ring)
 have hO : (n : ℝ)⁻¹ * (|∑ m ∈ hz, hx m| + |hy 0 - (d : ℝ)⁻¹|) ≤
  6 * (103 : ℝ) ^ 2 * (16 : ℝ) ^ 4 / (M : ℝ) ^ 2 := by
  have h6 : ∀ m : ℕ, |hx m| ≤ (2 : ℝ) ^ m := fun m => by
   rw [h5]
   have h1 : 0 ≤ (((range (2 ^ m)).filter (fun k => (pC ((z8 (n + 1) m * 2 ^ m + k) ^ 2) : ℤ) -
     2 * (pC (z8 (n + 1) m * 2 ^ m + k) : ℤ) ≡
     a [ZMOD (d : ℤ)])).card : ℝ) := ncn _
   have h2 : (((range (2 ^ m)).filter (fun k => (pC ((z8 (n + 1) m * 2 ^ m + k) ^ 2) : ℤ) -
     2 * (pC (z8 (n + 1) m * 2 ^ m + k) : ℤ) ≡
     a [ZMOD (d : ℤ)])).card : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (cfl (range (2 ^ m)) _).trans_eq (card_range _)
   have h3 : 0 ≤ (2 : ℝ) ^ m * (d : ℝ)⁻¹ := mul_nonneg (p2n m) (ivn (ncn d))
   have h4 : (2 : ℝ) ^ m * (d : ℝ)⁻¹ ≤ (2 : ℝ) ^ m :=
    mlo (p2n m) (inv_le_one_of_one_le₀ (by exact_mod_cast hd))
   rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
  have ht : |hy 0 - (d : ℝ)⁻¹| ≤ 1 := by
   have h3 : 0 ≤ (d : ℝ)⁻¹ := ivn (ncn d)
   have h4 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
   dsimp only [hy]; split_ifs <;> (rw [abs_le]; constructor <;> linarith only [h3, h4])
  set q := M / 102
  have hE : |∑ m ∈ hz, hx m| + |hy 0 - (d : ℝ)⁻¹| ≤ 2 * (2 : ℝ) ^ (M - q) := by
   have h1 := ((abs_sum_le_sum_abs _ _).trans (sls fun m _ => h6 m)).trans
    (zK (M - q) hz fun m hm => by have := (mfp hm).2; omega)
   have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (M - q) := one_le_pow₀ one_le_two; linarith only [h1, ht, h2]
  have hp : (n : ℝ)⁻¹ * (2 * (2 : ℝ) ^ (M - q)) ≤ 4 * ((2 : ℝ) ^ q)⁻¹ := by
   have hN : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
    rw [← pow_succ', show M - 1 + 1 = M by omega]
   exact (mlr (iva (p2p _) hG) (mul_nonneg zero_le_two (p2n _))).trans_eq
    (p2q (by omega) (Nat.div_le_self M 102))
  have hq : (0 : ℝ) < (q : ℝ) := ncp (by dsimp only [q]; omega)
  have hh : (M : ℝ) ^ 2 ≤ (103 : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
   rw [← mul_pow]; exact ppl hg.le
    (by exact_mod_cast (show M ≤ 103 * q by dsimp only [q]; omega)) 2
  refine (show _ ≤ 4 * ((2 : ℝ) ^ q)⁻¹ from (mll hE (ivn h0.le)).trans hp).trans ?_
  refine (show _ ≤ 4 * ((16 : ℝ) ^ 4 / (q : ℝ) ^ 2) from mll
    ((inv_le_iff_one_le_mul₀ (p2p q)).mpr
     (by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]; exact w4 q))
    (by norm_num)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; have hY := mll hh
   (show (0 : ℝ) ≤ 4 * (16 : ℝ) ^ 4 by norm_num)
  have hX : 4 * (16 : ℝ) ^ 4 * ((103 : ℝ) ^ 2 * (q : ℝ) ^ 2) ≤
   6 * (103 : ℝ) ^ 2 * (16 : ℝ) ^ 4 * (q : ℝ) ^ 2 := by
   rw [show 4 * (16 : ℝ) ^ 4 * ((103 : ℝ) ^ 2 * (q : ℝ) ^ 2) =
    4 * ((103 : ℝ) ^ 2 * (16 : ℝ) ^ 4 * (q : ℝ) ^ 2) by ring,
    show 6 * (103 : ℝ) ^ 2 * (16 : ℝ) ^ 4 * (q : ℝ) ^ 2 =
    6 * ((103 : ℝ) ^ 2 * (16 : ℝ) ^ 4 * (q : ℝ) ^ 2) by ring]
   exact mlr (by norm_num) (by positivity)
  linarith
 have ha : (log (n : ℝ)) ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by
  have h1 : log (n : ℝ) ≤ 2 * (M : ℝ) := by
   have hN : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
   exact ((div_le_iff₀ (log_pos one_lt_two)).mp hI).trans
    ((mll hf (add_nonneg (ncn M) zero_le_one)).trans (by linarith only [hN]))
  exact (ppl hv.le h1 2).trans_eq (by ring)
 have hi : |(modCountFunc d a n : ℝ) / (n : ℝ) - (d : ℝ)⁻¹| ≤
  (8 * C₀ * (d : ℝ) ^ 4 + 6 * (103 : ℝ) ^ 2 * (16 : ℝ) ^ 4) / (M : ℝ) ^ 2 := by
  rw [h9, ← sfn B (fun m => M - M / 102 ≤ m), abs_mul, aop (inv_pos.mpr h0)]
  have hr : |(∑ m ∈ hw, hx m) + (∑ m ∈ hz, hx m) - (hy 0 - (d : ℝ)⁻¹)| ≤
   |∑ m ∈ hw, hx m| + (|∑ m ∈ hz, hx m| + |hy 0 - (d : ℝ)⁻¹|) := by
   have s1 := abs_sub ((∑ m ∈ hw, hx m) + ∑ m ∈ hz, hx m) (hy 0 - (d : ℝ)⁻¹)
   have s2 := abs_add_le (∑ m ∈ hw, hx m) (∑ m ∈ hz, hx m); linarith only [s1, s2]
  have hW := mll hr (ivn (ncn n)); rw [mul_add] at hW; rw [add_div]; linarith only [hW, hQ, hO]
 refine hi.trans ?_
 rw [div_le_div_iff₀ (sq_pos_of_pos hg) (sq_pos_of_pos hv)]; have hu := mll ha
  (add_nonneg (mul_nonneg (by linarith only [hF] : 0 ≤ 8 * C₀) (pow_nonneg (ncn d) 4))
   (by norm_num : (0 : ℝ) ≤ 6 * (103 : ℝ) ^ 2 * (16 : ℝ) ^ 4))
 have hJ : 0 ≤ (20400 : ℝ) ^ 2 * (M : ℝ) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
 rw [hB]; linarith only [hu, hJ]

/-- Quantitative `O(1 / (log n) ^ 2)` equidistribution and asymptotic density `1 / d` of
`B(k ^ 2) - 2 B(k)` in every residue class `a (mod d)` for all `d ≥ 1`. -/
theorem modCountFunc_equidistribution (d : ℕ) (a : ℤ) (hd : 1 ≤ d) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |(modCountFunc d a n : ℝ) / (n : ℝ) - (d : ℝ)⁻¹| ≤ C / Real.log (n : ℝ) ^ 2) ∧
    Filter.Tendsto (fun n : ℕ => (modCountFunc d a n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (d : ℝ)⁻¹) := by
 rcases prefixExpSum_uniform_bound with ⟨C₀, hF, hU⟩
 obtain ⟨C, hD, hB⟩ : ∃ x : ℝ, 0 < x ∧
  x = 32 * C₀ * (d : ℝ) ^ 4 + (20400 : ℝ) ^ 2 + 24 * (103 : ℝ) ^ 2 * (16 : ℝ) ^ 4 :=
  ⟨_, by positivity, rfl⟩
 have h7 : ∀ n : ℕ, 2 ≤ n →
  |(modCountFunc d a n : ℝ) / (n : ℝ) - (d : ℝ)⁻¹| ≤ C / log (n : ℝ) ^ 2 := by
  intro n hn; have h0 : (0 : ℝ) < (n : ℝ) := ncp (by omega)
  have hv : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hf : log 2 ≤ 1 := (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
  set M : ℕ := Nat.log 2 (n + 1)
  by_cases hC : M < 20400
  · have hT : |(modCountFunc d a n : ℝ) / (n : ℝ) - (d : ℝ)⁻¹| ≤ 1 := by
     have h1 : 0 ≤ (modCountFunc d a n : ℝ) / (n : ℝ) := dvn (ncn _) (ncn _)
     have h2 : (modCountFunc d a n : ℝ) / (n : ℝ) ≤ 1 := (dlo h0).mpr (by
      unfold modCountFunc
      exact_mod_cast (cfl (fI 1 n) _).trans_eq (by simp))
     have h3 : 0 ≤ (d : ℝ)⁻¹ := ivn (ncn d)
     have h4 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
     rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
    have hj : n ≤ 2 ^ (M + 1) := (Nat.lt_succ_self n).le.trans
     (Nat.lt_pow_succ_log_self one_lt_two (n + 1)).le
    have h8 : log (n : ℝ) ≤ 20400 := by
     have h1 := log_le_log h0 (show (n : ℝ) ≤ (2 : ℝ) ^ (M + 1) by exact_mod_cast hj)
     have h2 : ((M + 1 : ℕ) : ℝ) ≤ 20400 := by exact_mod_cast hC
     rw [log_pow] at h1; exact h1.trans ((mll hf (ncn _)).trans (by linarith only [h2]))
    exact hT.trans ((le_div_iff₀ (sq_pos_of_pos hv)).mpr (by
     have hL := ppl hv.le h8 2
     have e0 : 0 ≤ 32 * C₀ * (d : ℝ) ^ 4 + 24 * (103 : ℝ) ^ 2 * (16 : ℝ) ^ 4 :=
       add_nonneg (mul_nonneg (by linarith only [hF]) (pow_nonneg (ncn d) 4)) (by norm_num)
     rw [hB]; linarith only [hL, e0]))
  · exact md2 d a hd C₀ C hF hU hB n h0 hv hf (Nat.not_lt.mp hC)
 refine ⟨⟨C, hD, h7⟩, ?_⟩
 rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨hK, hH⟩ := exists_nat_gt (rexp (√(C / ε)))
 refine ⟨max 2 hK, fun n hn => ?_⟩
 have hV : 2 ≤ n := (le_max_left _ _).trans hn
 have hv : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
 have hS : √(C / ε) < log (n : ℝ) := by
  have he : rexp (√(C / ε)) < (n : ℝ) :=
   lt_of_lt_of_le hH (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [← Real.log_exp (√(C / ε))]; exact log_lt_log (exp_pos _) he
 have hL : C / ε < log (n : ℝ) ^ 2 := by
  rw [← sq_sqrt (dvn hD.le hε.le)]; exact pow_lt_pow_left₀ hS (sqrt_nonneg _) (by omega)
 rw [dist_eq]; exact (h7 n hV).trans_lt
    ((div_lt_iff₀ (pow_pos (log_pos (by exact_mod_cast (show 1 < n by omega))) 2)).mpr
     (by linarith only [(div_lt_iff₀ hε).mp hL]))

end LocalLimitAndMelfiTheorems
end OeisA083567

end
