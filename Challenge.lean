module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

namespace OeisA083567

def popcount (k : ℕ) : ℕ :=
  (Nat.digits 2 k).sum

def countFunc (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => 2 * popcount k = popcount (k ^ 2))).card

def shiftedCountFunc (t : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => (popcount (k ^ 2) : ℤ) - 2 * (popcount k : ℤ) = t)).card

def linearCountFunc (p q t : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter
    (fun k => p * (popcount k : ℤ) = q * (popcount (k ^ 2) : ℤ) + t)).card

def modCountFunc (d : ℕ) (a : ℤ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter
    (fun k => (popcount (k ^ 2) : ℤ) - 2 * (popcount k : ℤ) ≡ a [ZMOD (d : ℤ)])).card

noncomputable def melfiConst : ℝ :=
  Real.sqrt (Real.log 2 / (3 * Real.pi))

noncomputable def unitChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * x * Complex.I)

noncomputable def prefixExpSum (m P : ℕ) (θ₁ θ₂ : ℝ) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m),
    unitChar (θ₁ * (popcount (P * 2 ^ m + k) : ℝ) +
      θ₂ * (popcount ((P * 2 ^ m + k) ^ 2) : ℝ))

def stdGaussianMoment : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | r + 2 => (r + 1) * stdGaussianMoment r

noncomputable def normJointMoment (r s n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
    (((popcount k : ℝ) - Real.log (n : ℝ) / (2 * Real.log 2)) /
      (Real.sqrt (Real.log (n : ℝ) / Real.log 2) / 2)) ^ r *
    (((popcount (k ^ 2) : ℝ) - Real.log (n : ℝ) / Real.log 2) /
      (Real.sqrt (Real.log (n : ℝ) / Real.log 2) / Real.sqrt 2)) ^ s

theorem prefixExpSum_uniform_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (m P : ℕ) (θ₁ θ₂ : ℝ),
      1 ≤ m → P < 2 ^ (m / 100) → θ₂ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) →
        ‖prefixExpSum m P θ₁ θ₂‖ ≤ C₀ / (1 + (m : ℝ) * θ₂ ^ 2) ^ 2 := by sorry

theorem joint_gaussian_moments_tendsto (r s : ℕ) :
    Filter.Tendsto (normJointMoment r s) Filter.atTop
      (nhds ((stdGaussianMoment r * stdGaussianMoment s : ℕ) : ℝ)) := by sorry

theorem shiftedCountFunc_uniform_local_limit (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℤ,
      |(Real.sqrt (Real.log (n : ℝ)) / (n : ℝ)) * (shiftedCountFunc t n : ℝ) -
        melfiConst * Real.exp (-(Real.log 2 * (t : ℝ) ^ 2) / (3 * Real.log (n : ℝ)))| < ε := by
  sorry

theorem countFunc_asymptotic :
    Filter.Tendsto
      (fun n : ℕ => (countFunc n : ℝ) / ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))))
      Filter.atTop (nhds melfiConst) := by sorry

theorem countFunc_initial_and_global_bounds :
    (∀ n : ℕ, n ≤ 20 → countFunc n = 0) ∧ countFunc 21 = 1 ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, 21 ≤ n →
        c₁ * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) ≤ (countFunc n : ℝ) ∧
        (countFunc n : ℝ) ≤ c₂ * ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by sorry

theorem countFunc_div_n_div_log_tendsto_atTop_and_disproof :
    Filter.Tendsto
      (fun n : ℕ => (countFunc n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      Filter.atTop Filter.atTop ∧
    ¬ ∃ c : ℝ, Filter.Tendsto
      (fun n : ℕ => (countFunc n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      Filter.atTop (nhds c) := by sorry

theorem linearCountFunc_phase_transition (p q t : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    (p = 2 * q ∧ q ∣ t →
      Filter.Tendsto
        (fun n : ℕ => (linearCountFunc p q t n : ℝ) / ((n : ℝ) / Real.sqrt (Real.log (n : ℝ))))
        Filter.atTop (nhds melfiConst)) ∧
    (p = 2 * q ∧ ¬ q ∣ t → ∀ n : ℕ, linearCountFunc p q t n = 0) ∧
    (p ≠ 2 * q → ∀ R : ℕ,
      Filter.Tendsto
        (fun n : ℕ => (linearCountFunc p q t n : ℝ) / ((n : ℝ) / Real.log (n : ℝ) ^ R))
        Filter.atTop (nhds 0)) := by sorry

theorem modCountFunc_equidistribution (d : ℕ) (a : ℤ) (hd : 1 ≤ d) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |(modCountFunc d a n : ℝ) / (n : ℝ) - (d : ℝ)⁻¹| ≤ C / Real.log (n : ℝ) ^ 2) ∧
    Filter.Tendsto (fun n : ℕ => (modCountFunc d a n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (d : ℝ)⁻¹) := by sorry

end OeisA083567

end
