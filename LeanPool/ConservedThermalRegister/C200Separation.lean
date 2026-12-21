/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200AllRates

/-! # Physical coded messages versus exact location of the hidden uniform origin -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 Finset Jump
open scoped ENNReal NNReal

/-- The alphabet for K tagged cyclic exports uses exactly K*d bits. This is
an interface size, not a bound on microscopic attempts or work per report. -/
theorem output_card (K d : ℕ) : Fintype.card (Fin K → G d) = 2 ^ (K * d) := by
  simp [G, ZMod.card, ← pow_mul, Nat.mul_comm]

/-- A fixed strict positive overlap below one that is valid even without a
separate proof that the original overlap is strictly below one. -/
def originBase (u T : ℝ) :=
  (latticeOverlap (thermalSite u T)).toReal / 2

/-- On the very same site law the fair-origin task requires at least logarithmically
many reports in d/ε, uniformly over all randomized estimators at all depths. -/
theorem origin_log_necessary (u : ℝ) {T : ℝ} (hT : 0 < T) {d K : ℕ} (hd : 0 < d)
    (D : (Fin K → G d) → G d → ℝ≥0∞) (hn : ∀ y, ∑ g, D y g ≤ 1) {ε : ℝ} (he : 0 < ε)
    (he' : ε ≤ 1 / 2)
    (ok : 1 - ε ≤ experiment K (chargeMass (thermalSite u T) d) (fun g y => (D y g).toReal)) :
    Real.log ((d : ℝ) / (4 * ε)) / (-Real.log (originBase u T)) ≤ K :=
  by
  let w := thermalSite u T
  let b := originBase u T
  have range :=
    overlap_range w (thermalSite_norm u hT) (thermalSite_pos u hT _) (thermalSite_pos u hT _)
  have bp : 0 < b := by exact div_pos range.1 (by norm_num)
  have b1 : b < 1 := by change (latticeOverlap w).toReal / 2 < 1; linarith only [range.2]
  have bd : b ≤ (latticeOverlap w).toReal := by
    change (latticeOverlap w).toReal / 2 ≤ _
    linarith only [range.1]
  have dx : 0 < (d : ℝ) := by exact_mod_cast hd
  have le :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le bd K) dx.le).trans
      (integer_origin_necessary w (thermalSite_norm u hT) d K D hn he' ok)
  have lh := Real.log_le_log (mul_pos dx (pow_pos bp K)) le
  rw [Real.log_mul dx.ne' (pow_pos bp K).ne', Real.log_pow] at lh
  change Real.log ((d : ℝ) / (4 * ε)) / (-Real.log b) ≤ K
  rw [div_le_iff₀ (neg_pos.mpr (Real.log_neg bp b1)), Real.log_div dx.ne' (by positivity)]
  linarith

/-- A positive, strictly subunit bound on the decoder's Bhattacharyya factor
whenever the underlying write capacity is positive. -/
def liftBase (u T : ℝ) :=
  (1 + Real.sqrt (1 - (integerCapacity (thermalSite u T)) ^ 2)) / 2

/-- Logarithmically many *ideal* emissions suffice to locate the fair origin
at error epsilon. Physical claims at growing K need their own K times mixing
error; this theorem deliberately does not drop that penalty. -/
theorem origin_log_sufficient (u : ℝ) {T : ℝ} (hT : 0 < T)
    (hC : 0 < integerCapacity (thermalSite u T)) {d K : ℕ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε)
    (enough : Real.log ((d : ℝ) / (2 * ε)) / (-Real.log (liftBase u T)) ≤ K) :
    experiment K (chargeMass (thermalSite u T) d)
        (fun g y => chargeLoss g (originDecoder K d (chargeMass (thermalSite u T) d) y)) ≤
      ε :=
  by
  let w := thermalSite u T
  let β := Real.sqrt (1 - (integerCapacity w) ^ 2)
  let b := liftBase u T
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have ltβ : β < 1 := by
    dsimp [β]; by_cases h : 0 ≤ 1 - (integerCapacity w) ^ 2
    · have a := Real.sq_sqrt h
      have t : 0 < (integerCapacity w) ^ 2 := sq_pos_of_pos hC
      nlinarith
    · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  have bp : 0 < b := by change 0 < (1 + β) / 2; linarith
  have b1 : b < 1 := by change (1 + β) / 2 < 1; linarith
  have bd : β ≤ b := by change β ≤ (1 + β) / 2; linarith
  have dx : 0 < (d : ℝ) := by exact_mod_cast hd
  change Real.log ((d : ℝ) / (2 * ε)) / (-Real.log b) ≤ K at enough
  rw [div_le_iff₀ (neg_pos.mpr (Real.log_neg bp b1)),
    Real.log_div dx.ne' (by positivity)] at enough
  have lh : Real.log ((d : ℝ) * b ^ K) ≤ Real.log (2 * ε) := by
    rw [Real.log_mul dx.ne' (pow_pos bp K).ne', Real.log_pow]; linarith
  have vb := (Real.log_le_log_iff (mul_pos dx (pow_pos bp K)) (by positivity)).mp lh
  have bound := integer_origin_capacity_bound w (thermalSite_norm u hT) K d
  exact
    bound.trans
      (by
        change (d : ℝ) * (β ^ K / 2) ≤ ε
        nlinarith only [vb, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ bd K) dx.le])

end C200.Physical.Patch.Array
