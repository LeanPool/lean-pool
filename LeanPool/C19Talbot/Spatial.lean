/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.GaussSupport
public import LeanPool.C19Talbot.SpatialNative

/-! # Fractional Talbot translations on the three-dimensional torus -/

@[expose] public section

open LeanDirac C19SpeedLimit C19Wigner Complex ComplexConjugate Filter C19Core.CoarseGraining
open scoped Topology

namespace C19Talbot
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem unitPhase_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    unitPhase (∑ i ∈ s, f i) = ∏ i ∈ s, unitPhase (f i) := by
  simp only [unitPhase, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

theorem spatialAngle_add (m : IntegerMode) (x y : LatticeMomentum) :
    spatialAngle m (x + y) = spatialAngle m x + spatialAngle m y := by
  simp [spatialAngle, momentumDot, mul_add, Finset.sum_add_distrib]

/-- Any single-axis multiplier expressed by translates gives the product
translation law on general three-dimensional input. Amplitudes and the
set of occupied wave vectors need no product structure. -/
theorem spatial_product_revival (m : ι → IntegerMode) (a : ι → ℂ) (angle : ℝ)
    (w : κ → ℂ) (shift : κ → ℝ)
    (h : ∀ n : ℤ, unitPhase (angle * (n : ℝ)^2) =
      ∑ r, w r * unitPhase ((n : ℝ) * shift r)) (x : LatticeMomentum) :
    spatialQuadratic m a angle x =
      ∑ r : Fin 3 → κ, (∏ d, w (r d)) * spatialInitial m a (x + fun d => shift (r d)) := by
  unfold spatialQuadratic spatialInitial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hphase : unitPhase (angle * momentumSq (realMode (m i))) =
      ∑ r : Fin 3 → κ, ∏ d, w (r d) * unitPhase (((m i d : ℤ) : ℝ) * shift (r d)) := by
    unfold momentumSq
    rw [Finset.mul_sum, unitPhase_sum]
    simp only [realMode, h]
    exact Fintype.prod_sum (fun d r => w r * unitPhase ((m i d : ℝ) * shift r))
  rw [hphase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.prod_mul_distrib, ← unitPhase_sum, spatialAngle_add, unitPhase_add]
  unfold spatialAngle momentumDot realMode
  ring

/-- Each of the three axes contributes an independent Gauss weight to
the exact rational-time translation of the same input profile. -/
theorem spatial_rational_revival (m : ι → IntegerMode) (a : ι → ℂ)
    (p : ℤ) (q : ℕ) [NeZero q] (x : LatticeMomentum) :
    spatialQuadratic m a ((p : ℝ) / q * (2 * Real.pi)) x =
      ∑ r : Fin 3 → ZMod q, (∏ d, gaussWeight p q (r d)) *
        spatialInitial m a (x + fun d => translateBy q (r d)) := by
  apply spatial_product_revival
  intro n
  simp_rw [real_rational_chirp, translated_harmonic]
  exact (gauss_reconstruct p q (n : ZMod q)).symm

/-- The exact nonzero translations in three dimensions are the Cartesian
product of the permitted single-axis translations. -/
theorem spatial_even_weight_ne_zero_iff {p : ℤ} {k : ℕ} [NeZero (2 * k)]
    (hp : IsCoprime p ((2 * k : ℕ) : ℤ)) (r : Fin 3 → ZMod (2 * k)) :
    (∏ d, gaussWeight p (2 * k) (r d)) ≠ 0 ↔ ∀ d, (r d).val % 2 = k % 2 := by
  classical
  simp [Finset.prod_ne_zero_iff, even_weight_ne_zero_iff hp]

/-- A full three-dimensional reduced even revival has exactly k cubed
nonzero translation coefficients when the denominator is 2k. -/
theorem spatial_even_weight_count {p : ℤ} {k : ℕ} [NeZero (2 * k)]
    (hp : IsCoprime p ((2 * k : ℕ) : ℤ)) :
    Nat.card {r : Fin 3 → ZMod (2 * k) // (∏ d, gaussWeight p (2 * k) (r d)) ≠ 0} = k^3 := by
  let survivors :
      {r : Fin 3 → ZMod (2 * k) // (∏ d, gaussWeight p (2 * k) (r d)) ≠ 0} ≃
        (Fin 3 → Fin k) :=
    (Equiv.subtypeEquivRight (spatial_even_weight_ne_zero_iff hp)).trans
      (Equiv.subtypePiEquivPi.trans (Equiv.piCongrRight fun _ => (evenSurvivors k).symm))
  rw [Nat.card_congr survivors]
  simp

/-- At a reduced odd denominator the squared magnitude of each of the
three-dimensional weights is the reciprocal denominator cubed. -/
theorem spatial_odd_weight_normSq {p : ℤ} {q : ℕ} [NeZero q]
    (hp : IsCoprime p (q : ℤ)) (hq : Odd q) (r : Fin 3 → ZMod q) :
    normSq (∏ d, gaussWeight p q (r d)) = ((q : ℝ)⁻¹)^3 := by
  rw [map_prod]
  simp [gaussWeight_odd_normSq hp hq]

/-- A quarter-revival shift either stays put or spans half the circle. -/
def quarterAxisShift (b : Bool) : ℝ := if b then Real.pi else 0

/-- Corresponding amplitude for one axis in the quarter-revival formula. -/
def quarterAxisWeight (b : Bool) : ℂ := if b then quarterShift else quarterStay

/-- The exact wave at a quarter revival is the sum of the eight half-period
translations, including for finite bands containing coupled directions. -/
theorem spatial_quarter_revival (m : ι → IntegerMode) (a : ι → ℂ)
    (x : LatticeMomentum) :
    spatialQuadratic m a (Real.pi / 2) x =
      ∑ r : Fin 3 → Bool, (∏ d, quarterAxisWeight (r d)) *
        spatialInitial m a (x + fun d => quarterAxisShift (r d)) := by
  apply spatial_product_revival
  intro n
  rw [quarter_multiplier, Fintype.sum_bool]
  simp [quarterAxisShift, quarterAxisWeight, unitPhase,
    mul_comm (n : ℝ) Real.pi, add_comm quarterStay]

/-- Every quarter-revival translation has a nonzero coefficient. This
counts terms; coincidences of profiles for special inputs are allowed. -/
theorem spatial_quarter_eight :
    Nat.card (Fin 3 → Bool) = 8 ∧ ∀ r : Fin 3 → Bool, (∏ d, quarterAxisWeight (r d)) ≠ 0 := by
  refine ⟨by simp, ?_⟩
  intro r
  apply Finset.prod_ne_zero_iff.mpr
  intro d _
  cases r d <;> intro h <;> have hr := congrArg Complex.re h <;>
    norm_num [quarterAxisWeight, quarterStay, quarterShift] at hr

end
end C19Talbot
