/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B194.BlockKL

/-! Actual CP38 geometric overlap, related by the exact square-root
RN density to the fully integrated CP46 forward/reverse held law. -/

@[expose] public section
namespace U12B197
open Set MeasureTheory Filter A62U12.Ideal U12B161 U12B164 U12B169 U12B194
open U12B182 U12B188
open A62U12.Path hiding density flux
open scoped ENNReal NNReal
noncomputable section



variable {α : Type*} [MeasurableSpace α] (L R : Measure α)

/-- Square root of the Radon–Nikodym derivative, taken through its real value. -/
def rootRN (z : α) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (L.rnDeriv R z).toReal)

theorem root_rn_meas : Measurable (rootRN L R) :=
  (((Measure.measurable_rnDeriv L R).ennreal_toReal).sqrt).ennreal_ofReal

theorem root_rn_square {z : α} (fin : L.rnDeriv R z ≠ ∞) :
    rootRN L R z * rootRN L R z=L.rnDeriv R z := by
  unfold rootRN
  rw [←ENNReal.ofReal_mul (Real.sqrt_nonneg _),Real.mul_self_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal fin]

/-- Tilting the exact midpoint once more by the same root gives the
forward law, not an independently regularized approximation. -/
theorem root_midpoint_tilt [SigmaFinite L] [SigmaFinite R] (ac : L ≪ R) :
    (R.withDensity (rootRN L R)).withDensity (rootRN L R)=L := by
  rw [←withDensity_mul R (root_rn_meas L R) (root_rn_meas L R)]
  have e : (rootRN L R * rootRN L R)=ᵐ[R] L.rnDeriv R := by
    filter_upwards [Measure.rnDeriv_lt_top L R] with z fin
    exact root_rn_square L R fin.ne
  rw [withDensity_congr_ae e,Measure.withDensity_rnDeriv_eq L R ac]

theorem llr_root_point (z : α) :
    Real.log ((rootRN L R z).toReal)=(1/2)*llr L R z := by
  unfold rootRN llr
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  rcases (eq_or_lt_of_le (ENNReal.toReal_nonneg (a:=L.rnDeriv R z))).symm with pos|zero
  · rw [Real.log_sqrt pos.le]
    ring
  · rw [←zero,Real.sqrt_zero,Real.log_zero,mul_zero]

variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (d : X → Bool) (k : ℕ)

omit [DecidableEq X] in
theorem overlap_sigma : SigmaFinite (overlap C d k) := by
  unfold overlap
  infer_instance

omit [DecidableEq X] in
theorem native_forward_root_tilt :
    (overlap C d k).withDensity (rootRN (U12B169.law C d k) (U12B169.law (reversedRival C) d k))=
      U12B169.law C d k := by
  classical
  rw [overlap_is_rn_tilt C d k]
  exact root_midpoint_tilt _ _ (mutually_ac C d k).1

omit [DecidableEq X] in
theorem native_forward_ac_overlap : U12B169.law C d k≪overlap C d k := by
  classical
  rw [←native_forward_root_tilt C d k]
  exact withDensity_absolutelyContinuous _ _

omit [DecidableEq X] in
theorem overlap_mass_le :
    overlap C d k univ≤U12B169.law C d k univ :=
  overlap_on_symmetric C d k MeasurableSet.univ (fun _=>Iff.rfl)

omit [DecidableEq X] in
/-- Actual held-law log likelihood to its geometric overlap is one
half the true microscopic forward/reversal log likelihood L-a.e. -/
theorem native_half_llr :
    llr (U12B169.law C d k) (overlap C d k)=ᵐ[U12B169.law C d k]
      fun z=>(1/2)*llr (U12B169.law C d k) (U12B169.law (reversedRival C) d k) z := by
  classical
  let L := U12B169.law C d k
  let R := U12B169.law (reversedRival C) d k
  let M := overlap C d k
  let _ : SigmaFinite M := overlap_sigma C d k
  have e : L.rnDeriv M=ᵐ[M] rootRN L R := by
    have t := Measure.rnDeriv_withDensity M (root_rn_meas L R)
    have w : M.withDensity (rootRN L R)=L := native_forward_root_tilt C d k
    rw [w] at t
    exact t
  filter_upwards [(native_forward_ac_overlap C d k) e] with z hz
  change Real.log ((L.rnDeriv M z).toReal)=_
  rw [hz,llr_root_point]

end
end U12B197
