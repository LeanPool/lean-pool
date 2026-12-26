/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ForwardShiftFilter
public import LeanPool.C182DirectionalRank.C182Physical.ShiftRestriction
public import LeanPool.C182DirectionalRank.C182Rank.FourierTranslation
import Mathlib.Tactic.Ring

/-! Physical finite forward translations and their exact Fourier multiplier.
The small-arc remainder bound is an L² norm bound, not a bound for a
single frequency or for one fixed spatial input. -/

@[expose] public section
noncomputable section
namespace C182TriadOp
open MeasureTheory Set C182Rank U22P FourierTransform
open scoped FourierTransform
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- Finite weighted sum of forward spatial translations by integer multiples of the shift. -/
def forwardFilter (m : ℕ) (a : X) (v : SpatialL2 X) : SpatialL2 X :=
  ∑ j ∈ highShifts m, ∑ l ∈ Finset.range (2*m-j+1), shiftWeight m j l • spatialShiftL2
      (((j+l:ℕ):ℝ) • a) v

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem phase_nsmul (a ξ : X) (n : ℕ) : translationPhase ((n:ℝ) • a) ξ=(translationPhase a
    ξ)^n := by
  unfold translationPhase
  rw [← Complex.exp_natCast_mul, real_inner_smul_right]
  congr 1
  push_cast
  ring

private theorem lpSum_rep {ι : Type*} [Countable ι] (s : Finset ι) (f : ι → SpatialL2 X) (g : ι →
    X → ℂ)
    (h : ∀ i, ⇑(f i) =ᵐ[volume] g i) : ⇑(∑ i ∈ s, f i) =ᵐ[volume] (fun x => ∑ i ∈ s, g i x) := by
  filter_upwards [Lp.coeFn_fun_finsetSum s f,ae_all_iff.mpr h] with x hx H
  rw [hx]; simp only [H]

theorem forwardFilter_spectrum (m : ℕ) (a : X) (v : SpatialL2 X) :
    ⇑(𝓕 (forwardFilter m a v) : SpatialL2 X) =ᵐ[volume] (fun ξ => shiftFilter m (translationPhase
        a ξ)*(𝓕 v : SpatialL2 X) ξ) := by
  let U := Lp.fourierTransformₗᵢ X ℂ
  change ⇑(U (forwardFilter m a v)) =ᵐ[volume] _
  simp only [forwardFilter,map_sum,map_smul]
  have H (j l : ℕ) : ⇑(shiftWeight m j l • U (spatialShiftL2 (((j+l:ℕ):ℝ) • a) v)) =ᵐ[volume]
      (fun ξ => shiftWeight m j l * (translationPhase a ξ)^(j+l)*(𝓕 v : SpatialL2 X) ξ) := by
    filter_upwards [Lp.coeFn_smul (shiftWeight m j l) (U (spatialShiftL2 (((j+l:ℕ):ℝ) • a) v)),
      fourier_spatialShift_ae (((j+l:ℕ):ℝ) • a) v] with ξ ht hp
    rw [ht]; change shiftWeight m j l * (𝓕 (spatialShiftL2 (((j+l:ℕ):ℝ) • a) v) : SpatialL2 X) ξ=_
    rw [hp,phase_nsmul,mul_assoc]
  have inner (j : ℕ) := lpSum_rep (Finset.range (2*m-j+1)) _ _ (H j)
  apply (lpSum_rep (highShifts m) _ _ inner).trans
  filter_upwards with ξ
  simp only [shiftFilter,Finset.sum_mul]

theorem forwardFilter_remainder {m : ℕ} (hm : 1 ≤ m) (a : X) (v : SpatialL2 X)
    (arc : ∀ᵐ ξ ∂volume, ‖1 - translationPhase a ξ‖ ≤ 1 / 16 ∨ (𝓕 v : SpatialL2 X) ξ = 0) :
    ‖v-forwardFilter m a v‖ ≤ (1/4:ℝ)*‖v‖ := by
  let U := Lp.fourierTransformₗᵢ X ℂ
  let V := forwardFilter m a v
  have rep := forwardFilter_spectrum m a v
  have err : ⇑(U (v-V)) =ᵐ[volume] (fun ξ => (1-shiftFilter m (translationPhase a ξ))*(U v) ξ) := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (U v) (U V),rep] with ξ h k
    rw [h]; change (U v) ξ-(U V) ξ = _; change (U V) ξ=shiftFilter m (translationPhase a ξ)*(U
        v) ξ at k; rw [k]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖v-V‖^2≤_
  rw [←U.norm_map (v-V),←U.norm_map v,normSq_of_rep _ err,mul_pow,
      normSq_of_rep (U v) (Filter.EventuallyEq.rfl),←integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg
      _) (((memLp_two_iff_integrable_sq_norm (Lp.memLp (U v)).aestronglyMeasurable).mp (Lp.memLp
      (U v))).const_mul _)
  filter_upwards [arc] with ξ h
  rw [norm_mul,mul_pow]
  rcases h with h|h
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (shiftFilter_error hm
      (translationPhase_norm a ξ) h) 2) (sq_nonneg _)
  · change (U v) ξ=0 at h; simp [h]

end C182TriadOp
