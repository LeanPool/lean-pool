/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Scale
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # One-axis spreading on a sequence of actual native ticks -/

@[expose] public section

namespace Gouy

open C19Airy Ehrenfest Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- Resolved axial width, bounded away from zero for the stable native steps. -/
def resolution (level : ℕ) : ℕ := level + 100

/-- The transverse widths are the square of the axial width. -/
def beamWidth (level : ℕ) (axis : Fin 3) : ℝ :=
  if axis = 0 then resolution level else (resolution level : ℝ) ^ 2

/-- Coordinate conversion from the turns chart to unit Gaussian momenta. -/
def beamScale (level : ℕ) (axis : Fin 3) : ℝ := 2 * Real.pi * beamWidth level axis

/-- The integer update index for the readout at the chosen width. -/
def beamTick (level : ℕ) : ℕ := resolution level ^ 4

/-- The native step makes that tick correspond to the chosen spreading time. -/
def beamStep (time : ℝ) (level : ℕ) : ℝ :=
  19 * time / (6 * (resolution level : ℝ) ^ 2)

theorem resolution_lower (level : ℕ) : (100 : ℝ) ≤ resolution level := by
  exact_mod_cast (show 100 ≤ resolution level by unfold resolution; omega)

theorem resolution_pos (level : ℕ) : (0 : ℝ) < resolution level :=
  lt_of_lt_of_le (by norm_num) (resolution_lower level)

theorem beamScale_pos (level : ℕ) (i : Fin 3) : 0 < beamScale level i := by
  have h := resolution_pos level
  unfold beamScale beamWidth
  split <;> positivity

theorem beamStep_pos {time : ℝ} (ht : 0 < time) (level : ℕ) :
    0 < beamStep time level := by
  have h := resolution_pos level
  unfold beamStep
  positivity

theorem beamStep_small {time : ℝ} (ht : time ≤ 1) (level : ℕ) :
    beamStep time level ≤ 1 / 25 := by
  have h := resolution_lower level
  have hp := resolution_pos level
  unfold beamStep
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

theorem beam_stable {time : ℝ} (ht : 0 < time) (ht' : time ≤ 1) (level : ℕ) :
    StableStep (beamStep time level) :=
  step_stable_small _ (beamStep_pos ht level) (beamStep_small ht' level)

private theorem resolution_tendsto :
    Tendsto (fun level : ℕ => (resolution level : ℝ)) atTop atTop := by
  simpa [resolution] using
    tendsto_atTop_add_const_right atTop (100 : ℝ) tendsto_natCast_atTop_atTop

private theorem resolution_inv_tendsto :
    Tendsto (fun level : ℕ => (resolution level : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp resolution_tendsto

theorem radian_rescale (level : ℕ) (k : Fin 3 → ℝ) (i : Fin 3) :
    radians (liftScaled (beamScale level) k) i = k i / beamWidth level i := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hw : beamWidth level i ≠ 0 := fun h => by
    simpa [beamScale, h] using beamScale_pos level i
  unfold radians liftScaled beamScale
  field_simp

theorem rescaled_parabolic (time : ℝ) (level : ℕ) (k : Fin 3 → ℝ) :
    (beamTick level : ℝ) *
        parabolicAngle (beamStep time level) (liftScaled (beamScale level) k) =
      time * ((k 0) ^ 2 + ((k 1) ^ 2 + (k 2) ^ 2) / (resolution level : ℝ) ^ 2) := by
  have hn := (resolution_pos level).ne'
  simp only [parabolicAngle, radian_rescale, Fin.sum_univ_three, beamTick, Nat.cast_pow,
    beamStep, beamWidth, ite_true, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, ite_false]
  field_simp
  ring

theorem band_bound (level : ℕ) (k : Fin 3 → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hk : ∀ i, |k i| ≤ R) (i : Fin 3) :
    |radians (liftScaled (beamScale level) k) i| ≤ R / (resolution level : ℝ) := by
  have hm := resolution_pos level
  have hlarge := resolution_lower level
  have hwidth : (resolution level : ℝ) ≤ beamWidth level i := by
    unfold beamWidth
    split
    · rfl
    · nlinarith
  have hp := lt_of_lt_of_le hm hwidth
  rw [radian_rescale, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (hk i) hp.le).trans
    (div_le_div_of_nonneg_left hR hm hwidth)

theorem beam_budget_eq (time R : ℝ) (level : ℕ) :
    (beamTick level : ℝ) * (3 * beamStep time level *
        (R / (resolution level : ℝ)) * velocityBudget (beamStep time level)
          (R / (resolution level : ℝ))) =
      (19 * time * R ^ 2 / 2) *
        (12 * (1 + 3 * (R / (resolution level : ℝ)) ^ 2) *
          ((R / (resolution level : ℝ)) ^ 2 + 15 * beamStep time level ^ 2) +
          (36 / 19) * (R / (resolution level : ℝ)) ^ 2) := by
  have hm := (resolution_pos level).ne'
  unfold velocityBudget beamStep beamTick
  push_cast
  field_simp
  ring

private theorem beam_budget_tendsto (time R : ℝ) :
    Tendsto (fun level => (beamTick level : ℝ) *
      (3 * beamStep time level * (R / (resolution level : ℝ)) *
        velocityBudget (beamStep time level) (R / (resolution level : ℝ)))) atTop (𝓝 0) := by
  simp_rw [beam_budget_eq]
  have hi := resolution_inv_tendsto
  have hr : Tendsto (fun level => R / (resolution level : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hi.const_mul R
  have ht : Tendsto (fun level => beamStep time level) atTop (𝓝 0) := by
    have h := (hi.pow 2).const_mul (19 * time / 6)
    have heq (level : ℕ) : (19 * time / 6) * ((resolution level : ℝ)⁻¹) ^ 2 =
        beamStep time level := by
      unfold beamStep
      rw [inv_pow]
      ring
    simpa only [heq, zero_pow (by decide : 2 ≠ 0), mul_zero] using h
  have hr2 := hr.pow 2
  have ht2 := ht.pow 2
  have he := (((hr2.const_mul 3).const_add 1).const_mul 12).mul
    (hr2.add (ht2.const_mul 15))
  simpa using (he.add (hr2.const_mul (36 / 19))).const_mul (19 * time * R ^ 2 / 2)

theorem rescaled_native_phase_tendsto {time : ℝ} (ht : 0 < time) (ht' : time ≤ 1)
    (k : Fin 3 → ℝ) :
    Tendsto (fun level => relativeRoot (beamStep time level)
      (liftScaled (beamScale level) k) ^ beamTick level) atTop (𝓝 (phase (-time * k 0 ^ 2))) := by
  let R := |k 0| + |k 1| + |k 2|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hk (i : Fin 3) : |k i| ≤ R := by
    fin_cases i <;> dsimp [R] <;>
      linarith [abs_nonneg (k 0), abs_nonneg (k 1), abs_nonneg (k 2)]
  have hd (level : ℕ) := native_tick_angle_error _ _ (beamStep_pos ht level)
    (beamStep_small ht' level) (by positivity : 0 ≤ R / (resolution level : ℝ))
    (liftScaled (beamScale level) k) (band_bound level k R hR hk) (beamTick level)
  have hgap : Tendsto (fun level => relativeRoot (beamStep time level)
      (liftScaled (beamScale level) k) ^ beamTick level -
        phase (-((beamTick level : ℝ) * parabolicAngle (beamStep time level)
          (liftScaled (beamScale level) k)))) atTop (𝓝 0) :=
    squeeze_zero_norm hd (beam_budget_tendsto time R)
  have hp : Tendsto (fun level => (beamTick level : ℝ) * parabolicAngle (beamStep time level)
        (liftScaled (beamScale level) k)) atTop (𝓝 (time * k 0 ^ 2)) := by
    simp_rw [rescaled_parabolic]
    have h₁ : Tendsto (fun level => (k 1 ^ 2 + k 2 ^ 2) / (resolution level : ℝ) ^ 2)
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, ← inv_pow] using
        (resolution_inv_tendsto.pow 2).const_mul (k 1 ^ 2 + k 2 ^ 2)
    simpa only [add_zero] using (h₁.const_add (k 0 ^ 2)).const_mul time
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hc : Tendsto (fun level => phase (-((beamTick level : ℝ) *
      parabolicAngle (beamStep time level) (liftScaled (beamScale level) k)))) atTop
        (𝓝 (phase (-(time * k 0 ^ 2)))) :=
    hphase.continuousAt.tendsto.comp hp.neg
  rw [neg_mul]
  have h := (hgap.add hc).congr fun _ => sub_add_cancel _ _
  rwa [zero_add] at h

theorem eventually_in_scaledCell (k : Fin 3 → ℝ) :
    ∀ᶠ level : ℕ in atTop, k ∈ scaledCell (beamScale level) := by
  let R := |k 0| + |k 1| + |k 2|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hk (i : Fin 3) : |k i| ≤ R := by
    fin_cases i <;> dsimp [R] <;>
      linarith [abs_nonneg (k 0), abs_nonneg (k 1), abs_nonneg (k 2)]
  have hlarge : ∀ᶠ level : ℕ in atTop, R / Real.pi + 1 ≤ (resolution level : ℝ) :=
    resolution_tendsto.eventually (eventually_ge_atTop (R / Real.pi + 1))
  filter_upwards [hlarge] with level hl
  change liftScaled (beamScale level) k ∈ turnCell
  intro i _
  have hr : R < Real.pi * (resolution level : ℝ) := by
    have h' := (div_le_iff₀ Real.pi_pos).mp
      (show R / Real.pi ≤ (resolution level : ℝ) - 1 by linarith)
    nlinarith [Real.pi_pos]
  have hwidth : (resolution level : ℝ) ≤ beamWidth level i := by
    have h := resolution_lower level
    unfold beamWidth
    split
    · rfl
    · nlinarith
  have hscale := beamScale_pos level i
  have hb : |k i / beamScale level i| < 1 / 2 := by
    rw [abs_div, abs_of_pos hscale]
    apply (div_lt_iff₀ hscale).2
    unfold beamScale
    nlinarith [hk i, mul_le_mul_of_nonneg_left hwidth Real.pi_pos.le]
  exact ⟨(abs_lt.mp hb).1, (abs_lt.mp hb).2.le⟩

end

end Gouy
