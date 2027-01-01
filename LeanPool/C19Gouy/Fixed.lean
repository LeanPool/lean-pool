/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Certified
public import LeanPool.C19Airy.Preparation

/-! # One native preparation and timestep throughout the observation window -/

@[expose] public section

namespace Gouy

open C19Airy Complex Ehrenfest MeasureTheory Set
open scoped Ehrenfest

noncomputable section

/-- The selected packet has one or two resolved directions. The remaining
directions are narrower in momentum by an additional inverse resolution. -/
def packetWidth (two : Bool) (level : ℕ) (i : Fin 3) : ℝ :=
  if i = 0 ∨ (two = true ∧ i = 1) then resolution level else (resolution level : ℝ) ^ 2

/-- Coordinate scales for the Gaussian comparison of the selected packet. -/
def packetScale (two : Bool) (level : ℕ) (i : Fin 3) : ℝ :=
  2 * Real.pi * packetWidth two level i

/-- Elapsed axial spreading time at an integer update index. -/
def elapsedSpread (level n : ℕ) : ℝ := (n : ℝ) / beamTick level

/-- The actual detector reading with one fixed native timestep at a given resolution. -/
def fixedReadout (two : Bool) (level n : ℕ) : ℂ :=
  packetReadout (beamStep 1 level) (packetWidth two level) n

/-- The continuum comparison preserves a second resolved quadratic phase when selected. -/
def resolvedSquare (two : Bool) (k : Fin 3 → ℝ) : ℝ :=
  k 0 ^ 2 + if two then k 1 ^ 2 else 0

/-- The squared contribution of momenta whose phase becomes negligible. -/
def unresolvedSquare (two : Bool) (k : Fin 3 → ℝ) : ℝ :=
  k 2 ^ 2 + if two then 0 else k 1 ^ 2

theorem packetWidth_one_axis (level : ℕ) : packetWidth false level = beamWidth level := by
  funext i
  simp [packetWidth, beamWidth]

theorem packetWidth_lower (two : Bool) (level : ℕ) (i : Fin 3) :
    (resolution level : ℝ) ≤ packetWidth two level i := by
  have he := resolution_lower level
  unfold packetWidth
  split
  · rfl
  · nlinarith

theorem packetWidth_pos (two : Bool) (level : ℕ) (i : Fin 3) : 0 < packetWidth two level i :=
  (resolution_pos level).trans_le (packetWidth_lower two level i)

theorem packetScale_pos (two : Bool) (level : ℕ) (i : Fin 3) :
    0 < packetScale two level i := by
  have hp := packetWidth_pos two level i
  unfold packetScale
  positivity

theorem beamTick_pos (level : ℕ) : 0 < (beamTick level : ℝ) := by
  have hp := resolution_pos level
  unfold beamTick
  push_cast
  positivity

theorem elapsedSpread_nonneg (level n : ℕ) : 0 ≤ elapsedSpread level n :=
  div_nonneg (by positivity) (beamTick_pos level).le

theorem elapsedSpread_le_one {level n : ℕ} (hn : n ≤ beamTick level) :
    elapsedSpread level n ≤ 1 := by
  exact (div_le_one (beamTick_pos level)).mpr (by exact_mod_cast hn)

theorem elapsedSpread_last (level : ℕ) : elapsedSpread level (beamTick level) = 1 :=
  div_self (beamTick_pos level).ne'

theorem packet_radian_rescale (two : Bool) (level : ℕ) (k : Fin 3 → ℝ) (i : Fin 3) :
    radians (liftScaled (packetScale two level) k) i = k i / packetWidth two level i := by
  unfold radians liftScaled packetScale
  field_simp [Real.pi_ne_zero, (packetWidth_pos two level i).ne']

private theorem fixed_band {R : ℝ} (hR : 0 ≤ R)
    (two : Bool) (level : ℕ) (k : Fin 3 → ℝ) (hk : k ∈ retainedBand R) (i : Fin 3) :
    |radians (liftScaled (packetScale two level) k) i| ≤ R / (resolution level : ℝ) := by
  have hi := abs_le.mpr (hk i (mem_univ i))
  rw [packet_radian_rescale, abs_div, abs_of_pos (packetWidth_pos two level i)]
  exact (div_le_div_of_nonneg_right hi (packetWidth_pos two level i).le).trans
    (div_le_div_of_nonneg_left hR (resolution_pos level) (packetWidth_lower two level i))

theorem fixed_parabolic (two : Bool) (level n : ℕ) (k : Fin 3 → ℝ) :
    (n : ℝ) * parabolicAngle (beamStep 1 level) (liftScaled (packetScale two level) k) =
      elapsedSpread level n *
        (resolvedSquare two k + unresolvedSquare two k / (resolution level : ℝ) ^ 2) := by
  have hm := (resolution_pos level).ne'
  cases two <;>
    simp only [parabolicAngle, packet_radian_rescale, Fin.sum_univ_three, packetWidth,
      resolvedSquare, unresolvedSquare, elapsedSpread, beamStep, beamTick, Nat.cast_pow,
      Bool.false_eq_true, false_and, or_false, false_or, true_and,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ite_true, ite_false, eq_self] <;>
    field_simp <;> ring

theorem fixed_phase_error {R : ℝ} (hR : 0 ≤ R) (two : Bool) (level n : ℕ)
    (hn : n ≤ beamTick level) (k : Fin 3 → ℝ) (hk : k ∈ retainedBand R) :
    ‖relativeRoot (beamStep 1 level) (liftScaled (packetScale two level) k) ^ n -
      phase (-elapsedSpread level n * resolvedSquare two k)‖ ≤ finiteBudget 1 level R := by
  let r := R / (resolution level : ℝ)
  let u := liftScaled (packetScale two level) k
  have hm := resolution_pos level
  have hdt := beamStep_pos (time := 1) (by norm_num) level
  have hb := native_tick_angle_error (beamStep 1 level) r hdt
    (beamStep_small (time := 1) le_rfl level) (by positivity) u
    (fixed_band hR two level k hk) n
  have hdif : -((n : ℝ) * parabolicAngle (beamStep 1 level) u) -
      (-elapsedSpread level n * resolvedSquare two k) =
      -(elapsedSpread level n * (unresolvedSquare two k / (resolution level : ℝ) ^ 2)) := by
    dsimp [u]
    rw [fixed_parabolic]
    ring
  have hphase := phase_lipschitz (-((n : ℝ) * parabolicAngle (beamStep 1 level) u))
    (-elapsedSpread level n * resolvedSquare two k)
  have hs (i : Fin 3) : k i ^ 2 ≤ R ^ 2 :=
    sq_le_sq.mpr ((abs_le.mpr (hk i (mem_univ i))).trans (le_abs_self _))
  have hu0 : 0 ≤ unresolvedSquare two k := by cases two <;> simp [unresolvedSquare] <;> positivity
  have hu : unresolvedSquare two k ≤ 2 * R ^ 2 := by
    cases two <;> simp [unresolvedSquare] <;> nlinarith [hs 1, hs 2, sq_nonneg R]
  have hspread : elapsedSpread level n *
      (unresolvedSquare two k / (resolution level : ℝ) ^ 2) ≤ 2 * r ^ 2 := by
    calc
      _ ≤ 1 * (unresolvedSquare two k / (resolution level : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (elapsedSpread_le_one hn) (by positivity)
      _ ≤ 2 * r ^ 2 := by
        rw [one_mul, show 2 * r ^ 2 = (2 * R ^ 2) / (resolution level : ℝ) ^ 2 by
          unfold r; rw [div_pow, mul_div_assoc]]
        exact div_le_div_of_nonneg_right hu (sq_nonneg _)
  have ht := elapsedSpread_nonneg level n
  rw [hdif, abs_neg, abs_of_nonneg (by positivity)] at hphase
  have hdisp : (n : ℝ) * (3 * beamStep 1 level * r * velocityBudget (beamStep 1 level) r) ≤
      (beamTick level : ℝ) * (3 * beamStep 1 level * r * velocityBudget (beamStep 1 level) r) := by
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
    unfold velocityBudget
    positivity
  refine (norm_sub_le_norm_sub_add_norm_sub _ (phase (-((n : ℝ) *
    parabolicAngle (beamStep 1 level) u))) _).trans ?_
  simpa [finiteBudget, r] using add_le_add (hb.trans hdisp) (hphase.trans hspread)

/-- On this fixed packet and step, the finite angular budget is small throughout the window. -/
theorem fixed_budget_certificate : finiteBudget 1 99900 8 ≤ 1 / 15000 := by
  dsimp only [finiteBudget]
  rw [beam_budget_eq]
  norm_num [beamStep, resolution]

end

end Gouy
