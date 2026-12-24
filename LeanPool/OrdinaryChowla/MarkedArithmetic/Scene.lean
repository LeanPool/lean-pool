/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.MarkedArithmetic.SceneRange
public import LeanPool.OrdinaryChowla.MarkedArithmetic.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scene -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter
open Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph Chowla.Levels

variable {a b B C : ℝ} {D : Scene} {j : ℕ}

lemma massAt_sub (D : Scene) (u : ℕ) :
    D.massAt u - D.h = ∑ i ∈ range D.h,
      (Band.ν D.S D.j (u + i) * Band.mark D.U (u + i) - 1) := by
  rw [Scene.massAt, blockMass, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  rfl

/-- The global mass discrepancy is negligible on every terminal scene. -/
theorem massError (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (_hj : 1 ≤ j) :
    ∀ᶠ D in scenes a b B C j, D.MassError (1 / (R D.x) ^ 2) := by
  obtain ⟨F, hF, hslide⟩ := uniform_joint
  filter_upwards [scene_bounds ha hb hB hC j, window,
    log_rad_tendsto.eventually (tests_pow 4 F 3 (by norm_num) hF le_rfl)] with D h hw ht
  have hh : 0 < (D.h : ℝ) := zero_lt_one.trans_le
    (h.inner.ppos.trans (Nat.cast_le.mpr (h.order.trans h.width)))
  have he := hslide h.inner h.outer (Nat.cast_le.mpr h.order) h.separate j h.joint
    ht.zero_period h.psave (Nat.cast_le.mpr (h.order.trans h.width)) (exp_log hh).ge D.X
  unfold Scene.MassError
  simp only [massAt_sub, hw.2]
  rw [two_mul D.X]
  apply he.trans
  have hsmall := exp_saving _ h.large
  rw [exp_log (zero_lt_one.trans_le h.rad)] at hsmall
  linarith only [mul_le_mul_of_nonneg_right hsmall
    (show (0 : ℝ) ≤ D.X * (D.h : ℝ) by positivity)]

end Chowla.MarkedArithmetic
