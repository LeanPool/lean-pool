/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalReverseDisp

/-! # Native Physical Reverse Window -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

open SpeedChange.OneSided
theorem τD (t : ℝ≥0) (x : World ι) : τ R (D R x t).toNNReal x = t := by
  apply NNReal.eq
  change (D R x).symm ((D R x t).toNNReal : ℝ) = t
  rw [Real.coe_toNNReal _ (Dpos R x _), OrderIso.symm_apply_apply]
theorem Dτ (s : ℝ≥0) (x : World ι) : D R x (τ R s x) = s :=
  (D R x).apply_symm_apply _
theorem D_le (x : World ι) {u t : ℝ≥0} (h : u ≤ (D R x t).toNNReal) : τ R u x ≤ t := by
  apply NNReal.coe_le_coe.mp
  apply (D R x).le_iff_le.mp
  rw [Dτ]
  exact (NNReal.coe_le_coe.mpr h).trans_eq (Real.coe_toNNReal _ (Dpos R x _))

theorem τflip (t : ℝ≥0) (x : World ι) (r : I) :
    τ (opposite R) ((D R x t).toNNReal * unitInterval.toNNReal r) (rev R t x) =
      t - τ R ((D R x t).toNNReal * unitInterval.toNNReal (unitInterval.symm r)) x := by
  have a : τ R ((D R x t).toNNReal * unitInterval.toNNReal (unitInterval.symm r)) x ≤ t :=
    D_le R x
      (mul_le_of_le_one_right (bot_le : (0 : ℝ≥0) ≤ _)
        (by exact_mod_cast (unitInterval.symm r).2.2))
  apply NNReal.eq
  apply (D (opposite R) (rev R t x)).injective
  rw [Dτ, Dflip R tsub_le_self, tsub_tsub_cancel_of_le a, Dτ]
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ (Dpos R x _), unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]
  ring

/-- Takes the initial lifted path window at the given duration clamped to zero. -/
def path (t : ℝ) (x : World ι) :=
  torusTrajectoryWindow p 0 t.toNNReal (traj R x)
theorem pm : Measurable (Function.uncurry (path R)) :=
  (measurable_torusTrajectoryWindow_duration p).comp
    (measurable_fst.prodMk ((tm R).comp measurable_snd))
theorem pc (x : World ι) : Continuous (path R · x) :=
  (continuous_torusTrajectoryWindow_duration p).comp (f := fun t => (t, traj R x))
    (continuous_id.prodMk continuous_const)
theorem path_start (s : ℝ) (x : World ι) : (path R s x).1 = (traj R x).1 := by
  change (traj R x).1 + liftedPathTorusQuotient p ((traj R x).2.1 0) = _
  rw [(traj R x).2.2, map_zero, add_zero]
theorem path_move (s : ℝ) (x : World ι) (r : I) :
    (path R s x).2.1 r = vec (move R (s.toNNReal * unitInterval.toNNReal r) x) := by
  change vec (move R (0 + s.toNNReal * unitInterval.toNNReal r) x) - vec (move R 0 x) = _
  rw [zero_add, move_zero, vz, sub_zero]
theorem path_flip (t : ℝ≥0) (x : World ι) :
    path (opposite R) (D R x t) (rev R t x) = reverseTorusLiftedPath p (path R (D R x t) x) := by
  apply Prod.ext
  · change _ = (path R _ x).1 + liftedPathTorusQuotient p ((path R _ x).2.1 1)
    rw [path_start, path_start, path_move, unitInterval.toNNReal_one, mul_one]
    apply dinj
    exact
      (project_repr _).trans
        ((show origin (rev R t x) = location R (D R x t).toNNReal x from
              by
              rw [origin_rev]
              change _ = origin (op R (τ R (D R x t).toNNReal x) x)
              rw [τD]).trans
          (proj_position R _ x).symm)
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro r
    change
      (path (opposite R) _ _).2.1 r =
        (path R _ x).2.1 (unitInterval.symm r) - (path R _ x).2.1 1
    rw [path_move, path_move, path_move, unitInterval.toNNReal_one, mul_one]
    have a : τ R ((D R x t).toNNReal * unitInterval.toNNReal (unitInterval.symm r)) x ≤ t :=
      D_le R x
        (mul_le_of_le_one_right (bot_le : (0 : ℝ≥0) ≤ _)
          (by exact_mod_cast (unitInterval.symm r).2.2))
    unfold move
    rw [τflip, dis_flip R tsub_le_self, tsub_tsub_cancel_of_le a, τD]
    exact sub_eq_of_eq_add (by rw [← vadd, sub_add_cancel]) |>.symm

end Actual
end C201.AppendixB.Selector.Common.Restart
