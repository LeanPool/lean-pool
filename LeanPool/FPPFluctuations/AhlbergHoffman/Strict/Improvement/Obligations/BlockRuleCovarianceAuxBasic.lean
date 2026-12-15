/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovarianceAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkClockTrackingAuxBasic

/-!
# Translation of walks and of the nominal clock (`blockRule_covariance` helpers)

Source: Part V, Section 9.5. The translate `AnyWalk.translate z w` of a lattice walk has the same
length, the
vertices shifted by `z`, and the scaled positions shifted by `(1 / n) z`. If `toPlane z = kb (n A)`
the first coordinate of
the scaled position is shifted by `kb`, hence the nominal clock `walkClock` of the translate between
the levels `t + kb`,
`u + kb` is the clock of `w` between `t`, `u` shifted by `kb` (the supremum commutes with the order
isomorphism `x ↦ x + kb`).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.BlockRuleCovarianceAux

open AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
  AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux
  AhlbergHoffman.Strict.Improvement.WalkClockTrackingAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+}

/-- The translate of a walk has the same length. -/
theorem length_translate (z : ℤ × ℤ) (w : AnyWalk) : (w.translate z).length = w.length :=
  SimpleGraph.Walk.length_map (Bridge.shiftIso z).toHom w.2.2

/-- The vertices of the translate are the translated vertices. -/
theorem getVert_translate (z : ℤ × ℤ) (w : AnyWalk) (i : ℕ) :
    (w.translate z).2.2.getVert i = w.2.2.getVert i + z :=
  SimpleGraph.Walk.getVert_map (Bridge.shiftIso z).toHom w.2.2 i

/-- The position of the translate is the translated position. -/
theorem pos_translate (z : ℤ × ℤ) (w : AnyWalk) (y : ℝ) : (w.translate z).pos y = w.pos y + toPlane
  z := by
  simp only [AnyWalk.pos, getVert_translate, toPlane_add_lattice]
  module

/-- The running maximum of the first `(A, B)` coordinate of the scaled position commutes with the
translation.
-/
theorem sSup_image_translate {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (w : AnyWalk) {y : ℝ} (hy : 0 ≤ y) :
    sSup ((fun z' => abCoord g ((1 / (n : ℝ)) • (w.translate z).pos z') 0) '' Icc 0 y) =
      sSup ((fun z' => abCoord g ((1 / (n : ℝ)) • w.pos z') 0) '' Icc 0 y) + kb := by
  have h : (fun z' => abCoord g ((1 / (n : ℝ)) • (w.translate z).pos z') 0) '' Icc 0 y =
      (OrderIso.addRight (kb : ℝ)) '' ((fun z' => abCoord g ((1 / (n : ℝ)) • w.pos z') 0) '' Icc 0
        y) := by
    rw [Set.image_image]
    refine Set.image_congr fun z' _ => ?_
    simp only [pos_translate, OrderIso.addRight_apply]
    exact abCoord_shift_zero hz _
  have hne : ((fun z' => abCoord g ((1 / (n : ℝ)) • w.pos z') 0) '' Icc 0 y).Nonempty :=
    ⟨_, 0, ⟨le_rfl, hy⟩, rfl⟩
  have hbdd : BddAbove ((fun z' => abCoord g ((1 / (n : ℝ)) • w.pos z') 0) '' Icc 0 y) := by
    have e : (fun z' => abCoord g ((1 / (n : ℝ)) • w.pos z') 0) '' Icc 0 y = abscissa g n w '' Icc
      0 y :=
      Set.image_congr fun z' hz' => (abscissa_eq g n w hz'.1).symm
    rw [e]
    exact (isCompact_Icc.image (abscissa_continuous g n w)).bddAbove
  rw [h, ← OrderIso.map_csSup' _ hne hbdd]
  rfl

/-- The nominal clock of the translate between the shifted levels is the shifted clock. -/
theorem walkClock_translate {z : ℤ × ℤ} {kb : ℤ}
    (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (t u : ℝ) (w : AnyWalk) {y : ℝ} (hy : 0
      ≤ y) :
    walkClock g n (t + kb) (u + kb) (w.translate z) y = walkClock g n t u w y + kb := by
  unfold walkClock
  rw [length_translate, sSup_image_translate hz w hy, sSup_image_translate hz w (Nat.cast_nonneg
    w.length),
    sSup_image_translate hz w le_rfl]
  have e : u + kb - (t + kb) = u - t := by ring
  rw [e]
  ring

end AhlbergHoffman.Strict.Improvement.BlockRuleCovarianceAux
