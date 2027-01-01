/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Stable
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Box
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Loss
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Solo

/-! # Segments in boxes and minima of losses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
variable {g : Scale} {A : Arena g}

open StableMin
variable {V : A.Obj}

/-- The point `x.val.seg y.val t` on the segment from `x` to `y`, as an element of the box of size
`a`. -/
def bseg {a : g.R} (t : g.R) (x y : {z : V.Pt // z.box a}) :
    {z : V.Pt // z.box a} :=
  ⟨x.val.seg y.val t,x.property.seg y.property t⟩

/-- Minimize max of loss discrepancy and squared distance. -/
theorem Loss.epi_min [A.BoxStock] (L : Loss V) (y : V.Pt) (r a : g.R) (p : 0 ≤ a) :
    ∃ x : V.Pt, x.box a ∧ ∀ z : V.Pt, z.box a →
      max (L x - r) (x.d y ^ 2) ≤ max (L z - r) (z.d y ^ 2) := by
  let α := {z : V.Pt // z.box a}
  have m : Minimum (fun (_ : Probe.solo) (x : α) => max (L x.val - r) (x.val.d y ^ 2)) := by
    refine Stable.minimum (w:=bseg) (Cost.join ?_ (Cost.stable ?_))
      (by unfold bseg; legal) (stocked_box _ _ (by legal) (by legal) (fun _ => p))
    · refine ⟨⟨fun _ t h k x z => ?_,by legal⟩,by rich⟩
      simp only [bseg]
      linarith [L.convex x.val z.val h k]
    · refine ⟨⟨fun _ t h k x z => ?_,by legal⟩,by rich⟩
      simpa [bseg] using x.val.d_seg_diag_sq z.val y y h k
  obtain ⟨x,_,b⟩ := m
  exact ⟨_,(x (std .unit)).property,fun _ h => b _ ⟨_,h⟩⟩

end OAI.NumberTheory.RankCircuits.Arena
