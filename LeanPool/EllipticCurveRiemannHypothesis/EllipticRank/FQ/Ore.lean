/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.Wire

/-! # Counts, norms and fees of ore -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {g : Grid} {C : Catalog g} {a b : Shape g}

/-- Extracting a sublot by wiring. The extraction is at the signal
level (one layer). -/
def Projects (x : Bundle C a) (y : Bundle C b) (f : a.Hom b) : Prop :=
  ∃ i : y.l.I ↪ x.l.I,
    ∃ h : ∀ j, x.l.slot (i j) = y.l.slot j,
      ∀ v j, cast (congrArg (fun k => (C.shape k).Sig) (h j)) (x.coords v (i j)) =
        y.coords (f v) j

variable (F : Frame)

namespace Frame

/-- Supplied rate. -/
def normOre {a : Shape F.g} (x : Bundle F.C a) :=
  x.l.total (fun k => F.rate (.key k))

/-- Posted cost. -/
def feeOre {a : Shape F.g} (x : Bundle F.C a) :=
  x.l.total (fun k => F.cost (.key k))

/-- Reader on image entropy. -/
def feeMap {a b : Shape F.g} (x : Bundle F.C a) (f : a.Hom b) : Oracle.Reader :=
  F.reader.fresh ⟨x.ctx, none, 0, Flow.Test.exact 1 (fun z i => f (z i))⟩

end Frame

namespace Input
variable (z : Input)

/-- Primitive bundles. -/
@[internal] def Ore (a : z.Reg) : NSA.Obj.{1} :=
  ★[F := z.f, a := a.val](Bundle F.C a)

variable {a b : z.Reg}

/-- The number of slots of the ore `x`. -/
@[internal] def countOre (x : z.Ore a) : ℝˢ := ★((x.l.size : ℝ))

/-- The ore `x` is fine: its count lies in `z.G.Mod`. -/
@[trop_unfold] def Fine (x : z.Ore a) := z.G.Mod (z.countOre x)

/-- The product of the ores `x` and `y`, an ore on the paired register. -/
@[internal] def prodOre (x : z.Ore a) (y : z.Ore b) : z.Ore (z.pair a b) :=
  (★(x.prod y) : z.Ore ⟨z.pairShape a.val b.val, (z.pair a b).property⟩)

attribute [local implicit_reducible] Input.pairShape in
theorem fine_prodOre {x : z.Ore a} {y : z.Ore b}
    (hx : z.Fine x) (hy : z.Fine y) : z.Fine (z.prodOre x y) := by
  have : z.countOre (z.prodOre x y) = z.countOre x + z.countOre y := by
    standardize; simp [SlotList.size, Bundle.prod, SlotList.prod, SlotList.ofFamily]
  trop

/-- The internal form of the frame's norm of the ore `x`. -/
@[internal] def normOre (x : z.Ore a) : ℝˢ :=
  ★[F := z.f](F.normOre x)

/-- The internal form of the frame's fee of the ore `x`. -/
@[internal] def feeOre (x : z.Ore a) : ℝˢ :=
  ★[F := z.f](F.feeOre x)

/-- The internal form of the frame's fee reader of the ore `x` along the map `f`. -/
@[internal] def feeMap (x : z.Ore a) (f : z.Map a b) : Oracle.Read :=
  ★[F := z.f](F.feeMap x f)

end Input
end OAI.NumberTheory.EllipticRank.FQ
