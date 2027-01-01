/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Run
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Gallery.Cue
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Offers.Ticket

/-! # Cables and path widths -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Playhouse
variable (z : Playhouse)

/-- The object of paths of `P`. -/
@[internal] def Path : NSA.Obj.{0} := ℙᵖ(P.Path)
/-- The left path indexed by the pod `j`. -/
@[internal] def stepIn (j : z.Pod) : z.Path := ℙᵖ(.inl j)
/-- The right path indexed by the pod `j`. -/
@[internal] def stepOut (j : z.Pod) : z.Path := ℙᵖ(.inr j)

/-- The path `z.stepIn 0`. -/
abbrev here := z.stepIn 0
/-- The path `z.stepOut 0`. -/
abbrev there := z.stepOut 0

lemma paths (a : z.Path) :
    (∃ j, a = z.stepIn j) ∨ (∃ j, a = z.stepOut j) := by
  pstd
  cases a
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

instance : HFinite z.Path := by pstd; infer_instance

instance path_small (v : View) :
    v.level.Small z.Path := .of_mod (by
  have e : hcard z.Path = hcard z.Pod + hcard z.Pod := by pstd; exact Nat.card_sum
  rw [e, hnatCast_add]
  trop [v.range,z.pods])

instance : View.mid.level.Small z.Path := z.path_small .mid
instance : View.high.level.Small z.Path := z.path_small .high

end Playhouse
namespace Advert
variable {z : Playhouse} (f : Advert z)

/-- The width of the path `a` in the advert `f`, given by `f.span a`. -/
@[internal] def width (a : z.Path) : ℝˢ := ℙᵖ(f.span a)
@[simp] lemma width_in (j) : f.width (z.stepIn j) = f.x j := by pstd; rfl
lemma width_here : f.width z.here = f.x 0 := f.width_in 0
@[simp] lemma width_there : f.width z.there = f.y := by pstd; simp [Flyer.span,Scenery.format]
lemma width_empty {j} (ne : j ≠ 0) : f.width (z.stepOut j) = 0 := by
  pstd with ne; simp [Flyer.span,Scenery.format,ne]

end Advert

namespace Run
variable (z : Run)

theorem sock_vol :
    ℙᶠ(F.Sock.vol) = z.strings * (z.view.volume + z.view.volume) := by
  gstd
  unfold Production.Panel.Sock
  rw [Shape.vol_pi,Gate.FSum.const]
  congr 1
  exact Shape.vol_prod ..

/-- Cable register. -/
abbrev Sock : z.Reg :=
  ⟨ℙᶠ(F.Sock), by
    unfold FQ.Input.Active
    have e : z.feed.vol ℙᶠ(F.Sock) = ℙᶠ(F.Sock.vol) := by gstd; rfl
    rw [e,z.sock_vol]
    exact z.strings_spec.2.2.mul (z.view.dimensions.2.2.2.add z.view.dimensions.2.2.2)⟩

/-- The arrow from the socket to the string given by the spool of the path `a`. -/
@[internal] def spool (a : z.Path) : z.Via z.Sock z.String :=
  ℙᶠ(F.spool a)

/-- Cable lot: one mask primitive per strand. -/
@[internal] def lot (k : z.Ticket) : z.Pool z.Sock :=
  ℙᶠ(F.lot k)

lemma lot_fine (k) : z.feed.Fine (z.lot k) := by
  have e : z.feed.countOre (z.lot k) = z.strings := by
    gstd
    let := Fintype.ofFinite F.T
    rw [Nat.card_eq_fintype_card]
    rfl
  unfold FQ.Input.Fine
  rw [e]
  exact z.strings_spec.2.2

/-- Cold zone from a ticket: ingot of its lot. -/
abbrev cable (k : z.Ticket) : z.C.Zone z.Sock := z.press.useOre _ (z.lot_fine k)

@[legal] theorem legal_cable : Legal z.cable := by unfold cable; legal

/-- The arrow from the socket to the string given by the spool of the path `z.here`. -/
abbrev pull : z.Via z.Sock z.String := z.spool z.here
/-- The map from `z.Sock` to `z.String` obtained by spooling `z.there`. -/
abbrev push : z.Via z.Sock z.String := z.spool z.there

/-- The map from `z.Sock` to the product of two copies of `z.String` pairing `z.pull` and `z.push`.
-/
abbrev both : z.Via z.Sock (Knobs.prod z.String z.String) :=
  z.pull.pair z.push

end Run

end OAI.NumberTheory.EllipticRank.Casting
