/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Modify.Defs
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.WC.Pi

/-! # Covers of dependent products -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

open scoped HX.Sizes

namespace Curve
open Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls]
    {t : Roof G} {W : Curve C H t.double}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}

variable [W.HasPi] {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
  {A B : I → C.Obj} {A' B' : I → HPrime → H.Obj}
  {α : ∀ i, Cover W (A i) (A' i)} {β : ∀ i, Cover W (B i) (B' i)}

namespace Cover

variable (α)

/-- The cover of a product `Πₕ i, A i` with hot objects, root and portals taken componentwise. -/
abbrev pi (hA : Legal A) (hA' : Legal A') (hα : Legal α) :
    Cover W (Πₕ i, A i) (fun p => Πₕ i, A' i p) where
  hot := fun p => Πₕ i, (α i).hot p
  root := Bundle.pi (fun i => (α i).root)
  way := fun p => Portal.pi (fun i => (α i).way p)
  legal_out := by legal
  legal_way' := by legal
  valid hp := Portal.valid_pi _ (fun i => (α i).valid hp)

@[legal] theorem legal_pi : Legal (@pi G _ C _ H _ t W _) := by unfold pi; legal

end Cover

instance : W.modified.HasPi where
  pi' := Cover.pi
  legal_pi' := Cover.legal_pi
  arrow_eval' α hA hA' hα i := by
    exact ⟨_, arrow_eval (fun j => (α j).root) i,
      fun p _ => Portal.maps_eval (fun j => (α j).way p) i⟩
  arrow_single' α hA hA' hα i := by
    exact ⟨_, arrow_single (fun j => (α j).root) i,
      fun p _ => Portal.maps_single (fun j => (α j).way p) i⟩

end Curve
end OAI.NumberTheory.RankCircuits.Square
