/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Scale
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Vertical
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Iter
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Pi
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Iso

/-! # Base specification constants -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX

/-- The constant `QS 510000000`. -/
abbrev ledgerD := QS 510000000
/-- The iteration cap `SlackN 680000000`. -/
abbrev iterCap := SlackN 680000000

variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {κ₂ : HX.Sig H} {E : HX H κ₂}

/-- A sector on D-moderate copies. -/
def Stack (O W : C.Obj) : Prop :=
  ∃ (I : NSA.Obj.{0}) (_ : ledgerD.Small I) (_ : G.Small I)
    (s : (Πₕ _ : I, O).Sector), Nonempty (s.obj ≃ₕ W)

/-- Recipient predicate: object with allowed cuts.
In application, a positive vertical window with live cuts. -/
abbrev Recipient (E : HX H κ₂) := (W : E.Obj) → (W.Sub → Prop) → Prop

/-- Bridge with iteration support. See `focus` for use on stacks. -/
structure Equipped (O : C.Obj) (P : Recipient E) : Prop where
  coarse : ledgerD ≤ G
  fine : G < H
  issues (I : NSA.Obj.{0}) [ledgerD.Small I] [G.Small I] :
    ∃ (V : E.Obj) (v : Vertical ledgerD V (Πₕ _ : I, O)),
      V.IDC iterCap ∧ ∀ w : v.Window, P w.obj w.Live

end OAI.NumberTheory.RankCircuits.XTR
