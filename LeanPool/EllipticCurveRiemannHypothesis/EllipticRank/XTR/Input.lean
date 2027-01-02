/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.BaseSpec
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Port

/-! # Input specification -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX
open OAI.NumberTheory.EllipticRank.SAM (Clock Port)

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}

/-- Failed expansion on a compiled object. -/
def NoPort (O : C.Obj) : Prop :=
  O.dim = 1 ∧ (Hom.id O + Hom.id O).Injective ∧
  ∃ c : Clock G,
    ledgerD.Mod c.q ∧ (ledgerD.v ≼ₐ[(c.q : ℝˢ)] 1) ∧ ¬ Port c O

-- Joint hypothesis to XTR: NoPort O, Equipped O P.

end OAI.NumberTheory.RankCircuits.XTR
