/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Meet
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Join

/-! # Richness of joins -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}

namespace Obj.Sub

@[rich] theorem rich_join {D : I → NSA.Obj.{0}} [∀ i, G.Small (D i)]
    {X : I → C.Obj} {U : ∀ i, D i → (X i).Sub}
    (hx : Petit X) (hu : Richly (fun i k => U i k)) :
    Richly (fun i => join (U i)) := by
  change Richly U at hu
  have hd := hu.petit_index
  have l (i) : Legal (U i) := by rich
  simp only [join, ite_eq_left (l _)]
  rich

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
