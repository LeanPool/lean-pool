/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Zip
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Image
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Move

/-! # Richness under isomorphisms and scalar actions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

@[rich] theorem rich_move {w : I → C.Obj} {u : ∀ i, v i ≃ₕ w i} (hw : Petit w)
    (hu : Richly (fun i => (u i).hom.graph)) (hx : Richly x) :
    Richly (fun i => (u i).move (x i)) := by
  have := petit_ambient hx
  refine rich_map (f := fun i => (u i).cutMap) hw ?_ hx
  change SendsRich (fun i => (u i).hom.image)
  rich

variable {a : ∀ i, (v i).Aut}

@[rich] theorem rich_smul (ha : Richly (fun i => (a i).hom.graph)) (hx : Richly x) :
    Richly (fun i => a i • x i) := rich_move (petit_ambient hx) ha hx

@[rich] theorem rich_sub_smul {p : ∀ i, (v i).Sub} (hv : Petit v)
    (ha : Richly (fun i => (a i).hom.graph)) (hp : Richly p) :
    Richly (fun i => a i • p i) := Hom.rich_image hv hv hp ha

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
