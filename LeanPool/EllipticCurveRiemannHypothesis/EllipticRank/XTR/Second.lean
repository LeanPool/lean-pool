/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.FirstSpec
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Output
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Launch.Anchor
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Launch.Project

/-! # Second specification -/

namespace OAI.NumberTheory.RankCircuits.XTR
open Player NSA HX Growth Dither

public theorem Fields.output {G H : Scale} {κ : HX.Sig G} {μ : HX.Sig H}
    {C : HX G κ} {B : HX H μ} {O : C.Obj} {P : Recipient B}
    (f : Fields O P) : Output P := by
  have : Deep G := ⟨f.coarse⟩
  have : Deep H := ⟨le_trans f.coarse f.fine⟩
  intro I finite small m fee
  obtain ⟨k,seating⟩ := seat small
  obtain ⟨menu,script⟩ := compile small m fee
  have size : locTier.Mod (HFinset.card menu) := by
    xtrop +cash only [script.size,cost small]
  obtain ⟨V,R,fr,X,stack,row,located⟩ := f.produces Dot (by trop) menu size
  have pos : 0 < V.dim := by rtrop only [V.dim_nonneg,located.large]
  have := (mist row).test
  have := weather row
  obtain ⟨z,key⟩ := farm (pos:=pos) located
  obtain ⟨d,base,box⟩ := z.seed
  obtain ⟨roll⟩ := sample G row small k
  exact finale f ⟨stack,located.large⟩ seating z.packed (by rtrop only [z.share])
    box (z.primed base) (z.marked base key script small k) roll

end OAI.NumberTheory.RankCircuits.XTR
