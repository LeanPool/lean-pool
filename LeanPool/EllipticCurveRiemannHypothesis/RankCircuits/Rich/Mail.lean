/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Backpost.Nearest
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Backpost.Postage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Meet

/-! # Regularity of the mail embedding -/

public section

namespace OAI.NumberTheory.RankCircuits.Backpost.Postage

open NSA Growth HX HX.Obj

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC}
  {V W : C.View g} {I : NSA.Obj.{0}} [G.Small I] (p : Postage V W I)

theorem regular : Arena.Embeds.Regular p.mail where
  legal := p.legal_mail
  rich J x hx := by
    by_cases w : C.Wealth
    · obtain ⟨_,_,_,rfl⟩ := Arena.Obj.rich_projects hx
      unfold mail
      simp only [Arena.Obj.Descends.map_project]
      apply Arena.Obj.rich_project (by rich)
      apply Flag.rich_map (by rich) _ (by assumption)
      dsimp only [send]
      rich
    · have := Arena.Obj.petit_of_not hx w
      unfold mail
      rich

end OAI.NumberTheory.RankCircuits.Backpost.Postage
