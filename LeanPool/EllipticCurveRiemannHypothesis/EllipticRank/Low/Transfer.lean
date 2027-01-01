/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Result
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.PassTravel
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.PassFocus
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.PassSlot
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.PassField

/-! # Transfer of pages, totals and good cuts to the output -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

theorem pages [Pages z] (crew : Crew o.out) : Pages o.out where
  toSectionPage := F.getSectionPage crew
  toColdPage := F.getColdPage
  toFlightPage := F.getFlightPage
  toHotPage := F.getHotPage crew
  toTrayPage := F.getTrayPage
  toEdgePage := F.getEdgePage
  toMaskPage := F.getMaskPage
  toDigitPage := F.getDigitPage
  toLensPage := F.getLensPage

theorem total (h : Total z) : Total o.out where
  ey₂_all s p := by ferry F.tune using h.ey₂_all s p
  pour_all hs p m := by ferry F.tune using h.pour_all hs p m
  lo_all s t p := by ferry F.tune using h.lo_all s t p
  cost_all s p m := by
    have H := h.cost_all s p m
    rw [sq, abs_le] at H ⊢
    constructor
    · rw [← zero_sub]
      ferry F.tune using ((zero_sub _).trans_le H.1)
    · ferry F.tune using H.2

theorem good {g : GridAction z.toSheets} {g' : GridAction o.out.toSheets}
    {U u} (h : GoodCut z g U)
    (m : ∀ x, (F.V x).Matches (z.restrict U x) (o.out.restrict u x))
    (ht : o.out.height u = 0)
    (k : ∀ A, u.image (o.out.track A) ≤ u)
    (l : ∀ M, u.image (g'.strut M) ≤ u) :
    GoodCut o.out g' u where
  den_le := bot_le
  ht := ht
  track := k
  strut := l
  dim_restrict hx := by
    have H := h.dim_restrict hx
    rw [mul_comm] at H ⊢
    ferry F.tune using H
    trop [ρ.bigger]
  ev hs hx := by ferry F.tune using h.ev hs hx
  br hs hk := by ferry F.tune using h.br hs hk
  ey_image_dim hs hp hx := by
    have H := h.ey_image_dim hs hp hx
    rw [mul_comm (Sheets.mass _ _)] at H ⊢
    ferry F.tune using H
    trop [ρ.bigger]

end Render
end OAI.NumberTheory.EllipticRank.Low
