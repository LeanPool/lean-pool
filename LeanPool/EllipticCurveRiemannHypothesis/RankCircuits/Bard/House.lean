/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank changes: same station as main.

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Setups
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.MW.Stage.Height
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Deck
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Harp heights and the clear harp criterion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally

namespace Archive

open MW Arena ScaleSeq
variable (z : Archive)

/-- Abbreviation for `z.vf`. -/
abbrev harpSQ := z.vf

/-- Here using topS. -/
abbrev harpFloor : Stage z.main where
  k := z.harpSQ
  s := hiSlot
  u := 1
  r := topS
  gaps := by trop
  good := by trop
  unit := by trop
  thin := by trop

/-- Same invoice; modified precision setting. -/
abbrev harpStage : Stage z.main :=
  { z.harpFloor with
    r := QS 1000002
    gaps := by trop
    thin := by
      change (hiSlot.ell ≺ₐ[_] 1) ∧ (1 / hiSlot.nu * hiSlot.self ≺ₐ[_] 1)
      trop }

/-- Has a representative with height at most zero through the stated precision. -/
def ClearHarp (X : z.Z.Pt) : Prop :=
  ∃ Y, z.Z.Projects Y X ∧
    (z.harpStage.height Y).val ≤ₐ[topS.v] 0

theorem harp_height (Y) : z.harpStage.height Y = z.harpFloor.height Y := rfl

theorem clearHarp_of_invoice {X : z.Z.Pt} {Y}
    (p : z.Z.Projects Y X)
    (h : (z.harpFloor.invoice Y).val ≤ₐ[topS.v] 0) : z.ClearHarp X := by
  obtain ⟨c,m,w⟩ := p.fits
  refine ⟨_,p,?_⟩
  rw [z.harp_height]
  have l := z.harpFloor.height_le w m
  rw [z.harpFloor.r_def] at l
  change _ ≤ₐ[z.main.G.res topS.v] _ at l
  rtrop only [h,l]

end Archive
end OAI.NumberTheory.RankCircuits
