/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Backpost.Lifted
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Ypt
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Mail and link lemmas between slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Backpost.Wrap

open Square Igneous NSA Growth ScaleSeq HX HX.Obj VF

/-- High to main slots. -/
theorem main {s : Slot} (hs : s.Good gS) : Wrap hiSlot s :=
  ⟨by trop,by trop,by trop⟩

variable {s t : Slot} (h : Wrap s t) {z : Archive} {o : Output z}

theorem y_mail (d : Dawn o) (gs : s.Good pin) (gt : t.Good pin) (ws : Wide s.mu) :
    h.mail z (o.Ypt s) = o.Ypt t := by
  apply (h.postage z).matches_mail (d.YptK gs ws) (d.Ypt t)
  · intro r i
    have w : Sized h.width := by trop [h.bounds]
    have p := d.vx ws.sized w _ ((h.run z).pass i) r
    have e : ((h.postage z).stamp i).image ((o.K s.mu).cut r) ⊆ₐ[pin] (o.Y t).cut r := by
      rw [show (h.postage z).stamp i = h.stamp z i from rfl,stamp, Hom.image_comp]
      have k := d.ev gt w r
      rw [Hom.image_leAt] at k ⊢
      exact LeAt.trans p k
    unfold Chart.Tiny Chart.rel
    rw [z.unit_stageView h.src]
    rtrop [e.tiny]
  · intro r
    rw [z.unit_stageView h.src,z.unit_stageView h.tgt]
    exact d.lengthK gt ws r

theorem main_link (d : Dawn o) (gs : s.Good gS) :
    ((main gs).tube z).Link (o.Ypt hiSlot) (o.Ypt s) :=
  ⟨(main gs).y_mail d (by trop) (by trop) (by trop),rfl⟩

/-- Or compare any two qualifying slots through a wider temporary one. -/
theorem hub {s t : Slot} (gs : s.Good pin) (gt : t.Good pin) :
    ∃ u : Slot, u.Good pin ∧ Wrap s u ∧ Wrap t u := by
  let x := Q 1000001 * (s.mu + t.mu)
  refine ⟨stampSlot 1 (1/2) x,?_⟩
  have e := stampSlot_eq (a := 1) (l := 1/2) (t := x) (by trop +zetaDelta)
  have g : (stampSlot 1 (1/2) x).Good pin := by trop +zetaDelta
  exact ⟨g,⟨by trop,by trop,by trop +zetaDelta⟩,⟨by trop,by trop,by trop +zetaDelta⟩⟩

end OAI.NumberTheory.RankCircuits.Backpost.Wrap
