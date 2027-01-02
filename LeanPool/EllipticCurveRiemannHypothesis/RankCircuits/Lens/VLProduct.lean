/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lens.VLShape
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lens.Product

/-! # Products of vertical lens windows and shapes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth

variable {s : Slot}

theorem VLWindow.prod {G : Scale} {κH : HX.Sig G} {H : HX G κH} [H.Rolls] {Y Z : H.Obj}
    {E : RadialView Y} {F : RadialView Z} {Q : Y.Sub} {Q' : Z.Sub} {lo hi : G.R}
    (h : VLWindow s E Q lo hi) (k : VLWindow s F Q' lo hi) :
    VLWindow s (E.prod F) (Q.prod Q') lo hi where
  stable x := by
    rw [RadialView.prod, Product.image_prod]
    exact Product.mono (h.stable x) (k.stable x)
  lower ax xb := by
    rw [RadialView.prod, Product.image_prod, Obj.rollIm_prod]
    exact Product.mono (h.lower ax xb) (k.lower ax xb)
  upper ax xb := by
    rw [RadialView.prod, Product.id_sub_prod, Obj.rollIm_prod, Product.image_prod]
    exact Product.mono (h.upper ax xb) (k.upper ax xb)

variable {z : Station} {p : HPrime} {θ : ℝˢ} {Y Z : z.H.Obj}

theorem VLShape.prod
    {E : RadialView Y} {F : RadialView Z}
    {f : ℕˢ → Y ⟶ₕ Y} {g : ℕˢ → Z ⟶ₕ Z}
    (h : VLShape z s p θ E f) (k : VLShape z s p θ F g) :
    VLShape z s p θ (E.prod F) (fun i => (f i).prod (g i)) where
  live := h.live
  has := h.has
  error := h.error
  legal := by have lf : Legal f := h.legal; have lg : Legal g := k.legal; legal
  add i j := by rw [Product.comp_prod, h.add, k.add]
  zero := by rw [h.zero,k.zero]; ext <;> simp
  window m := by
    rw [Product.range_prod]
    exact (h.window m).prod (k.window m)

end OAI.NumberTheory.RankCircuits.Square
