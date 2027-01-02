/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.PortLeak
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Iso
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.WC.Budget

/-! # Budgets for automorphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

open Growth NSA Tally HX

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G}
    {W : Curve C H t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

variable [C.Compact] [W.Graded] {σ : Scale}
    {a : W.Bundle X X'} {b : W.Bundle Y Y'}
    {f : X ⟶ₕ Y} {u : X.Aut} {c : ℝˢ}

open scoped Classical in
omit [C.Compact] in
/-- On injective transport, reduction-image defect for any cut
is dominated by that for the whole space. -/
theorem Spec.refund_inj_image {p} {g}
    (s : a.Spec b p f g) (hf : f.Injective) (U : X.Sub) :
    a.refund b f U ⊥ p ≤ a.refund b f ⊤ ⊥ p := by
  rw [s.refund_eq_stop, s.refund_eq_stop]
  simp only [Hom.stop, Hom.preimage_bot, Hom.ker_eq_bot_iff.mpr hf, bot_le, inf_of_le_right,
      le_top, tsub_le_iff_right, sub_add_cancel]
  exact Sub.dim_mono (inf_le_inf_right _ (a.red_mono s.mem le_top))

namespace Budget

open scoped Classical in
theorem inv_aut (h : a.Budget σ a u.hom c) : a.Budget σ a (u⁻¹).hom c := by
  have w := h.inverse (u⁻¹).hom (by ext; simp) (by ext; simp)
  simpa using w

open scoped Classical in
theorem cost_aut (h : a.Budget σ a u.hom c) (U : X.Sub) :
    |(a.d (u.image U)).val - a.d U| ≤ₐ[σ.v] c := by
  have t := h.inv_aut.push_inj (u⁻¹).bijective.1 (u.image U)
  rw [Iso.inv_image_image] at t
  trop -triggers only [t,h.push_inj u.bijective.1 U]

open scoped Classical in
theorem rebate_full (h : a.Budget σ b f c) (hf : f.Bijective) (hc : t.r.Mod c) :
    a.rebate b f ⊤ ⊥ ≤ₐ[σ.v] c + b.vol - a.vol := by
  have e := a.grade_rebate b f ⊤ ⊥ (by rw [d_top]; exact a.mod_vol)
    (by rw [d_bot]; rtrop) (h.afford hc)
  simp only [d_top, d_bot, Scale.R.val_zero, add_zero, Hom.stop, Hom.preimage_bot,
      Hom.ker_eq_bot_iff.mpr hf.1, le_top, inf_of_le_right, Hom.pass, Hom.image_top,
      Hom.range_eq_top_iff.mpr hf.2, sup_of_le_left, zero_add] at e
  rtrop -triggers only [e,h]

end Budget

end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

namespace OAI.NumberTheory.RankCircuits.SQ.Correction.Carries

open Growth NSA HX Tally
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G}
    {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

variable [C.Compact] [W.Graded] {σ : Scale}
    {a : W.Bundle X X'} {b : W.Bundle Y Y'}
    {P Q : q.Port H} {n : P.Sensor X'} {m : Q.Sensor Y'}
    {f : X ⟶ₕ Y} {g : P.Map Q} {c : ℝˢ}

/-- Readings transport up to the budget of an isomorphism. -/
theorem delta_image (r : Carries a n b m f g)
    (h : a.Budget σ b f c) (hf : f.Bijective) (hc : t.r.Mod c)
    (U : X.Sub) :
    (Q.read b m (f.image U)).delta ((Hom.block g).image (P.read a n U))
      ≤ₐ[σ.v] c + b.vol - a.vol := by
  have e : q.credit a b f U ⊥ ≤ q.credit a b f ⊤ ⊥ := by
    have : Legal X' := a.legal_hot
    have : Legal Y' := b.legal_hot
    unfold credit
    focus_sum
    intro i
    obtain ⟨_,s,_⟩ := r.compat i
    exact s.refund_inj_image hf.1 U
  rw [Sub.delta, Sub.leak_eq_zero.mpr (r.image U), add_zero]
  rtrop -triggers only [((r.leak_image U).trans e).trans (q.credit_le ..),
    h.rebate_full hf hc]

end OAI.NumberTheory.RankCircuits.SQ.Correction.Carries
