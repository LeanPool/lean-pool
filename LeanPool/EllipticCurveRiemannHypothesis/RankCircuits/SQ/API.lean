/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Passage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.STA
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Passage.Consequences

/-! # Flight and route facts for a fixture -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} {s : Slot}

namespace Fixture

open scoped Classical in
/-- Local automatic flight away from `z.q` on the default swatch. -/
theorem flies_base (a : Fixture z) {p : HPrime} (hne : p ≠ z.q)
    {A} (ha : z.OkLocal (p := p) A) (s : Slot) :
    z.Flies s p (a.base p) (a.base p) A := by
  by_cases hr : z.k.Ram p
  · apply z.flies_sep ha le_rfl _ le_rfl s
    rw [a.base_at,ite_eq_left (show p ≠ z.q ∧ z.k.Ram p from ⟨hne,hr⟩)]
    split
    · exact Mode.shape_max _
    · exact le_rfl
  · exact z.flies_coherent ha (z.coherent_unram hr _) le_rfl le_rfl s

open scoped Classical in
theorem route_base (a : Fixture z) {A} (ha : z.OkB A)
    (h : z.FliesB s z.q .canon .canon A) : z.Route s a.base a.base A := by
  intro p _
  by_cases e : p = z.q
  · rw [e,a.base_q]
    exact h
  · exact a.flies_base e (ha.okLocal _) _

end Fixture

namespace Setup

variable (k : Setup z)

open scoped Classical in
theorem flies_coat {p : HPrime} (hne : p ≠ z.q)
    {A} (ha : z.OkLocal (p := p) A) (s : Slot) :
    z.Flies s p (k.coat p) (k.coat p) A := by
  rw [coat,pad,Swatch.twist_at]
  split
  · exact z.twist_flies (k.flies_base hne ha _) _
  · exact k.flies_base hne ha _

open scoped Classical in
theorem route_coat {A} (ha : z.OkB A)
    (h : z.FliesB s z.q .canon .canon A) : z.Route s k.coat k.coat A :=
  (k.route_base ha h).twist _ _

open scoped Classical in
theorem slot_br {x y M N A} (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : k.Ready M) (hn : k.Ready N)
    (ha : z.OkB A) (w : x + z.htB A ≤ₐ[z.u.v] y) (h : z.Route s M N A) :
    (k.slot s x M).Budget z.u (k.slot s y N) (z.br s A) (6 * z.tax s) :=
  k.copy_bill (k.compatible_br (by trop) x y hm hn
    (by trop [z.priceB_le ha]) (fun p hp => h p hp.has))
    (z.slot_br hs hx hy hm.worn hn.worn ha w h) (by trop)

end Setup

end OAI.NumberTheory.RankCircuits.SQ
