/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Vessel.Hold
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.TrayPage
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spindle.Prism

/-! # Rewinding modes and winching by a prime power -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism

open HX

namespace Boat
open Params
variable (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

open scoped Classical in
/-- The mode `a` with `q` added to its shift if `p` is the prime `z.q`, and `a` otherwise. -/
@[internal] def rewind (p : HPrime) (q : ℕˢ) (a : Mode) :=
  if p = z.q then a.twist q else a

omit [Fair z] in
open scoped Classical in
lemma light_rewind {q} (hq : z.Seat q) (ha : z.Light a) : z.Light (z.rewind p q a) := by
  unfold rewind; split
  · unfold Light; rw [Mode.shift_twist, load_add]; trop
  · exact ha

omit [Fair z] in
open scoped Classical in
lemma valid_unwind' {q} (hq : z.Seat q) (ha : z.Valid a) : z.Valid (z.unwind p q a) := by
  unfold unwind; split
  · exact ha.twist (by unfold load; rw [show ((-(q : ℤˢ) : ℤˢ) : ℝˢ) =
      - ((q : ℤˢ) : ℝˢ) by standardize; simp]; trop)
  · exact ha

omit [Fair z] in
open scoped Classical in
lemma rewind_unwind (p q a) : z.rewind p q (z.unwind p q a) = a := by
  unfold rewind unwind; split
  · rw [← Mode.twist_add,neg_add_cancel,Mode.twist_zero]
  · rfl

open scoped Classical in
/-- The internal wind given by the `q`-th power of the prime `z.q`. -/
@[internal] def winch (q : ℕˢ) : z.Wind p := z.jib z.q q

omit [Fair z] in
open scoped Classical in
lemma winch_berth (s a q) :
    z.winch (p := p) q ◃ z.berth s a = z.berth s (z.rewind p q a) := by
  unfold winch rewind; split
  · subst p; rw [jib_p,berth_twist]
  · exact z.jib_off_berth (Ne.symm ‹_›) s a _

omit [Fair z] in
open scoped Classical in
lemma winch_bowtop (s a q) :
    z.winch (p := p) q ◃ z.bowtop s a = z.bowtop s (z.rewind p q a) := by
  rw [bowtop,Wind.swap,winch_berth]

omit [Fair z] in
open scoped Classical in
lemma winch_stern (s a q) :
    z.winch (p := p) q ◃ z.stern s a = z.stern s (z.rewind p q a) := by
  rw [stern,Wind.swap,winch_berth]

open scoped Classical in
/-- Safety criterion for mounting via tray. -/
structure Hoist (s : Slot) (p : HPrime) (q : ℕˢ) (a : Mode) : Prop where
  deep : z.baseboard s ≤ z.winch (p := p) q ◃ z.stern s a
  roll : z.stroke 4 ◃ z.plain s ≤ z.winch (p := p) q ◃ z.bowtop s a
  safe : z.winch (p := p) q ◃ z.bowtop s a ≤ z.plain s

open scoped Classical in
lemma Hoist.base {z : Boat} {q} (h : z.Hoist s p q a) :
    z.baseboard s ≤ z.winch (p := p) q ◃ z.bowtop s a :=
  h.deep.trans (Wind.mono _ (z.stroke_anti (by norm_num) _))
variable (hp : z.Has p) (hs : z.Live s)
variable {q : ℕˢ} (hq : z.Seat q)

include hp hs hq
omit [Fair z] in
open scoped Classical in
lemma stirs (ha : z.Light a) : z.Hoist s p q a := by
  have h : z.Light (z.rewind p q a) := z.light_rewind hq ha
  constructor
  · rw [winch_stern]
    exact z.stroke_inward hp hs (by trop) h (by norm_num)
  · rw [winch_bowtop]
    exact z.stroke_inward hp hs (by trop) h (by norm_num)
  · rw [winch_bowtop]
    exact z.stroke_le hp hs h (by trop) (by norm_num)

omit [Fair z] in
open scoped Classical in
lemma drag_rewind (ha : z.Valid a) :
    z.drag s p (z.rewind p q a) =ₐ[z.G.v]
      (z.wharf s p a - (if p = z.q then z.G.res (z.fare z.q q * s.nu) else 0)).val := by
  rw [rewind]; split
  · subst p
    rw [← z.wharf_twist hp hs ha hq]
    exact z.wharf_follows hp hs (ha.twist hq)
  · rw [sub_zero]; exact z.wharf_follows hp hs ha

omit [Fair z] in
open scoped Classical in
lemma hoist_size (ha : z.Valid a) :
    z.vol (z.baseboard s) (z.winch (p := p) q ◃ z.bowtop s a) =ₐ[z.G.v]
      (3*z.B/2*z.G.res s.mu + z.wharf s p a -
        (if p = z.q then z.G.res (z.fare z.q q * s.nu) else 0)).val := by
  let d := z.rewind p q a
  have h := z.stirs hp hs hq (show z.Light a by trop)
  rw [← z.debt_eq h.base,z.winch_bowtop,bowtop,baseboard,plain,
    ← z.debt_add (z.link_gust ..) ((z.link_room s d).trans (z.link_gust ..).symm),
    ← z.debt_add (z.link_room s d) (z.link_gust ..).symm,
    ← z.debt_neg (_ ◃ z.berth s d),z.debt_eq (z.gust_le ..),z.debt_eq (z.gust_le ..),
    ← plain,← drag]
  have full := z.vol_gust hp hs (by trop) (z.beats_full p) Mode.canon
  have mid := z.vol_gust hp hs (by trop) (z.beats_film p) d
  rw [mul_assoc] at full
  rw [div_mul_eq_mul_div] at mid
  rw [div_mul_eq_mul_div,mul_assoc,z.payload (by trop)]
  rw [← sub_eq_add_neg]
  have drag := z.drag_rewind hp hs hq ha
  rw [add_sub_assoc (3 * _ / 2)]
  unfold d at *
  rw [plain]
  rtrop

end Boat
end OAI.NumberTheory.RankCircuits.Square
