/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Cash.Receipt
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Ord.Cut

/-! # Halving compatible parts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck)
open Gems

variable {t : Theater} {r s : Shard}
variable {R : Inv.Roll}

namespace Receipt
open scoped BigOperators

/-- A projected participant. -/
structure Part (q a : Receipt t r R) where
  /-- The additive map from labels of `q.src` to labels of `a.src`. -/
  src : q.src.Label →+ a.src.Label
  /-- The additive map from labels of each destination of `q` to that of `a`. -/
  dst (i) : (q.dst i).Label →+ (a.dst i).Label
  wire (z : a.src.slot) : ∃ z', q.src.cell z' = a.src.cell z ∧
    ∀ i v, t.pitch r (a := a.src) i z (src v) = t.pitch r (a := q.src) i z' v
  square (i) : (a.rays i).comp src = (dst i).comp (q.rays i)

variable {q a b : Receipt t r R}

/-- Input projections jointly injective; projected noises independent. -/
structure Compatible (f : Part q a) (g : Part q b) : Prop where
  inj : Function.Injective (f.src.prod g.src)
  noise (i) : (b.mist i).prod (a.mist i) =
    (q.mist i).map ((g.dst i).prod (f.dst i))

open ANG

lemma Part.tone (f : Part q a) (x : q.Entry)
    {D : Type} (y : t.Packet D) (g : D → a.src.Label)
    (st : Stain x.packet f.src y g)
    (i : t.RowLabel r) (z : a.src.slot) (φ : Wind.Face (Housing.Axis t.d))
    (h : ∀ s ∈ t.site i.2 (a.src.cell z), φ (Wind.dir s) ≤ 0) :
    solo (Kit.st y.desk.2) t.frame
      (t.pitch r (a := a.src) i z ∘ g ∘ y.signal) φ = 0 := by
  apply le_antisymm _ (solo_nonneg ..)
  apply (st t.frame (t.pitch r (a := a.src) i z) φ).trans
  obtain ⟨w,c,l⟩ := f.wire z
  rw [← c] at h
  rw [← Function.comp_assoc,
    show t.pitch r (a := a.src) i z ∘ f.src = _ from funext (l i)]
  exact (x.tone i w φ h).le

variable {x : q.Entry} {f : Part q a} {g : Part q b} {ε : ℝ}

/-- Cash cut outputs. -/
structure Halving (x : q.Entry) (a b : Receipt t r R) (δ : ℝ) where
  /-- The shard over which the halved entries live. -/
  s : Shard
  /-- The lift from the shard `r` to the shard `s`. -/
  u : Shard.Lift r s
  /-- The entry of the receipt `a` lifted along `u`. -/
  y : (a.lift u).Entry
  /-- The entry of the receipt `b`. -/
  z : b.Entry
  rate : y.e + z.e = x.e
  cost : y.ht + z.ht ≤ x.ht + δ
  ask (i) : (a.lift u).ask i y + b.ask i z ≤ q.ask i x + x.pile.defect / t.E r

namespace Construct
variable (f g)
variable (c : Cut x.packet f.src g.src ε)

/-- The repeat lift of `r` by the multiplicity `c.b`. -/
abbrev u := Shard.Lift.repeatBy r c.b

/-- The entry of the lifted `a` whose packet is the left packet of `c` mapped by the glue of
`a.src`. -/
abbrev y : (a.lift (u f g c)).Entry where
  packet := c.left.map ((u f g c).glue a.src) ((u f g c).glue a.src).injective
  tone := by
    intro i z φ h
    let j := (u f g c).rep t.toStage i
    exact f.tone x c.left _ (c.left_stain j.1) j.2 z φ h

/-- The entry of `b` whose packet is the right packet of `c`. -/
abbrev z : b.Entry where
  packet := c.right
  tone := by
    intro i z φ h
    exact g.tone x _ _ c.right_stain i z φ h

lemma y_pile :
    (y f g c).pile = c.left.deck.map ((u f g c).glue a.src).toAddMonoidHom := rfl

/-- The halving of `a` and `b` at `ε / t.Z r` from compatible parts, using the left and right
entries of `c`. -/
def halve (h : Compatible f g) : Halving x a b (ε / t.Z r) where
  s := _
  u := u f g c
  y := y f g c
  z := z f g c
  rate := by
    rw [Pile.e_eq,Pile.e_eq,Pile.e_eq,y_pile,
      Deck.ent_map_eq _ (((u f g c).glue a.src).injective),
      (u f g c).E,← div_div,← add_div]
    exact congrArg (· / t.E r) c.rate.symm
  cost := by
    unfold Pile.ht Theater.Ph
    rw [(u f g c).Z,← div_div,← add_div,← add_div]
    exact div_le_div_of_nonneg_right c.cost (t.Z_pos r).le
  ask i := by
    have l := a.ask_lift (u f g c) i (x.pile.map f.src) (y f g c) (by
      rw [y_pile,Shard.Lift.copy]
      exact Deck.map_mono _ c.left_le)
    apply (add_le_add_left l _).trans
    unfold Receipt.ask
    rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ (t.E_pos r).le
    apply (c.divide (a.rays i) (b.rays i) (a.mist i) (b.mist i)).trans
    apply add_le_add_left
    rw [h.noise,g.square,f.square]
    have e := Deck.ent_map_le (q.ray i x) ((g.dst i).prod (f.dst i))
    unfold ray at e
    rw [Deck.add_map,Deck.map_map] at e
    exact e

end Construct

lemma Compatible.halve (h : Compatible f g) (C : t.Rolling) (δ : ℝ) (pos : 0 < δ) :
    Nonempty (Halving x a b δ) := by
  obtain ⟨c⟩ := cut x.packet C.traffic _ _ h.inj (δ * t.Z r) (mul_pos pos (t.Z_pos r))
  have k := Construct.halve f g c h
  rw [mul_div_cancel_right₀ δ (t.Z_pos r).ne'] at k
  exact ⟨k⟩

lemma Halving.tolls {δ} (k : Halving x a b δ) :
    (a.lift k.u).toll k.y + b.toll k.z ≤ q.toll x + x.pile.defect / t.E r := by
  have h := Finset.expect_le_expect (s := Finset.univ) fun i _ => k.ask i
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib] at h
  simpa [toll] using h

lemma Halving.score {δ} (k : Halving x a b δ) :
    q.score x ≤ (a.lift k.u).score k.y + b.score k.z +
      (δ + 2*t.I.L * (x.pile.defect / t.E r)) := by
  unfold Receipt.score
  rw [← k.rate]
  linarith only [mul_le_mul_of_nonneg_left k.tolls (show 0 ≤ 2*t.I.L by gpay t), k.cost]

/-- Flatness needed for binary splitting. -/
def _root_.OAI.NumberTheory.EllipticRank.Gate.Pile.Flat {a : Shape (t.g r)} (x : Pile t r a) :
    Prop :=
  x.pile.defect / t.E r ≤ t.I.dust^4 + a.vol / t.I.G^100

/-- For flat entry, low defect means score upper bound
by sum of awards plus split fee. -/
lemma Compatible.split (h : Compatible f g) (C : t.Rolling) (flat : x.Flat)
    (ha : a.src.vol ≤ t.I.H ^ 2) (hb : b.src.vol ≤ t.I.H ^ 2) :
    q.score x + t.I.dust^64 ≤ a.award + b.award + t.I.fee q.src.vol / t.I.G := by
  obtain ⟨k⟩ := h.halve (x := x) C (t.I.dust^5) (by gpay t)
  calc
    _ ≤ (a.award + t.I.dust^5) + (b.award + t.I.dust^5) +
        (t.I.dust^5 + 2*t.I.L * (x.pile.defect / t.E r)) + t.I.dust^64 :=
      add_le_add (k.score.trans <| add_le_add
        (add_le_add
          (((a.lift k.u).score_award C ha k.y).trans
            (add_le_add (a.award_lift C _) le_rfl)) (b.score_award C hb k.z)) le_rfl) le_rfl
    _ = a.award + b.award +
        (3*t.I.dust^5 + t.I.dust^64 + 2*t.I.L * (x.pile.defect / t.E r)) := by ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      gpay t [flat, q.src.vol_nonneg,
        div_nonneg x.pile.defect_nonneg (t.E_pos r).le] unfold [Pile.Flat]

namespace Part
variable (f)

/-- The entry of `a` obtained from `x` by mapping its packet along the injection `f.src`. -/
abbrev one (inj : Function.Injective f.src) (x : q.Entry) : a.Entry where
  packet := x.packet.map f.src inj
  tone := by
    intro i z φ h
    refine f.tone x _ id ?_ i z φ h
    intro ι _ a B j p
    exact le_rfl

-- Single participant comparison.
lemma ask_one (inj : Function.Injective f.src) (x : q.Entry) (i)
    (noise : a.mist i = (q.mist i).map (f.dst i)) :
    a.ask i (f.one inj x) ≤ q.ask i x := by
  apply div_le_div_of_nonneg_right _ (t.E_pos r).le
  unfold ray
  rw [noise, show (f.one inj x).pile = x.pile.map f.src from rfl,
    Deck.map_map, f.square, ← Deck.map_map, ← Deck.add_map]
  exact Deck.ent_map_le ..

lemma leaf (x : q.Entry) (C : t.Rolling) (ha : a.src.vol ≤ t.I.H ^ 2)
    (noise : ∀ i, a.mist i = (q.mist i).map (f.dst i))
    (inj : Function.Injective f.src) :
    q.score x + t.I.dust^64 ≤ a.award + t.I.fee q.src.vol / t.I.G := by
  have l : q.score x ≤ a.score (f.one inj x) := by
    apply sub_le_sub le_rfl
    apply mul_le_mul_of_nonneg_left _ (by gpay t)
    exact Finset.expect_le_expect (fun i _ => f.ask_one inj x i (noise i))
  apply (add_le_add (l.trans (a.score_award C ha _)) le_rfl).trans
  rw [add_assoc]
  apply add_le_add le_rfl
  gpay t [q.src.vol_nonneg]

end Part
end Receipt
end OAI.NumberTheory.EllipticRank.Gate
