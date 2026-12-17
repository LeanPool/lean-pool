/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdTaylorUnsigned

/-! # Metered Boolean-gate realization of one complete fraction-free Taylor update
The denominator lift, next term, next denominator, and both sign contributions use
the explicit binary circuits. All values are capped only after proving no discarded
bit is nonzero. Gate counts sum each produced temporary once (no duplicated evaluation). -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource
/-- One fully explicit capped product, without a unit-cost Nat multiply. -/
def mulWire (w : ℕ) (a b : List Bool) : List Bool × ℕ :=
  let v := times a b;
  (v.1.take w, v.2 + w)
/-- One fully explicit capped addition, without a unit-cost Nat add. -/
def addWire (w : ℕ) (a b : List Bool) : List Bool × ℕ :=
  let v := plus a b false;
  (v.1.take w, v.2 + w)
/-- Cost upper bound for one actual capped binary multiplication at width w. -/
def mulFee (w : ℕ) : ℕ :=
  w * (18 * w + 1) + w
/-- Cost upper bound for one actual capped binary addition at width w. -/
def addFee (w : ℕ) : ℕ :=
  7 * w
/-- A bit word with the stated integer meaning, occupying no more than w cells. -/
structure FitsWire (a : List Bool) (x w : ℕ) : Prop where
  v : value a = x
  width : a.length ≤ w
private theorem mulWire_ok {a b : List Bool} {A B w : ℕ} (ha : FitsWire a A w)
    (hb : FitsWire b B w) (fit : A * B < 2 ^ w) :
    FitsWire (mulWire w a b).1 (A * B) w ∧ (mulWire w a b).2 ≤ mulFee w :=
  by
  obtain ⟨v, _⟩ := times_value_width a b
  change FitsWire ((times a b).1.take w) (A * B) w ∧ (times a b).2 + w ≤ mulFee w
  refine ⟨⟨by rw [mask_value, v, ha.v, hb.v, Nat.mod_eq_of_lt fit], by simp⟩, ?_⟩
  have p := times_gates a b
  dsimp [mulFee]; apply Nat.add_le_add_right; apply p.trans
  exact Nat.mul_le_mul ha.width (by have := ha.width; have := hb.width; omega)
private theorem addWire_ok {a b : List Bool} {A B w : ℕ} (ha : FitsWire a A w)
    (hb : FitsWire b B w) (fit : A + B < 2 ^ w) :
    FitsWire (addWire w a b).1 (A + B) w ∧ (addWire w a b).2 ≤ addFee w :=
  by
  obtain ⟨v, _, g⟩ := plus_spec a b false
  change FitsWire ((plus a b false).1.take w) (A + B) w ∧ (plus a b false).2 + w ≤ addFee w
  refine ⟨⟨by rw [mask_value, v, ha.v, hb.v]; simpa using Nat.mod_eq_of_lt fit, by simp⟩, ?_⟩
  rw [g]; unfold addFee
  have h := max_le ha.width hb.width; omega
/-- Circuit tape for the four nonnegative exact registers. -/
structure TaylorWires where
  /-- The bit word for the current unsigned Taylor term numerator. -/
  t : List Bool
  /-- The bit word for the common denominator. -/
  d : List Bool
  /-- The accumulated numerator word for positive terms. -/
  p : List Bool
  /-- The accumulated numerator word for negative terms. -/
  m : List Bool
  /-- The charged work of the Taylor circuit so far. -/
  pay : ℕ
/-- The constant public branch sign comes from the unrolled term index n only. -/
def wireStep (w : ℕ) (A B idx : List Bool) (minus : Bool) (v : TaylorWires) : TaylorWires :=
  let l := mulWire w B idx;
  let t := mulWire w v.t A;
  let d := mulWire w v.d l.1
  let p0 := mulWire w v.p l.1;
  let m0 := mulWire w v.m l.1
  let p := addWire w p0.1 (if minus then [] else t.1)
  let m := addWire w m0.1 (if minus then t.1 else [])
  ⟨t.1, d.1, p.1, m.1, v.pay + l.2 + t.2 + d.2 + p0.2 + m0.2 + p.2 + m.2 + 3 * (w + 1)⟩
/-- Exact native state stored on the four distinguishable bit tapes. -/
structure TaylorWires.Match (v : TaylorWires) (z : FourNat) (w : ℕ) : Prop where
  t : FitsWire v.t z.t w
  d : FitsWire v.d z.d w
  p : FitsWire v.p z.pos w
  m : FitsWire v.m z.neg w
/-- Per update five actual bit multiplies, two adds and fixed routing overhead suffice. -/
def stepFee (w : ℕ) : ℕ :=
  5 * mulFee w + 2 * addFee w + 3 * (w + 1)
private theorem cutWire {w x : ℕ} (fit : x < 2 ^ w) : FitsWire (word w x) x w :=
  ⟨(word_spec w x fit).1, (word_spec w x fit).2.le⟩
private theorem nilWire (w : ℕ) : FitsWire [] 0 w :=
  ⟨rfl, Nat.zero_le _⟩
/-- A single tape update on actual bounded state exactly implements FourNat.next. -/
theorem wireStep_ok {v : TaylorWires} {a b ix : List Bool} {A B n w : ℕ} {s : FourNat}
    (matchv : v.Match s w) (fa : FitsWire a A w) (fb : FitsWire b B w)
    (fn' : FitsWire ix (n + 1) w) (denpos : 0 < s.d)
    (base :
      let t := s.next A B n
      t.t < 2 ^ w ∧ t.d < 2 ^ w ∧ t.pos < 2 ^ w ∧ t.neg < 2 ^ w) :
    let out := wireStep w a b ix (decide (n % 2 = 0)) v
    out.Match (s.next A B n) w ∧ out.pay ≤ v.pay + stepFee w :=
  by
  let l := B * (n + 1); let tt := s.t * A
  have lim : s.d * l < 2 ^ w := base.2.1
  have lf : l < 2 ^ w := (Nat.le_mul_of_pos_left _ denpos).trans_lt lim
  obtain ⟨wl, cl⟩ := mulWire_ok fb fn' lf
  obtain ⟨wt, ct⟩ := mulWire_ok matchv.t fa base.1
  obtain ⟨wd, cd⟩ := mulWire_ok matchv.d wl lim
  have pl : s.pos * l < 2 ^ w := (Nat.le_add_right ..).trans_lt base.2.2.1
  have ml : s.neg * l < 2 ^ w := (Nat.le_add_right ..).trans_lt base.2.2.2
  obtain ⟨wp, cp⟩ := mulWire_ok matchv.p wl pl
  obtain ⟨wm, cm⟩ := mulWire_ok matchv.m wl ml
  let f : Bool := decide (n % 2 = 0)
  have pt :
    FitsWire (if f then [] else (mulWire w v.t a).1) (if n % 2 = 0 then 0 else tt) w := by
    by_cases e : n % 2 = 0 <;> simp [f, e, tt, nilWire, wt]
  have mt :
    FitsWire (if f then (mulWire w v.t a).1 else []) (if n % 2 = 0 then tt else 0) w := by
    by_cases e : n % 2 = 0 <;> simp [f, e, tt, nilWire, wt]
  obtain ⟨wp', cp'⟩ := addWire_ok wp pt base.2.2.1
  obtain ⟨wm', cm'⟩ := addWire_ok wm mt base.2.2.2
  refine ⟨⟨wt, wd, wp', wm'⟩, ?_⟩
  change v.pay + _ + _ + _ + _ + _ + _ + _ + _ ≤ v.pay + stepFee w
  dsimp only [stepFee]; dsimp only [f] at cp' cm'
  omega
end C200.Coding.InnerBits
