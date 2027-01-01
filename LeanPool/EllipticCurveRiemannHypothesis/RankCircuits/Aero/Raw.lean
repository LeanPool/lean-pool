/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Hand
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Notes
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Inner
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Newton
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Config.Cost

/-! # Raw scope ledgers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]

open scoped Classical in
/-- Near (plus) end of sensor: power requests. -/
def front (S : Scene) (t : ℝ) (z : Sensor K α) : Chip.Pair S.Site :=
  ⟨S.core z.plus, -(z.size*z.band.a/t)⟩

open scoped Classical in
/-- Far end of sensor: row location and score (pairing negates score). -/
def rear (S : Scene) (t : ℝ) (z : Sensor K α) : Chip.Pair S.Site :=
  ⟨S.core z.minus, z.size*z.band.b/t⟩

namespace Inner

variable (d : Inner K L) (i : d.State S)

open scoped Classical in
/-- The embedded values of the sensor's read map. -/
def signal (z : Sensor K α) : α → L := fun a => d.σ (z.read a)

open scoped Classical in
/-- The scope ledger between the front and rear of a sensor with its signal. -/
def openSensor (z : Sensor K α) :=
  scope (d.price i) (front S i.t z) (rear S i.t z) (d.signal z)

open scoped Classical in
/-- The price of the pulse between the front and rear of a sensor. -/
def trim (z : Sensor K α) := pulse (d.price i) (front S i.t z) (rear S i.t z)

open scoped Classical in
/-- The open sensor ledger minus its trim. -/
def lens (z : Sensor K α) : Ledger (d.market i) α :=
  d.openSensor i z + coin (-d.trim i z)

open scoped Classical in
/-- Raw portfolio. -/
def raw : Config S K α →+ Ledger (d.market i) α where
  toFun x := notes _ x + (x.sensors.map (d.lens i)).sum
  map_zero' := by simp
  map_add' := by intros; simp; abel

open scoped Classical in
lemma tpos : (0:ℝ) < i.t := by exact_mod_cast i.pos

open scoped Classical in
@[simp] lemma raw_sensor (z : Sensor K α) :
    d.raw i (sensor z) = d.lens i z := by simp [raw]

variable {z : Sensor K α}

open scoped Classical in
lemma low (hz : 0 ≤ z.size) : Low (front S i.t z) (rear S i.t z) := by
  rcases hz.eq_or_lt with e|e
  · right; simp [front,rear,Sensor.plus,Sensor.minus,← e]
  exact .inl (lt_trans
    (neg_neg_of_pos (div_pos (mul_pos e z.band.pos) (d.tpos i)))
    (div_pos (mul_pos e z.band.pos') (d.tpos i)))

open scoped Classical in
lemma low_front (hz : 0 ≤ z.size) : (front S i.t z).score ≤ 0 :=
  neg_nonpos.mpr (div_nonneg (mul_nonneg hz z.band.pos.le) (d.tpos i).le)

open scoped Classical in
lemma lens_nn (hz : 0 ≤ z.size) : 0 ≤ d.lens i z := by
  rw [lens,← coin_move,zero_add]
  exact pulse_le_scope _ (d.low i hz) _

variable [Finite α] [Nonempty α] {x : Config S K α}

open scoped Classical in
lemma lens_le (hz : 0 ≤ z.size) :
    d.lens i z ≤ stamp (d.market i) (S.core z.plus) z.read := by
  rw [lens,coin_move,neg_neg]
  exact (scope_via_stamp (z:=d.signal z) (d.price i) (d.low i hz) (d.low_front i hz)
    (fun _ => d.integral i _)).trans
    (add_le_add (stamp_mono _ (fun _ _ h => by simp [signal,h])) le_rfl)

open scoped Classical in
@[simp] lemma raw_record {B : Type} (p : S.Site) (f : α → B) :
    d.raw i (record p f) = stamp (d.market i) p f := by simp [raw]

open scoped Classical in
@[simp] lemma raw_pull [Finite β] [Nonempty β] (g : β → α) (x : Config S K α) :
    d.raw i (pull g x) = pre g (d.raw i x) := by
  induction x using Config.induction_on
  case mask =>
    rw [pull_mask, raw_sensor,raw_sensor,lens,lens,map_add,pre_coin]
    rw [openSensor,openSensor,pre_scope]
    rfl
  all_goals simp [*]

open scoped Classical in
lemma notes_le (hx : x.Good) : notes (d.market i) x ≤ d.raw i x := by
  induction x using Config.induction_on with
  | mask => rw [notes_sensor, raw_sensor]; exact d.lens_nn i (good_mask.mp hx)
  | add x y a b =>
    rw [map_add,map_add]
    exact add_le_add (a (good_add.mp hx).1) (b (good_add.mp hx).2)
  | _ => simp

open scoped Classical in
lemma raw_nn (hx : x.Good) : 0 ≤ d.raw i x :=
  (stock_notes _).pos.trans (d.notes_le i hx)

open scoped Classical in
lemma raw_cost_nn (hx : x.Valid) : 0 ≤ cost (d.raw i x) :=
  (cost_notes hx.sep).trans (cost_mono (d.notes_le i hx.good))

open scoped Classical in
lemma raw_hand {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    Hand (d.raw i x) (stamp (d.market i) p f) :=
  (stock_notes x).hand.more.free (stock_stamp ..).pos (held h)

open scoped Classical in
lemma raw_held (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read) :
    Hand (d.raw i x) (d.lens i z) :=
  (d.raw_hand i h).free (d.lens_nn i hz) (d.lens_le i hz)

end Inner
end OAI.NumberTheory.RankCircuits.Aero
