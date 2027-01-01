/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Batch

/-! # One sensor block -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}

open scoped Classical in
/-- Mesh spacing, depending on band and number of possible readings. -/
structure Mesh where
  /-- The positive mesh spacing for each band and number of possible readings. -/
  gap : Band → ℕ → ℝ
  pos (b i) : 0 < gap b i

open scoped Classical in
/-- The mesh gap for band `b` at the number of distinct values of `f`. -/
def Mesh.span (M : Mesh) (b : Band) (f : α → β) := M.gap b (Nat.card (Set.range f))

open scoped Classical in
lemma Mesh.span_pos (M : Mesh) (b : Band) (f : α → β) : 0 < M.span b f := M.pos ..

open scoped Classical in
/-- The mesh span for the band and read map of a sensor. -/
def Mesh.step (M : Mesh) (z : Sensor K α) := M.span z.band z.read

open scoped Classical in
lemma Mesh.step_pos (M : Mesh) (z : Sensor K α) : 0 < M.step z := M.pos ..

open scoped Classical in
/-- Box selector for one sensor (plus index, minus index; or skip). -/
abbrev Pick (n : ℕ) := Option (Fin n × Fin n)

open scoped Classical in
/-- Mesh point. -/
def cut (m : ℝ) (i : Fin n) : ℝ := m * (i.val + 1)

open scoped Classical in
lemma cut_nn {m : ℝ} (h : 0 ≤ m) (i : Fin n) : 0 ≤ cut m i :=
  mul_nonneg h (by positivity)

open scoped Classical in
lemma cut_le {m : ℝ} (h : 0 ≤ m) (i : Fin n) : cut m i ≤ m * n :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) h

open scoped Classical in
/-- The cut of `m` at the first component of the pick, or `0` if there is none. -/
def cutP (m : ℝ) (o : Pick n) : ℝ := Option.elim o 0 (fun p => cut m p.1)

open scoped Classical in
/-- The cut of `m` at the second component of the pick, or `0` if there is none. -/
def cutM (m : ℝ) (o : Pick n) : ℝ := Option.elim o 0 (fun p => cut m p.2)

open scoped Classical in
lemma cutP_nn {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ cutP m o := by
  cases o
  · exact le_rfl
  · exact cut_nn h _

open scoped Classical in
lemma cutP_le {m : ℝ} (h : 0 ≤ m) (o : Pick n) : cutP m o ≤ m * n := by
  cases o
  · exact mul_nonneg h (Nat.cast_nonneg _)
  · exact cut_le h _

open scoped Classical in
lemma cutM_nn {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ cutM m o := by
  cases o
  · exact le_rfl
  · exact cut_nn h _

open scoped Classical in
lemma cutM_le {m : ℝ} (h : 0 ≤ m) (o : Pick n) : cutM m o ≤ m * n := by
  cases o
  · exact mul_nonneg h (Nat.cast_nonneg _)
  · exact cut_le h _

open scoped Classical in
/-- `n` if something is picked, and `0` otherwise. -/
def units (o : Pick n) : ℝ := Option.elim o 0 (fun _ => n)

open scoped Classical in
/-- The linear combination `a * cutP + b * cutM` of the two cuts with the band weights. -/
def tick (b : Band) (m : ℝ) (o : Pick n) : ℝ :=
  b.a * cutP m o + b.b * cutM m o

open scoped Classical in
lemma tick_nn (b) {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ tick b m o :=
  add_nonneg (mul_nonneg b.pos.le (cutP_nn h o)) (mul_nonneg b.pos'.le (cutM_nn h o))

open scoped Classical in
/-- The logarithmic drift of a pick: `units * (log t + log (reach b))` plus half its tick. -/
def drift (t : ℝ) (b : Band) (m : ℝ) (o : Pick n) : ℝ :=
  units o * (Real.log t + Real.log (reach b)) + tick b m o / 2

open scoped Classical in
/-- Nominal debit. -/
def debit (M : Mesh) (t : ℝ) (z : Sensor K α) (o : Pick n) : ℝ :=
  (z.plus-z.minus) * drift t z.band (M.step z) o

open scoped Classical in
lemma debit_eq (M : Mesh) (t : ℝ) (z : Sensor K α) (o : Pick n) :
    debit M t z o = units o * ideal t z + z.size * tick z.band (M.step z) o := by
  unfold debit drift ideal Sensor.plus Sensor.minus
  ring

open scoped Classical in
/-- The layout of two atoms, at `p` and at `q`. -/
abbrev pair {R X Y : Type} (p q : R) : Layout R (X × Y) :=
  (Layout.atom p X).prod (.atom q Y)

open scoped Classical in
/-- The binomial term `(j choose k) * x ^ (j - k)`. -/
def cell {R : Type} [CommSemiring R] (x : R) (j k : ℕ) := (j.choose k : R) * x ^ (j-k)

open scoped Classical in
/-- The product over coordinates of the binomial terms `cell (x i) (j i) (k i)`. -/
def brick {R : Type} [CommSemiring R] (x : Fin n → R) (j k : Fin n → ℕ) :=
  ∏ i, cell (x i) (j i) (k i)

open scoped Classical in
@[simp] lemma brick_zero {R : Type} [CommSemiring R] (x : Fin n → R) :
    brick x 0 0 = 1 := by simp [brick,cell]

open scoped Classical in
lemma map_brick {R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T)
    (x : Fin n → R) (j k) : f (brick x j k) = brick (f ∘ x) j k := by simp [brick,cell]

open scoped Classical in
/-- The ledger posting the binomial matrices of `x ∘ a` on the pair `p`, `q`, indexed by batches. -/
def wave {R : Type} (P : Market R L) (p q : R) (r s : ℝ) (x : α → L) :
    Ledger P (Fin n → α) :=
  post P (pair p q) (fun (e : Batch n r × Batch n s) a => brick (x ∘ a) e.1 e.2)

open scoped Classical in
@[simp] lemma wave_nil {R : Type} (P : Market R L) (p q : R) (x : α → L) :
    wave (n:=n) P p q 0 0 x = 0 := by
  rw [wave,← post_zero]
  let : Unique (Batch n 0 × Batch n 0) := ⟨⟨0⟩,fun _ => Subsingleton.elim ..⟩
  refine post_eq (Equiv.ofUnique ..) (fun _ _ _ _ => trivial) ?_
  intro e
  rw [Subsingleton.elim e (0,0)]
  ext; simp

open scoped Classical in
/-- The wave ledger of a sensor with a given pick, minus its debit. -/
def packet (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (z : Sensor K α) (o : Pick n) : Ledger P (Fin n → α) :=
  wave P (S.core z.plus) (S.core z.minus)
    (cutP (M.step z) o * t) (cutM (M.step z) o * t) (fun a => σ (z.read a)) +
  coin (-debit M t z o)

open scoped Classical in
@[simp] lemma packet_none (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (z : Sensor K α) :
    packet (n:=n) P σ M t z none = 0 := by
  simp [packet,debit_eq,units,tick,cutP,cutM]

open scoped Classical in
/-- Box ledgers for a configuration. -/
def boxes (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (n : ℕ) (t : ℝ) :
    Config S K α →+ Set (Ledger P (Fin n → α)) where
  toFun x :=
    {repeatBy (Fin n) (notes P x)} +
      (x.sensors.map fun z => Set.range (packet P σ M t z)).sum
  map_zero' := by simp; rfl
  map_add' := by
    intros; simp only [map_add, sensors_add,Multiset.map_add,Multiset.sum_add]
    rw [add_add_add_comm,Set.singleton_add_singleton]

variable {P : Market S.Site L} {σ : K →+* L} {M : Mesh} {t : ℝ}

open scoped Classical in
@[simp] lemma boxes_sensor (z : Sensor K α) :
    boxes P σ M n t (sensor z) = Set.range (packet P σ M t z) := by simp [boxes]

variable [Finite α] [Nonempty α]

open scoped Classical in
@[simp] lemma boxes_record {B : Type} (p : S.Site) (f : α → B) :
    boxes P σ M n t (record p f) = {repeatBy (Fin n) (stamp P p f)} := by simp [boxes]

open scoped Classical in
lemma boxes_finite (x : Config S K α) :
    (boxes P σ M n t x).Finite := by
  induction x using Config.induction_on
  case add h g => rw [map_add]; exact h.add g
  case zero => rw [map_zero]; exact Set.finite_singleton _
  case mask => rw [boxes_sensor]; exact Set.finite_range _
  case record => rw [boxes_record]; exact Set.finite_singleton _

open scoped Classical in
lemma base_mem_boxes (x : Config S K α) :
    repeatBy (Fin n) (notes P x) ∈ boxes P σ M n t x := by
  induction x using Config.induction_on
  case add h g =>
    rw [map_add,map_add,map_add]
    exact Set.add_mem_add h g
  case mask => rw [notes_sensor,map_zero,boxes_sensor]; exact ⟨_,packet_none ..⟩
  all_goals simp

end OAI.NumberTheory.RankCircuits.Aero
