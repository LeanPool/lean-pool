/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Trim

/-! # Block requests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector
    Bose Device

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}

open scoped Classical in
/-- Total request. -/
def weight (x : Fin n → ℕ) : ℝ := ∑ i, x i

open scoped Classical in
@[simp] lemma weight_zero : weight (0 : Fin n → ℕ) = 0 := by simp [weight]

open scoped Classical in
lemma weight_nn (x : Fin n → ℕ) : 0 ≤ weight x := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

open scoped Classical in
lemma le_weight (x : Fin n → ℕ) (i) : (x i : ℝ) ≤ weight x :=
  Finset.single_le_sum (f:=fun j => (x j:ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)

open scoped Classical in
/-- Sequence of requests within the total threshold. -/
abbrev Batch (n : ℕ) (m : ℝ) := {x : Fin n → ℕ // weight x ≤ max 0 m}

open scoped Classical in
instance (m) : Zero (Batch n m) := ⟨0, by simp⟩

open scoped Classical in
@[simp] lemma val_batch_zero (m) : (0 : Batch n m).val = 0 := rfl

open scoped Classical in
lemma batch_le {m} (x : Batch n m) (hm : 0 ≤ m) : weight x.val ≤ m :=
  x.property.trans (max_le hm le_rfl)

open scoped Classical in
/-- Requests through threshold. -/
abbrev Segment (m : ℝ) := Fin (⌊m⌋₊+1)

open scoped Classical in
lemma seg_le {m} (hm : 0 ≤ m) (i : Segment m) : (i.val : ℝ) ≤ m :=
  (Nat.le_floor_iff hm).mp (Nat.le_of_lt_succ i.isLt)

open scoped Classical in
/-- The embedding of a batch of mass at most `m` into functions into `Segment m'`, for `m' ≥ max 0
m`. -/
noncomputable def readBatch {m m' : ℝ} (h : max 0 m ≤ m') : Batch n m ↪ (Fin n → Segment m') where
  toFun x i := ⟨x.val i,
      Nat.lt_succ_iff.mpr (Nat.le_floor ((le_weight _ i).trans (x.property.trans h)))⟩
  inj' _ _ e := Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))

open scoped Classical in
instance (m) : Finite (Batch n m) := Finite.of_injective _ (readBatch le_rfl).injective

open scoped Classical in
instance : Unique (Batch n 0) := Unique.mk ⟨0⟩ (fun x => Subtype.ext (funext fun i => by
  simpa using (le_weight x.val i).trans (batch_le x le_rfl)))

open scoped Classical in
/-- Logarithmic volume. -/
def mass (X : Type) := Real.log (Nat.card X)

open scoped Classical in
lemma mass_nn (X) : 0 ≤ mass X := Real.log_natCast_nonneg _

open scoped Classical in
@[simp] lemma mass_prod [Finite α] [Finite β] [Nonempty α] [Nonempty β] :
    mass (α × β) = mass α + mass β := by simp [mass,Real.log_mul, Nat.card_pos.ne']

open scoped Classical in
@[simp] lemma mass_pi {I : Type} [Fintype I] (X : I → Type) [∀ i, Finite (X i)]
    [∀ i, Nonempty (X i)] :
    mass (∀ i, X i) = ∑ i, mass (X i) := by
  simp [mass,Nat.card_pi,Real.log_prod,Nat.card_pos.ne']

open scoped Classical in
lemma mass_inj [Finite α] [Finite β] [Nonempty α] (e : α ↪ β) : mass α ≤ mass β :=
  Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (by exact_mod_cast Nat.card_le_card_of_injective _ e.injective)

open scoped Classical in
lemma mass_segment {d t : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t) :
    mass (Segment (d*t)) ≤ Real.log t + Real.log (d+1) := by
  simp only [mass,Segment,Nat.card_fin,Nat.cast_add,Nat.cast_one]
  rw [← Real.log_mul (by positivity) (by positivity), mul_comm t,add_mul,one_mul]
  exact Real.log_le_log (by positivity) (add_le_add (Nat.floor_le (by positivity)) ht)

open scoped Classical in
lemma mass_batch {d t : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t) :
    mass (Batch n (d*t)) ≤ n*(Real.log t + Real.log (d+1)) := by
  refine (mass_inj (readBatch (max_le (by positivity) le_rfl))).trans ?_
  simp only [mass_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mass_segment hd ht) (Nat.cast_nonneg _)

open scoped Classical in
lemma mass_limit {a b : ℝ} {T : ℝ → Type}
    (h : ∀ t, 1 ≤ t → mass (T t) ≤ a * Real.log t + b) :
    Tendsto (fun t => mass (T t) / t) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ (g := fun t => (a * Real.log t + b) / t) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using div_nonneg (mass_nn _) ht
  · filter_upwards [eventually_ge_atTop 1] with t ht using
      div_le_div_of_nonneg_right (h _ ht) (by positivity)
  · simpa [add_div,mul_div_assoc] using!
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul a).add
        ((tendsto_const_nhds (x:=b)).div_atTop tendsto_id)

open scoped Classical in
lemma seg_limit {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun t : ℝ => mass (Segment (d*t)) / t) atTop (𝓝 0) :=
  mass_limit (a:=1) (b:=_) (fun _ h => by rw [one_mul]; exact mass_segment hd h)

open scoped Classical in
lemma batch_limit (n) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun t : ℝ => mass (Batch n (d*t)) / t) atTop (𝓝 0) :=
  mass_limit (fun _ h => (mass_batch hd h).trans_eq (mul_add ..))

end OAI.NumberTheory.RankCircuits.Aero
