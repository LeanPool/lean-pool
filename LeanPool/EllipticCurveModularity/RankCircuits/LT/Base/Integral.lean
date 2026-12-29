/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import Mathlib.Analysis.Normed.Ring.Ultra
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Degree
import LeanPool.EllipticCurveModularity.Support.Algebra.Order.MultiplicationBounds

/-! # Rings of integers of local fields and algebras -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

open scoped Classical in
private def closedUnitBall (X : Type) [NormedCommRing X] [NormOneClass X] [IsUltrametricDist X] :
    Subring X where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by intro; simp
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mul_mem' hx hy := (norm_mul_le _ _).trans
    (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy)

open scoped Classical in
/-- The ring of integers of `v.F`: the closed unit ball at a prime, and all of `v.F` over the real
row. -/
def Spot.int (v : Spot K r) : Subring v.F :=
  match r, v with
  | none, _ => ⊤
  | some _, _ => closedUnitBall _

open scoped Classical in
/-- The integral subring of `B K r`: the closed unit ball at a prime, and everything over the real
row. -/
def B.int (K : Type) [Field K] [NumberField K] (r : Row) : Subring (B K r) :=
  match r with
  | none => ⊤
  | some _ => closedUnitBall _

open scoped Classical in
@[simp] lemma Spot.mem_int {v : Spot K (some p)} {x : v.F} : x ∈ v.int ↔ ‖x‖ ≤ 1 := by rfl
open scoped Classical in
@[simp] lemma B.mem_int {x : B K (some p)} : x ∈ B.int K (some p) ↔ ‖x‖ ≤ 1 := by rfl

open scoped Classical in
@[simp] lemma Spot.int_none (v : Spot K none) : v.int = ⊤ := by rfl
open scoped Classical in
@[simp] lemma B.int_none : B.int K none = ⊤ := by rfl

open scoped Classical in
lemma cofinite_row {P : Row → Prop} :
    (∀ᶠ r in cofinite, P r) ↔ ∀ᶠ p in cofinite, P (some p) := by
  refine ⟨(Function.Injective.tendsto_cofinite (Option.some_injective _)).eventually, fun h => ?_⟩
  rw [eventually_cofinite] at *
  exact ((h.image some).insert none).subset (by rintro (_|p) h <;> simp only [Set.mem_insert_iff,
    Set.mem_image, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_const, or_false,
    Option.some.injEq, exists_eq_right, false_or]; exact h)

open scoped Classical in
lemma cofinite_large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have h := (Subtype.val_injective (p:=Nat.Prime)).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h
  exact h.eventually (eventually_gt_atTop n)

open scoped Classical in
lemma norm_rat_late (q : ℚ) : ∀ᶠ p : Nat.Primes in cofinite, ‖(q : ℚ_[p])‖ ≤ 1 := by
  filter_upwards [cofinite_large q.den] with p hp
  rw [Rat.cast_def, norm_div, Padic.norm_natCast_eq_one_iff.mpr
    (p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt q.den_pos hp)), div_one]
  exact IsUltrametricDist.norm_intCast_le_one _ _

namespace B

open scoped Classical in
lemma diag_late (x : K) : ∀ᶠ r in cofinite, diag r x ∈ int K r := by
  rw [cofinite_row]
  let I := Fin (Module.finrank ℚ K)
  have : Nonempty I := Fin.pos_iff_nonempty.mp Module.finrank_pos
  let b : Module.Basis I ℚ K := Module.finBasis ℚ K
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    norm_rat_late ((b.repr (x*b i)) j)] with p hp
  rw [mem_int, norm_le_iff]
  intro a
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖diag (some p) (b i) a‖) Finset.univ_nonempty
  have h : 0 < ‖diag (some p) (b i) a‖ := norm_pos_iff.mpr
    ((map_ne_zero ((eval _ a).comp (diag (some p)))).mpr (b.ne_zero i))
  apply le_of_mul_le_mul_right _ h
  rw [one_mul, ← norm_mul, ← mul_apply, ← map_mul]
  conv_lhs =>
    rw [← b.sum_repr (x*b i), map_sum, sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro j hj
  rw [diag_qsmul, smul_apply_some, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hp i j)).trans (hi j hj)

open scoped Classical in
lemma int_ball : (int K (some p) : Set (B K (some p))) = Metric.closedBall 0 1 := by
  ext; simp [Metric.mem_closedBall]

open scoped Classical in
lemma int_compact : IsCompact (int K (some p) : Set (B K (some p))) := by
  rw [int_ball]; exact isCompact_closedBall _ _

open scoped Classical in
lemma int_open : IsOpen (int K r : Set (B K r)) := by
  cases r
  · simp
  rw [int_ball]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

open scoped Classical in
lemma int_iff {x : B K r} :
    x ∈ int K r ↔ ∀ v : Spot K r, v.read x ∈ v.int := by
  cases r <;> simp [norm_le_spots]

open scoped Classical in
lemma map_int (f : K →+* L) {x : B K r} : map r f x ∈ int L r ↔ x ∈ int K r := by
  cases r <;> simp

end B

open scoped Classical in
lemma Spot.int_ball (v : Spot K (some p)) : (v.int : Set v.F) = Metric.closedBall 0 1 := by
  ext; simp [Metric.mem_closedBall]

open scoped Classical in
lemma Spot.int_compact (v : Spot K (some p)) : IsCompact (v.int : Set v.F) := by
  rw [int_ball]; exact isCompact_closedBall _ _

open scoped Classical in
lemma Spot.int_open (v : Spot K r) : IsOpen (v.int : Set v.F) := by
  cases r
  · simp
  rw [int_ball]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

end OAI.NumberTheory.RankCircuits.LT
