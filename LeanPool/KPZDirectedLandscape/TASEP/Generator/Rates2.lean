/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Generator.Rates
import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs2
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Revealing the last attempted label

Split a vector of labels into its final label and its prefix. Every vector
has uniform mass, so the resulting event probability is the average of the
prefix probabilities for the corresponding preimages.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem attemptCountMass_eq_sum {N k : ℕ} [Nonempty (Fin N)] (hN : 0 < N)
    (y : Config N) (A : Set (Config N)) :
    attemptCountMass y A k =
      ∑ labels : Fin k → Fin N,
        if (List.ofFn labels).foldl attempt y ∈ A then ((N : ℝ)⁻¹) ^ k else 0 := by
  classical
  let s := (Finset.univ : Finset (Fin k → Fin N)).filter
    (fun labels => (List.ofFn labels).foldl attempt y ∈ A)
  have hs : (s : Set (Fin k → Fin N)) =
      (fun labels => (List.ofFn labels).foldl attempt y) ⁻¹' A := by
    ext labels
    simp [s]
  unfold attemptCountMass
  rw [← hs, ← sum_measureReal_singleton]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro labels _
  rw [measureReal_def, law_label_vector_singleton hN, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

open Classical in
private theorem attempt_foldl_snoc {N k : ℕ} (y : Config N)
    (labels : Fin k → Fin N) (i : Fin N) :
    (List.ofFn (Fin.snoc labels i)).foldl attempt y =
      attempt ((List.ofFn labels).foldl attempt y) i := by
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

open Classical in
private theorem attemptCountMass_succ {N : ℕ} [Nonempty (Fin N)] (hN : 0 < N)
    (y : Config N) (A : Set (Config N)) (k : ℕ) :
    (N : ℝ) * attemptCountMass y A (k + 1) =
      ∑ i : Fin N, attemptCountMass y ((fun z => attempt z i) ⁻¹' A) k := by
  classical
  simp_rw [attemptCountMass_eq_sum hN y]
  let e := Fin.snocEquiv (fun _ : Fin (k + 1) => Fin N)
  have hsplit :
      (∑ labels : Fin (k + 1) → Fin N,
        if (List.ofFn labels).foldl attempt y ∈ A then ((N : ℝ)⁻¹) ^ (k + 1) else 0) =
      ∑ pair : Fin N × (Fin k → Fin N),
        if attempt ((List.ofFn pair.2).foldl attempt y) pair.1 ∈ A
        then ((N : ℝ)⁻¹) ^ (k + 1) else 0 := by
    symm
    apply Fintype.sum_equiv e
    intro pair
    change _ = if (List.ofFn (Fin.snoc pair.2 pair.1)).foldl attempt y ∈ A then _ else _
    rw [attempt_foldl_snoc]
  rw [hsplit, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro labels _
  change (N : ℝ) * (if attempt ((List.ofFn labels).foldl attempt y) i ∈ A
    then ((N : ℝ)⁻¹) ^ (k + 1) else 0) =
    (if attempt ((List.ofFn labels).foldl attempt y) i ∈ A then ((N : ℝ)⁻¹) ^ k else 0)
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs
  · rw [pow_succ, mul_comm (((N : ℝ)⁻¹) ^ k), ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · rw [mul_zero]

open Classical in
private theorem attemptCountMass_preimage_attempt {N : ℕ} [Nonempty (Fin N)]
    (y x : Config N) (i : Fin N) (k : ℕ) :
    attemptCountMass y ((fun z => attempt z i) ⁻¹' {x}) k =
      (if attempt x i = x then attemptCountMass y {x} k else 0) +
      (if attemptLeft x i = x then 0 else attemptCountMass y {attemptLeft x i} k) := by
  classical
  rw [attempt_preimage_singleton]
  by_cases h : attempt x i = x <;> by_cases hleft : attemptLeft x i = x
  · simp [h, hleft]
  · simp only [h, hleft, ite_true, ite_false, preimage_union, attemptCountMass]
    apply measureReal_union
    · exact (Set.disjoint_singleton.mpr (Ne.symm hleft)).preimage _
    · exact law_measurable_foldl y (measurableSet_singleton _)
    · exact measure_ne_top _ _
    · exact measure_ne_top _ _
  · simp [h, hleft, attemptCountMass]
  · simp [h, hleft]

open Classical in
/-- At fixed attempt count, the increment multiplied by the total attempt
rate is the finite forward generator applied to the current masses. -/
theorem attemptCountMass_forward {N : ℕ} [Nonempty (Fin N)] (hN : 0 < N)
    (y x : Config N) (k : ℕ) :
    (N : ℝ) * (attemptCountMass y {x} (k + 1) - attemptCountMass y {x} k) =
      forwardRates (fun z => attemptCountMass y {z} k) x := by
  rw [mul_sub, attemptCountMass_succ hN, forwardRates_eq_sum_attempts]
  simp_rw [attemptCountMass_preimage_attempt]

end KPZDirectedLandscape.TASEP
