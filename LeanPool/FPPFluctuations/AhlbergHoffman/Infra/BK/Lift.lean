/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.BK.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The BK inequality for arbitrary open probabilities

The core argument (`Infra/BK/Basic`) needs every open probability to be at most `1/2` (or equal
to `1`). A coordinate with open probability `p` is the coordinatewise maximum of `k` independent
coordinates with open probability `q`, where `(1 - q)^k = 1 - p`; for large `k` all `q ≤ 1/2`
(or `q = 1`). Disjoint occurrence only becomes easier in the lifted space, so BK for the lifted
increasing events implies BK for the original ones.

* `AhlbergHoffman.BK.prob_disjointOcc_le`: BK for increasing events and all `0 ≤ p i ≤ 1`.
-/

@[expose] public section

open Finset Filter

namespace AhlbergHoffman.BK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The configuration on `ι` whose coordinate `i` is open iff some copy `(i, j)` is open. -/
def orMap (k : ℕ) (ω : ι × Fin k → Bool) : ι → Bool := fun i => decide (∃ j, ω (i, j) = true)

omit [Fintype ι] [DecidableEq ι] in
lemma monotone_orMap (k : ℕ) : Monotone (orMap (ι := ι) k) := by
  intro ω ω' h i
  simp only [orMap]
  rw [Bool.le_iff_imp]
  intro hi
  obtain ⟨j, hj⟩ := of_decide_eq_true hi
  exact decide_eq_true ⟨j, Bool.le_iff_imp.1 (h (i, j)) hj⟩

/-- The weight of a block of `k` independent coordinates with open probability `q`. -/
def blockWeight (k : ℕ) (q : ℝ) (g : Fin k → Bool) : ℝ := ∏ j, if g j then q else 1 - q

lemma sum_blockWeight (k : ℕ) (q : ℝ) : ∑ g : Fin k → Bool, blockWeight k q g = 1 := by
  unfold blockWeight
  have := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool))
    (fun _ b => if b then q else 1 - q)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp

lemma sum_blockWeight_or (k : ℕ) {q p : ℝ} (hqp : (1 - q) ^ k = 1 - p) (b : Bool) :
    ∑ g ∈ Finset.univ.filter (fun g : Fin k → Bool => decide (∃ j, g j = true) = b),
      blockWeight k q g = if b then p else 1 - p := by
  have hfalse : ∑ g ∈ Finset.univ.filter
      (fun g : Fin k → Bool => decide (∃ j, g j = true) = false), blockWeight k q g = 1 - p := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [blockWeight, hqp]
    · intro g hg hne
      exfalso
      refine hne (funext fun j => ?_)
      have : ¬ ∃ j, g j = true := by simpa using (Finset.mem_filter.1 hg).2
      simpa using fun h => this ⟨j, h⟩
    · intro h
      exfalso; apply h
      simp
  cases b
  · simpa using hfalse
  · have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : Fin k → Bool => decide (∃ j, g j = true) = true) (blockWeight k q)
    rw [sum_blockWeight] at hsplit
    have hnot : Finset.univ.filter (fun g : Fin k → Bool => ¬ decide (∃ j, g j = true) = true) =
        Finset.univ.filter (fun g : Fin k → Bool => decide (∃ j, g j = true) = false) := by
      ext g; simp
    rw [hnot, hfalse] at hsplit
    simp only [ite_true]
    linarith

omit [DecidableEq ι] in
lemma weight_lift (k : ℕ) (q : ι → ℝ) (ω : ι × Fin k → Bool) :
    weight (fun x : ι × Fin k => q x.1) ω = ∏ i, blockWeight k (q i) (fun j => ω (i, j)) := by
  unfold weight blockWeight
  rw [Fintype.prod_prod_type]

lemma sum_fiber_weight (k : ℕ) {q p : ι → ℝ} (hqp : ∀ i, (1 - q i) ^ k = 1 - p i)
    (ν : ι → Bool) :
    ∑ ω ∈ Finset.univ.filter (fun ω : ι × Fin k → Bool => orMap k ω = ν),
      weight (fun x : ι × Fin k => q x.1) ω = weight p ν := by
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω : ι × Fin k → Bool => orMap k ω = ν),
      weight (fun x : ι × Fin k => q x.1) ω =
      ∑ c ∈ Fintype.piFinset (fun i => Finset.univ.filter
          (fun g : Fin k → Bool => decide (∃ j, g j = true) = ν i)),
        ∏ i, blockWeight k (q i) (c i) := by
    refine Finset.sum_nbij' (fun ω i j => ω (i, j)) (fun c x => c x.1 x.2) ?_ ?_ ?_ ?_ ?_
    · intro ω hω
      have := (Finset.mem_filter.1 hω).2
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      exact congrFun this i
    · intro c hc
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext i
      exact hc i
    · intro ω _; rfl
    · intro c _; rfl
    · intro ω _
      exact weight_lift k q ω
  rw [h1, ← Finset.prod_univ_sum]
  unfold weight
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sum_blockWeight_or k (hqp i)]

lemma sum_orMap_preimage (k : ℕ) {q p : ι → ℝ} (hqp : ∀ i, (1 - q i) ^ k = 1 - p i)
    (E : Set (ι → Bool)) :
    prob (fun x : ι × Fin k => q x.1) (orMap k ⁻¹' E) = prob p E := by
  unfold prob
  have key : ∀ ω : ι × Fin k → Bool,
      (orMap k ⁻¹' E).indicator (weight fun x : ι × Fin k => q x.1) ω =
      E.indicator (fun ν => 1) (orMap k ω) * weight (fun x : ι × Fin k => q x.1) ω := by
    intro ω
    by_cases h : orMap k ω ∈ E
    · rw [Set.indicator_of_mem (show ω ∈ orMap k ⁻¹' E from h), Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem (show ω ∉ orMap k ⁻¹' E from h), Set.indicator_of_notMem h,
        zero_mul]
  simp_rw [key]
  rw [← Finset.sum_fiberwise Finset.univ (orMap (ι := ι) k)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hfib : ∑ ω ∈ Finset.univ.filter (fun ω : ι × Fin k → Bool => orMap k ω = ν),
      E.indicator (fun _ => (1 : ℝ)) (orMap k ω) * weight (fun x : ι × Fin k => q x.1) ω =
      ∑ ω ∈ Finset.univ.filter (fun ω : ι × Fin k → Bool => orMap k ω = ν),
        E.indicator (fun _ => (1 : ℝ)) ν * weight (fun x : ι × Fin k => q x.1) ω :=
    Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2]
  rw [hfib, ← Finset.mul_sum, sum_fiber_weight k hqp ν]
  by_cases h : ν ∈ E
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

omit [Fintype ι] [DecidableEq ι] in
lemma preimage_disjointOcc_subset (k : ℕ) (A B : Set (ι → Bool)) :
    orMap k ⁻¹' disjointOcc A B ⊆ disjointOcc (orMap k ⁻¹' A) (orMap k ⁻¹' B) := by
  rintro ω ⟨K, L, hd, hK, hL⟩
  refine ⟨K ×ˢ Finset.univ, L ×ˢ Finset.univ, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact Finset.disjoint_left.1 hd (Finset.mem_product.1 hx).1 (Finset.mem_product.1 hx').1
  · intro ω' hω'
    refine hK _ fun i hi => ?_
    simp only [orMap]
    refine decide_eq_decide.2 ?_
    constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, ?_⟩
    · rw [← hω' (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩)]; exact hj
    · rw [hω' (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩)]; exact hj
  · intro ω' hω'
    refine hL _ fun i hi => ?_
    simp only [orMap]
    refine decide_eq_decide.2 ?_
    constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨j, ?_⟩
    · rw [← hω' (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩)]; exact hj
    · rw [hω' (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩)]; exact hj

omit [Fintype ι] [DecidableEq ι] in
/-- Every family of open probabilities is the `k`-fold maximum of small ones. -/
lemma exists_lift [Finite ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∃ (k : ℕ) (q : ι → ℝ), 0 < k ∧ (∀ i, 0 ≤ q i ∧ (q i ≤ 1 / 2 ∨ q i = 1)) ∧
      ∀ i, (1 - q i) ^ k = 1 - p i := by
  have hev : ∀ i, ∀ᶠ n : ℕ in atTop, 1 - p i = 0 ∨ (1 / 2 : ℝ) ^ n ≤ 1 - p i := by
    intro i
    by_cases h : 1 - p i = 0
    · exact Eventually.of_forall fun _ => Or.inl h
    · have hpos : 0 < 1 - p i := lt_of_le_of_ne (by linarith [(hp i).2]) (Ne.symm h)
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)
      filter_upwards [ht.eventually (gt_mem_nhds hpos)] with n hn
      exact Or.inr hn.le
  obtain ⟨N, hN⟩ := ((Filter.eventually_all.2 hev).and (eventually_ge_atTop 1)).exists
  refine ⟨N, fun i => 1 - (1 - p i) ^ ((N : ℝ)⁻¹), by omega, ?_, ?_⟩
  · intro i
    have hN0 : N ≠ 0 := by omega
    have hr0 : 0 ≤ 1 - p i := by linarith [(hp i).2]
    have hs1 : (1 - p i) ^ ((N : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one hr0 (by linarith [(hp i).1]) (by positivity)
    refine ⟨by linarith, ?_⟩
    rcases hN.1 i with h | h
    · right
      change 1 - (1 - p i) ^ ((N : ℝ)⁻¹) = 1
      rw [h, Real.zero_rpow (by simpa using hN0)]; norm_num
    · left
      change 1 - (1 - p i) ^ ((N : ℝ)⁻¹) ≤ 1 / 2
      have : (1 / 2 : ℝ) ≤ (1 - p i) ^ ((N : ℝ)⁻¹) := by
        calc (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ N) ^ ((N : ℝ)⁻¹) :=
              (Real.pow_rpow_inv_natCast (by norm_num) hN0).symm
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by positivity)
      linarith
  · intro i
    have hN0 : N ≠ 0 := by omega
    have := Real.rpow_inv_natCast_pow (x := 1 - p i) (by linarith [(hp i).2]) hN0
    simpa using this

/-- The BK inequality for increasing events, for arbitrary open probabilities
`0 ≤ p i ≤ 1`. -/
theorem prob_disjointOcc_le {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prob p (disjointOcc A B) ≤ prob p A * prob p B := by
  obtain ⟨k, q, hk, hq, hqp⟩ := exists_lift hp
  have hq' : ∀ x : ι × Fin k, 0 ≤ q x.1 ∧ (q x.1 ≤ 1 / 2 ∨ q x.1 = 1) := fun x => hq x.1
  have hq1 : ∀ x : ι × Fin k, 0 ≤ q x.1 ∧ q x.1 ≤ 1 := by
    intro x
    refine ⟨(hq x.1).1, ?_⟩
    rcases (hq x.1).2 with h | h
    · linarith
    · exact h.le
  calc prob p (disjointOcc A B)
      = prob (fun x : ι × Fin k => q x.1) (orMap k ⁻¹' disjointOcc A B) :=
        (sum_orMap_preimage k hqp _).symm
    _ ≤ prob (fun x : ι × Fin k => q x.1) (disjointOcc (orMap k ⁻¹' A) (orMap k ⁻¹' B)) :=
        prob_mono hq1 (preimage_disjointOcc_subset k A B)
    _ ≤ prob (fun x : ι × Fin k => q x.1) (orMap k ⁻¹' A) *
        prob (fun x : ι × Fin k => q x.1) (orMap k ⁻¹' B) :=
        prob_disjointOcc_le_of_half hq' (hA.preimage (monotone_orMap k))
          (hB.preimage (monotone_orMap k))
    _ = prob p A * prob p B := by rw [sum_orMap_preimage k hqp, sum_orMap_preimage k hqp]

end AhlbergHoffman.BK
