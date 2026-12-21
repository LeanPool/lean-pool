/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Tactic.Push

/-! Sparse close-pair reduction by successive removal of finite closed balls. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open Set
open scoped NNReal

/-- A sequence starting at one or more points and ending at most at the
budget must have a step whose growth factor does not exceed the budget factor. -/
private theorem exists_sparse_growth_step (b : ℕ → ℕ) (a k : ℕ)
    (hk : 0 < k) (hzero : 1 ≤ b 0) (hbound : b k ≤ a ^ k) :
    ∃ j < k, b (j + 1) ≤ a * b j := by
  by_contra h
  push Not at h
  have hgrow : ∀ n, n ≤ k → a ^ n ≤ b n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using fun _ : 0 ≤ k => hzero
    | succ n ih =>
        intro hn
        rw [pow_succ']
        exact (Nat.mul_le_mul_left a (ih (Nat.le_of_succ_le hn))).trans
          (h n (Nat.lt_of_succ_le hn)).le
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hstep := h n (Nat.lt_succ_self n)
  rw [pow_succ'] at hbound
  exact hstep.not_ge (hbound.trans (Nat.mul_le_mul_left a (hgrow n (Nat.le_succ n))))

/-- Sparse pairs with a common center for each pair at distance at most c. -/
theorem exists_sparse_fieldPairs {K : Type*} [MetricSpace K] (v : Finset K)
    (c : ℝ) (hc : 0 < c) (a k : ℕ) (_ha : 1 ≤ a) (hk : 0 < k)
    (hv : v.card ≤ a ^ k) :
    ∃ U : Finset (K × K), U.card ≤ a * v.card ∧
      (∀ e ∈ U, e.1 ∈ v ∧ e.2 ∈ v ∧ dist e.1 e.2 ≤ c * k) ∧
      ∀ x ∈ v, ∀ y ∈ v, dist x y ≤ c → ∃ z, (z, x) ∈ U ∧ (z, y) ∈ U := by
  classical
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    by_cases hne : v.Nonempty
    · obtain ⟨z, hz⟩ := hne
      let ball (j : ℕ) := v.filter (fun x => dist z x ≤ c * j)
      have hball_sub (j : ℕ) : ball j ⊆ v := Finset.filter_subset _ _
      have hzball (j : ℕ) : z ∈ ball j :=
        Finset.mem_filter.mpr ⟨hz, by rw [dist_self]; exact mul_nonneg hc.le (Nat.cast_nonneg j)⟩
      obtain ⟨j, hj, hjgrow⟩ := exists_sparse_growth_step (fun j => (ball j).card) a k hk
        (Finset.card_pos.mpr ⟨z, hzball 0⟩)
        ((Finset.card_le_card (hball_sub k)).trans hv)
      let rest := v \ ball j
      have hrest_sub : rest ⊆ v := Finset.sdiff_subset
      have hzrest : z ∉ rest := fun h => (Finset.mem_sdiff.mp h).2 (hzball j)
      have hrest_lt : rest ⊂ v :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hrest_sub, fun h => hzrest (h ▸ hz)⟩
      obtain ⟨V, hVcard, hVedge, hVpair⟩ :=
        ih rest hrest_lt ((Finset.card_le_card hrest_sub).trans hv)
      let star := (ball (j + 1)).image (fun x => (z, x))
      refine ⟨star ∪ V, ?_, ?_, ?_⟩
      · have hstarcard : star.card ≤ a * (ball j).card := Finset.card_image_le.trans hjgrow
        have hpartition : (ball j).card + rest.card = v.card := by
          change (ball j).card + (v \ ball j).card = v.card
          rw [Finset.card_sdiff_of_subset (hball_sub j),
            Nat.add_sub_of_le (Finset.card_le_card (hball_sub j))]
        calc
          _ ≤ star.card + V.card := Finset.card_union_le _ _
          _ ≤ a * (ball j).card + a * rest.card := Nat.add_le_add hstarcard hVcard
          _ = a * v.card := by rw [← Nat.mul_add, hpartition]
      · intro e he
        rcases Finset.mem_union.mp he with he | he
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
          refine ⟨hz, hball_sub _ hx, (Finset.mem_filter.mp hx).2.trans ?_⟩
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hc.le
        · obtain ⟨he₁, he₂, hdist⟩ := hVedge e he
          exact ⟨hrest_sub he₁, hrest_sub he₂, hdist⟩
      · have hstar_pair (x y : K) (hx : x ∈ ball j) (hy : y ∈ v)
            (hxy : dist x y ≤ c) : (z, x) ∈ star ∪ V ∧ (z, y) ∈ star ∪ V := by
          have hzx : dist z x ≤ c * j := (Finset.mem_filter.mp hx).2
          have hzy : dist z y ≤ c * (j + 1 : ℕ) := calc
            _ ≤ dist z x + dist x y := dist_triangle _ _ _
            _ ≤ c * j + c := add_le_add hzx hxy
            _ = _ := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
          have hx' : x ∈ ball (j + 1) :=
            Finset.mem_filter.mpr ⟨hball_sub _ hx, hzx.trans (by
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
              exact le_add_of_nonneg_right hc.le)⟩
          have hy' : y ∈ ball (j + 1) := Finset.mem_filter.mpr ⟨hy, hzy⟩
          exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx'),
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy')⟩
        intro x hx y hy hxy
        by_cases hxj : x ∈ ball j
        · exact ⟨z, hstar_pair x y hxj hy hxy⟩
        by_cases hyj : y ∈ ball j
        · exact ⟨z, (hstar_pair y x hyj hx (dist_comm x y ▸ hxy)).symm⟩
        obtain ⟨w, hwx, hwy⟩ :=
          hVpair x (Finset.mem_sdiff.mpr ⟨hx, hxj⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyj⟩) hxy
        exact ⟨w, Finset.mem_union_right _ hwx, Finset.mem_union_right _ hwy⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, Nat.zero_le _, fun e he => (Finset.notMem_empty e he).elim,
        fun x hx => (Finset.notMem_empty x hx).elim⟩

end KPZDirectedLandscape.FieldProbability
