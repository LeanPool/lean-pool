/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Stability
public import LeanPool.SparseCirculantTwists.Degree

/-! # Main -/

@[expose] public section

noncomputable section
namespace Twist
variable {n : ℕ} [NeZero n] {T : Finset (ZMod n)}

lemma mem_jumps {a : ZMod n} :
    a ∈ (circulant T).neighborFinset 0 ↔ a ≠ 0 ∧ (-a ∈ T ∨ a ∈ T) := by
  rw [SimpleGraph.mem_neighborFinset]
  simp only [circulant, SimpleGraph.fromRel_adj,
    zero_sub, sub_zero, ne_comm (a := (0 : ZMod n))]

lemma degree_eq_zero_vertex (T : Finset (ZMod n)) (u : ZMod n) :
    (circulant T).degree u = (circulant T).degree 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ => v - u) ?_ ?_ ?_
  · intro v hv
    rw [mem_jumps, neg_sub]
    rw [SimpleGraph.mem_neighborFinset, circulant, SimpleGraph.fromRel_adj] at hv
    exact ⟨sub_ne_zero.mpr hv.1.symm, hv.2⟩
  · intro v _ w _ e
    exact sub_left_inj.mp e
  · intro a ha
    rw [mem_jumps] at ha
    refine ⟨a + u, ?_, add_sub_cancel_right _ _⟩
    rw [SimpleGraph.mem_neighborFinset, circulant, SimpleGraph.fromRel_adj,
      add_sub_cancel_right, show u - (a + u) = -a by abel]
    exact ⟨fun e => ha.1 (by simpa using congrArg (fun z => z - u) e.symm), ha.2⟩

lemma degree_bound (T : Finset (ZMod n)) :
    (circulant T).degree 0 ≤ 2 * T.card := by
  have hs : (circulant T).neighborFinset 0 ⊆ T ∪ T.image Neg.neg := by
    intro a ha
    rw [mem_jumps] at ha
    apply Finset.mem_union.mpr
    exact ha.2.symm.imp_right fun h => Finset.mem_image.mpr ⟨-a, h, neg_neg a⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, two_mul]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

/-- A bit per distinct neighbor suffices, including the possible antipodal jump. -/
theorem positive_twist (T : Finset (ZMod n)) (h : 2 ^ (circulant T).degree 0 < n) :
    ∃ p : ZMod n, p ≠ 0 ∧ ∀ u v, (circulant T).Adj u v →
      0 < Real.cos (twist p u - twist p v) := by
  have hs : ∀ a ∈ (circulant T).neighborFinset 0, -a ∈ (circulant T).neighborFinset 0 := by
    intro a ha
    rw [mem_jumps] at ha ⊢
    rw [neg_neg, neg_ne_zero]
    exact ⟨ha.1, ha.2.symm⟩
  obtain ⟨j, k, hjk, he⟩ := binary_collision _ hs h
  refine ⟨j - k, sub_ne_zero.mpr hjk, ?_⟩
  intro u v huv
  rw [cos_diff]
  have ha : u - v ∈ (circulant T).neighborFinset 0 := by
    rw [mem_jumps, neg_sub]
    exact ⟨sub_ne_zero.mpr huv.1, huv.2.symm⟩
  rcases he (u - v) ha with h₁ | h₂
  · exact cos_pos_of_box h₁
  · rw [← cos_neg_jump]
    exact cos_pos_of_box h₂

theorem exists_stable_of_degree (hc : (circulant T).Connected)
    (h : 2 ^ (circulant T).degree 0 < n) :
    ∃ p : ZMod n, p ≠ 0 ∧ Stable T p := by
  obtain ⟨p, hp, hw⟩ := positive_twist T h
  exact ⟨p, hp, stable_of_positive hc hw⟩

theorem exists_stable_twist (_hn : 2 ≤ n) (_h0 : 0 ∉ T)
    (hc : (circulant T).Connected) (h : 4 ^ T.card < n) :
    ∃ p : ZMod n, p ≠ 0 ∧ Stable T p := by
  apply exists_stable_of_degree hc
  calc
    _ ≤ (2 : ℕ) ^ (2 * T.card) := Nat.pow_le_pow_right (by decide) (degree_bound T)
    _ = 4 ^ T.card := by rw [pow_mul]; rfl
    _ < _ := h

theorem exists_stable_log (hc : (circulant T).Connected)
    (h : ((circulant T).degree 0 : ℝ) < Real.logb 2 n) :
    ∃ p : ZMod n, p ≠ 0 ∧ Stable T p :=
  exists_stable_of_degree hc (pow_two_lt_of_lt_logb h)

theorem degree_corollary (hc : (circulant T).Connected)
    (h : ((circulant T).degree 0 : ℝ) < Real.logb 2 n - 1) :
    ∃ p : ZMod n, p ≠ 0 ∧ Stable T p :=
  exists_stable_of_degree hc (pow_two_lt_of_lt_logb_sub_one h)

end Twist
