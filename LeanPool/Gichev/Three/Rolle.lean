/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Legendre

/-!
# Counting Legendre roots by Rolle's theorem
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

open Finset
lemma weighted_roots (d m : ℕ) :
    ∃ s : Finset ℝ, s.card = d ∧ ∀ x ∈ s, x ∈ Set.Ioo (-1 : ℝ) 1 ∧
       (raw d m).eval x = 0 := by
  induction d generalizing m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ d ih =>
    obtain ⟨s, hs, H⟩ := ih (m + 1)
    let T := insert (1 : ℝ) s
    let P := v ^ (m + 1) * raw d (m + 1)
    have hT (z : ℝ) (hz : z ∈ T) : -1 < z ∧ z ≤ 1 ∧ P.eval z = 0 := by
      rcases mem_insert.mp hz with rfl|hz
      · norm_num [P, v, zero_pow]
      exact ⟨(H z hz).1.1, (H z hz).1.2.le,
        by rw [show P = _ * _ from rfl, eval_mul, (H z hz).2, mul_zero]⟩
    have find (z : ℝ) (hz : z ∈ T) :
        ∃ x : ℝ, (x ∈ Set.Ioo (-1 : ℝ) 1 ∧ (raw (d + 1) m).eval x = 0) ∧ x < z ∧
          ∀ y ∈ T, y < z → y < x := by
      let S := (insert (-1 : ℝ) T).filter (· < z)
      have hs0 : -1 ∈ S := mem_filter.mpr ⟨mem_insert_self _ _, (hT z hz).1⟩
      let a := S.max' ⟨_, hs0⟩
      have ha := mem_filter.mp (S.max'_mem ⟨_, hs0⟩)
      have hp : P.eval a = 0 := by
        rcases mem_insert.mp ha.1 with h|h
        · change a = -1 at h
          rw [h];norm_num [P, v, zero_pow]
        exact (hT a h).2.2
      have lt : a < z := ha.2
      obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero (f:=fun r => P.eval r) lt
        (continuous_iff_continuousAt.mpr fun r => (P.hasDerivAt r).continuousAt).continuousOn
        (hp.trans (hT z hz).2.2.symm)
      have h1 := lt_of_le_of_lt (S.le_max' _ hs0) hx.1
      have h2 := hx.2.trans_le (hT z hz).2.1
      rw [(P.hasDerivAt x).deriv, show P = v ^ (m + 1) * raw d (m + 1) from rfl,
        step_weight, eval_mul, eval_pow] at hx0
      have hv : v.eval x ≠ 0 := by
        simp only [v, eval_sub, eval_pow, eval_X, eval_one];nlinarith
      refine ⟨x, ⟨⟨h1, h2⟩, (mul_eq_zero.mp hx0).resolve_left (pow_ne_zero m hv)⟩,
        hx.2, fun y hy hyz => lt_of_le_of_lt ?_ hx.1⟩
      exact S.le_max' y (mem_filter.mpr ⟨mem_insert_of_mem hy, hyz⟩)
    choose! f hf using find
    refine ⟨T.image f, ?_, ?_⟩
    · have inj : Set.InjOn f T := by
        intro a ha b hb H
        rcases lt_trichotomy a b with h|h|h
        · exact absurd H (ne_of_lt ((hf a ha).2.1.trans ((hf b hb).2.2 a ha h)))
        · exact h
        exact absurd H.symm (ne_of_lt ((hf b hb).2.1.trans ((hf a ha).2.2 b hb h)))
      have n1 : 1 ∉ s := fun h => (lt_irrefl _ (H 1 h).1.2)
      rw [card_image_of_injOn inj, show T = insert 1 s from rfl, card_insert_of_notMem n1, hs]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact (hf z hz).1

lemma legendre_roots (n : ℕ) :
    ∃ s : Finset ℝ, s.card = n ∧ (∀ t ∈ s, t ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ t, t ∈ s ↔ (L n).eval t = 0 := by
  obtain ⟨s, hs, H⟩ := weighted_roots n 0
  have hn : L n ≠ 0 := by
    intro h; exact base_endpoint n 0 (by change (L n).eval 1 = 0;rw [h, eval_zero])
  have sub : s ⊆ (L n).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots hn]
    simp [IsRoot, L, base, (H t ht).2]
  have eq := Finset.eq_of_subset_of_card_le sub (by
    apply le_trans (Multiset.toFinset_card_le _)
    apply le_trans (card_roots' _)
    rw [hs, L, base_degree])
  exact ⟨s, hs, fun t ht => (H t ht).1, fun t => by
    rw [eq, Multiset.mem_toFinset, mem_roots hn];rfl⟩
end SplitRoots
