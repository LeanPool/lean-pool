/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Dyadic

/-! # Minimum -/

@[expose] public section

noncomputable section
namespace Twist

variable {n : ℕ} [NeZero n]

/-- Real part of character orthogonality by reflecting the summation index. -/
theorem sum_cos_twist {p : ZMod n} (hp : p ≠ 0) :
    ∑ u, Real.cos (twist p u) = 0 := by
  have hz : twist p 0 = 0 := (nonzero_twist hp).2.2
  have hsin : ∑ u, Real.sin (twist p u) = 0 := by
    have he : ∑ u, Real.sin (twist p u) = -∑ u, Real.sin (twist p u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' Neg.neg Neg.neg (by simp) (by simp)
        (fun u _ => neg_neg u) (fun u _ => neg_neg u) ?_
      intro u _
      rw [← zero_sub u, ← sin_diff, hz, zero_sub, Real.sin_neg, neg_neg]
    linarith
  have he : ∑ u, Real.cos (twist p u) =
      ∑ u, Real.cos (twist p 1 - twist p u) := by
    let r := fun u : ZMod n => 1 - u
    have hr (u) : r (r u) = u := sub_sub_cancel _ _
    refine Finset.sum_nbij' r r (by simp) (by simp) (fun u _ => hr u)
      (fun u _ => hr u) ?_
    intro u _
    rw [cos_diff, show 1 - r u = u from hr u]
  simp_rw [Real.cos_sub] at he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsin, mul_zero, add_zero] at he
  have hne : 1 - Real.cos (twist p 1) ≠ 0 := by
    obtain ⟨h₁, h₂, _⟩ := nonzero_twist hp
    have hs := Real.sin_pos_of_pos_of_lt_pi (x := twist p 1 / 2) (by linarith) (by linarith)
    have h := Real.cos_two_mul (twist p 1 / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact ne_of_gt (by nlinarith [Real.sin_sq_add_cos_sq (twist p 1 / 2)])
  exact (mul_eq_zero.mp (show (1 - Real.cos (twist p 1)) * (∑ u, Real.cos (twist p u)) = 0 by
    rw [sub_mul, one_mul, sub_eq_zero]; exact he)).resolve_left hne

theorem complete_mode_negative {p : ZMod n} (hp : p ≠ 0) :
    modeSum Finset.univ p p < 0 := by
  have hN : (circulant (Finset.univ : Finset (ZMod n))).neighborFinset 0 =
      Finset.univ.erase 0 := by ext a; rw [mem_jumps]; simp
  unfold modeSum
  rw [hN]
  have hz := Finset.sum_erase_add (s := Finset.univ)
    (fun a => Real.cos (twist p a) * (1 - Real.cos (twist p a))) (Finset.mem_univ (0 : ZMod n))
  simp only [(nonzero_twist hp).2.2, Real.cos_zero, sub_self, mul_zero, add_zero] at hz
  rw [hz]
  simp_rw [mul_sub, mul_one, ← sq]
  rw [Finset.sum_sub_distrib, sum_cos_twist hp, sub_neg]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, by simp [twist, angle]⟩

/-- The complete circulant has a negative mode at every nonzero twist. -/
theorem noStableDegrees_nonempty (n : ℕ) [NeZero n] : (noStableDegrees n).Nonempty := by
  have hc : (circulant (Finset.univ : Finset (ZMod n))).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨0, fun w => ?_⟩
    by_cases h : 0 = w
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      exact ⟨h, Or.inr (Finset.mem_univ _)⟩
  refine ⟨_, Finset.univ, hc, rfl, ?_⟩
  intro p hp hs
  obtain ⟨x, hx, hz, hneg⟩ := negative_direction_of_mode (complete_mode_negative hp)
  exact (not_lt_of_ge hneg.le) (hs x hx hz)

theorem minNoStableDegree_spec (n : ℕ) [NeZero n] :
    minNoStableDegree n ∈ noStableDegrees n ∧
    ⌈Real.logb 2 (n : ℝ)⌉₊ ≤ minNoStableDegree n :=
  ⟨Nat.sInf_mem (noStableDegrees_nonempty n), lower_minNoStableDegree (noStableDegrees_nonempty n)⟩

end Twist
