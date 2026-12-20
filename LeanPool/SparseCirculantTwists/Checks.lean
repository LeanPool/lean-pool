/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Main

/-! # Checks -/

@[expose] public section

noncomputable section
namespace Twist

lemma connected_of_one {n : ℕ} [NeZero n] [NeZero (1 : ZMod n)]
    {T : Finset (ZMod n)} (h : 1 ∈ T) : (circulant T).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, ?_⟩
  have aux (k : ℕ) : (circulant T).Reachable 0 (k : ZMod n) := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      rw [Nat.cast_succ]
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      rw [circulant, SimpleGraph.fromRel_adj]
      exact ⟨by simp, Or.inr (by simpa using h)⟩
  intro v
  simpa using aux v.val

theorem example17 :
    ∃ p : ZMod 17, p ≠ 0 ∧ Stable {1, 2} p := by
  let : NeZero (1 : ZMod 17) := ⟨by decide⟩
  apply exists_stable_twist (by decide) (by decide) (connected_of_one (by simp))
  decide

theorem triangle_unstable : ¬ Stable ({1} : Finset (ZMod 3)) 1 := by
  let x (i : ZMod 3) : ℝ := (if i = 0 then 1 else 0) - (if i = 1 then 1 else 0)
  have hx : x ≠ 0 := by
    intro e
    have := congrFun e 0
    norm_num [x] at this
  have hs : ∑ i, x i = 0 := by simp [x, Finset.sum_sub_distrib]
  have hc : Real.cos (twist (1 : ZMod 3) 1) ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    all_goals
      norm_num [twist, angle, show (1 : ZMod 3).val = 1 by decide]
      linarith [Real.pi_pos]
  intro h
  apply not_le.mpr (h x hx hs)
  unfold form
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  refine Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun v hv => ?_
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rw [SimpleGraph.mem_neighborFinset] at hv
  simp only [circulant, SimpleGraph.fromRel_adj,
    Finset.mem_singleton] at hv
  rw [cos_diff]
  rcases hv.2 with e | e
  · rwa [e]
  · rw [← cos_neg_jump, neg_sub, e]
    exact hc

/-- The powers of two below `2 ^ m`, interpreted as jump residues. -/
def dyadic (m : ℕ) : Finset (ZMod (2 ^ m)) :=
  (Finset.range m).image fun i => ((2 ^ i : ℕ) : ZMod (2 ^ m))

theorem dyadic_card (m : ℕ) : (dyadic m).card = m := by
  unfold dyadic
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  have hlt (k : ℕ) (hk : k ∈ Finset.range m) : 2 ^ k < (2 : ℕ) ^ m :=
    Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hk)
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hlt i hi), ZMod.val_natCast_of_lt (hlt j hj)] at he
  exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he

theorem dyadic_excluded (m : ℕ) (_hm : 1 ≤ m) :
    ¬ 4 ^ (dyadic m).card < (2 : ℕ) ^ m := by
  rw [dyadic_card, not_lt]
  exact Nat.pow_le_pow_left (by decide) m

end Twist
