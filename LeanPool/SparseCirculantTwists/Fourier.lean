/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Correspondence

/-! The full real spectral criterion for cyclic twists. -/

@[expose] public section

noncomputable section
namespace Twist
variable {n : ℕ} [NeZero n]

/-- Squared length of the two real Fourier coefficients. -/
def powerAt (x : ZMod n → ℝ) (k : ZMod n) : ℝ :=
  (∑ u, x u * Real.cos (twist k u)) ^ 2 +
  (∑ u, x u * Real.sin (twist k u)) ^ 2

private lemma pexpand (x : ZMod n → ℝ) (k : ZMod n) :
    powerAt x k = ∑ u, ∑ v, x u * x v * Real.cos (twist k (u - v)) := by
  unfold powerAt
  rw [sq, sq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← cos_diff, Real.cos_sub]
  ring

theorem sum_powerAt (x : ZMod n → ℝ) :
    ∑ k, powerAt x k = (n : ℝ) * ∑ u, (x u) ^ 2 := by
  simp_rw [pexpand]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single u]
  · simp [twist, angle, ZMod.card, sq]
  · intro v _ hne
    rw [← Finset.mul_sum]
    have he (k : ZMod n) : twist k (u - v) = twist (u - v) k := by simp [twist, mul_comm]
    simp_rw [he]
    rw [sum_cos_twist (sub_ne_zero.mpr (Ne.symm hne)), mul_zero]
  · simp

private lemma shift_c (x : ZMod n → ℝ) (k a : ZMod n) :
    (∑ u, x (u - a) * Real.cos (twist k u)) =
      (∑ u, x u * Real.cos (twist k u)) * Real.cos (twist k a) -
      (∑ u, x u * Real.sin (twist k u)) * Real.sin (twist k a) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun u => ?_
  rw [show (Equiv.subRight a) u = u - a from rfl]
  rw [← cos_diff, ← sin_diff, Real.cos_sub, Real.sin_sub]
  linear_combination - x (u - a) * Real.cos (twist k u) * (Real.sin_sq_add_cos_sq (twist k a))

private lemma shift_s (x : ZMod n → ℝ) (k a : ZMod n) :
    (∑ u, x (u - a) * Real.sin (twist k u)) =
      (∑ u, x u * Real.sin (twist k u)) * Real.cos (twist k a) +
      (∑ u, x u * Real.cos (twist k u)) * Real.sin (twist k a) := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun u => ?_
  rw [show (Equiv.subRight a) u = u - a from rfl]
  rw [← cos_diff, ← sin_diff, Real.cos_sub, Real.sin_sub]
  linear_combination - x (u - a) * Real.sin (twist k u) * (Real.sin_sq_add_cos_sq (twist k a))

private lemma pdiff (x : ZMod n → ℝ) (k a : ZMod n) :
    powerAt (fun u => x u - x (u - a)) k =
      2 * (1 - Real.cos (twist k a)) * powerAt x k := by
  unfold powerAt
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [shift_c, shift_s]
  linear_combination ((∑ u, x u * Real.cos (twist k u)) ^ 2 + (∑ u, x u * Real.sin
    (twist k u)) ^ 2) * Real.sin_sq_add_cos_sq (twist k a)

private lemma sum_jump_form (T : Finset (ZMod n)) (p : ZMod n) (x : ZMod n → ℝ) :
    2 * form (circulant T) (twist p) x =
      ∑ a ∈ (circulant T).neighborFinset 0,
         Real.cos (twist p a) * ∑ u, (x u - x (u - a)) ^ 2 := by
  unfold form
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (circulant T).neighborFinset 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_bij (fun v _ => u - v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    simp only [circulant, SimpleGraph.fromRel_adj] at hv
    rw [mem_jumps, neg_sub]
    exact ⟨sub_ne_zero.mpr hv.1, hv.2.symm⟩
  · intro v _ w _ h
    exact sub_right_inj.mp h
  · intro a ha
    rw [mem_jumps] at ha
    refine ⟨u - a, ?_, sub_sub_cancel u a⟩
    rw [SimpleGraph.mem_neighborFinset, circulant, SimpleGraph.fromRel_adj,
      sub_sub_cancel, sub_right_comm, sub_self, zero_sub]
    exact ⟨fun e => ha.1 (by simpa using congrArg (fun z => u - z) e.symm), ha.2.symm⟩
  · intro v _
    rw [sub_sub_cancel, cos_diff]

/-- Energy identity for an arbitrary real perturbation. -/
theorem form_spectral (T : Finset (ZMod n)) (p : ZMod n) (x : ZMod n → ℝ) :
    (n : ℝ) * form (circulant T) (twist p) x = ∑ k, modeSum T p k * powerAt x k := by
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [mul_left_comm, sum_jump_form, Finset.mul_sum]
  unfold modeSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, ← sum_powerAt (fun u => x u - x (u - a)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pdiff]
  ring

/-- Strict mode positivity is sufficient as well as necessary. -/
theorem stable_iff_modes {T : Finset (ZMod n)} {p : ZMod n} :
    Stable T p ↔ ∀ k : ZMod n, k ≠ 0 → 0 < modeSum T p k := by
  constructor
  · intro hs k hk
    have h := stable_jacobianMode_neg hs hk
    rwa [jacobianMode_eq, neg_neg_iff_pos] at h
  intro h x hx hz
  have hp (k : ZMod n) : 0 ≤ powerAt x k := by unfold powerAt; positivity
  have h0 : powerAt x 0 = 0 := by simp [powerAt, twist, angle, hz]
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hs : 0 < ∑ k, powerAt x k := by
    rw [sum_powerAt]
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    exact mul_pos hn (Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨u, Finset.mem_univ _, sq_pos_of_ne_zero hu⟩)
  obtain ⟨k, hpk⟩ : ∃ i, 0 < powerAt x i := by
    by_contra! hn'
    exact (not_le.mpr hs) (Finset.sum_nonpos fun i _ => hn' i)
  have hk := Finset.mem_univ k
  have hk0 : k ≠ 0 := fun e => (by rw [e, h0] at hpk; exact lt_irrefl _ hpk)
  apply pos_of_mul_pos_right _ hn.le
  rw [form_spectral]
  refine Finset.sum_pos' (fun i _ => ?_) ⟨k, hk, mul_pos (h k hk0) hpk⟩
  by_cases hi : i = 0
  · simp [hi, h0]
  exact mul_nonneg (h i hi).le (hp i)

end Twist
