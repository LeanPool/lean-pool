/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.CubeFixed

/-! Simultaneous control of a continuous family of tests. Each test is
evaluated with the same weights that enter the average bound. -/

@[expose] public noncomputable section
namespace BGT.Cube
open Finset Walks

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The mass of the coordinate weights before normalization. -/
def totalWeight (x : Box ι) := 1 + ∑ i, x.val i
/-- The normalized mass of coordinate `i`, including the uniform contribution. -/
def weight (x : Box ι) (i : ι) : ℝ := ((Fintype.card ι : ℝ)⁻¹ + x.val i) / totalWeight x

omit [Nonempty ι] in
theorem total_pos (x : Box ι) : 0 < totalWeight x :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => (coord x i).1)

theorem weight_pos (x : Box ι) (i : ι) : 0 < weight x i :=
  div_pos (add_pos_of_pos_of_nonneg (by positivity) (coord x i).1) (total_pos _)

theorem weight_sum (x : Box ι) : ∑ i, weight x i = 1 := by
  have p := total_pos x
  simp only [weight, ← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]
  exact div_self p.ne'

/-- The probability law on coordinates used to average a function at a point of the cube. -/
def vote (x : Box ι) : Law ι where
  dom := univ
  avg f := ∑ i, weight x i * f i
  const c := by rw [← sum_mul, weight_sum, one_mul]
  add f g := by simp only [mul_add, sum_add_distrib]
  mul c f := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  mono h := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (weight_pos _ _).le
  strict h p := by
    obtain ⟨i, hi, e⟩ := p
    exact sum_pos' (fun j hj => mul_nonneg (weight_pos _ _).le (h j hj))
      ⟨i, hi, mul_pos (weight_pos _ _) e⟩

omit [Nonempty ι] in
theorem weight_cont (i : ι) : Continuous (fun x : Box ι => weight x i) := by
  unfold weight
  apply Continuous.div
  · exact continuous_const.add ((continuous_apply i).comp continuous_subtype_val)
  · unfold totalWeight
    fun_prop
  exact fun x => (total_pos x).ne'

theorem vote_cont (f : Box ι → ι → ℝ) (c : ∀ i, Continuous fun x => f x i) :
    Continuous (fun x => (vote x).avg (f x)) := by
  change Continuous fun x => ∑ i, weight x i * f x i
  have := weight_cont (ι := ι)
  fun_prop

/-- The averaged estimate is for every choice of weights, with the
test values allowed to depend continuously on these weights. -/
theorem balance (f : Box ι → ι → ℝ) (c : ∀ i, Continuous fun x => f x i)
    (nn : ∀ x i, 0 ≤ f x i) {C : ℝ} (cp : 0 < C) (avg : ∀ x, (vote x).avg (f x) ≤ C) :
    ∃ x : Box ι, ∀ i, f x i ≤ 3 * C + 1 := by
  let F : Box ι → ι → ℝ := fun x i => min 1 (max 0 (f x i - 3 * C))
  have ct : Continuous F := continuous_pi fun i =>
    continuous_const.min (continuous_const.max ((c i).sub continuous_const))
  have inF (x : Box ι) : F x ∈ Set.Icc (0 : ι → ℝ) 1 :=
    ⟨fun _ => le_min zero_le_one (le_max_left _ _), fun _ => min_le_left _ _⟩
  obtain ⟨x, fix⟩ := fixed F ct inF
  refine ⟨x, fun i => ?_⟩
  by_contra! h
  have xi : x.val i = 1 := (congrFun fix i).symm.trans (min_eq_left
    (le_trans (by linarith : 1 ≤ f x i - 3 * C) (le_max_right _ _)))
  have big : 1 ≤ ∑ j, x.val j :=
    xi.ge.trans (single_le_sum (f := x.val) (fun j _ => (coord x j).1) (mem_univ i))
  have bound (j : ι) : 3 * C * x.val j ≤ ((Fintype.card ι : ℝ)⁻¹ + x.val j) * f x j := by
    have e : 3 * C * x.val j ≤ x.val j * f x j := by
      by_cases a : 3 * C ≤ f x j
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left a (coord x j).1
      have z : x.val j = 0 := (congrFun fix j).symm.trans
        (by simp [F, max_eq_left (sub_nonpos.mpr (le_of_not_ge a))])
      rw [z, mul_zero, zero_mul]
    exact e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (nn _ _))
  have lim := sum_le_sum (s := univ) (fun j _ => bound j)
  rw [← mul_sum] at lim
  have e : (vote x).avg (f x) =
      (∑ j, ((Fintype.card ι : ℝ)⁻¹ + x.val j) * f x j) / totalWeight x := by
    simp only [vote, weight, div_mul_eq_mul_div, sum_div]
  have z := avg x
  rw [e, div_le_iff₀ (total_pos x), totalWeight] at z
  nlinarith only [cp, big, lim, z]

end BGT.Cube
