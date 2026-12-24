/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Nash

/-! # Geometric choice of Nash scales in a sublevel iteration -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
namespace Regularity
open Kernel
variable {c C r M α V Y Z : ℝ}


/-- The decreasing sequence of level thresholds tending to one half. -/
def level (n : ℕ) : ℝ := 1/2 + (1/2)^n/2

/-- The level gap used at the indicated dyadic step. -/
def gap (n : ℕ) : ℝ := (1/2)^n/4

theorem level_gap (n : ℕ) : level n - level (n+1) = gap n := by
  unfold level gap
  rw [pow_succ]
  ring

theorem level_bounds (n : ℕ) : 1/2 < level n ∧ level n ≤ 1 := by
  unfold level
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  linarith [show ((1:ℝ)/2)^n ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]

theorem gap_bounds (n : ℕ) : 0 < gap n ∧ gap n ≤ 1 := by
  rw [← level_gap]
  exact ⟨by rw [level_gap]; unfold gap; positivity,by
    linarith [(level_bounds n).2,(level_bounds (n+1)).1]⟩

/-- The volume-comparison ratio for the oscillation iteration. -/
def ratio (c : ℝ) := 4 * ((1/4 : ℝ)^(-logb 2 c))

/-- The covering coefficient in the local oscillation estimate. -/
def coeff (c α : ℝ) := 32 * c^3 * netCost c (α/16) 1

theorem cost_scale (a : 0 < α) (n : ℕ) :
    2*c^3*netCost c (α*gap n^2) 1 = gap n^2 * (coeff c α * ratio c ^ n) := by
  have E : gap n^2 = (1/4:ℝ)^n/16 := by
    unfold gap
    rw [div_pow,← pow_mul,mul_comm n, pow_mul]
    norm_num
  have L : ((1/4:ℝ)^n)^(-logb 2 c) = ((1/4:ℝ)^(-logb 2 c))^n := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/4),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  unfold coeff ratio netCost
  rw [E,show α*((1/4:ℝ)^n/16) = α/16*(1/4:ℝ)^n by ring,
    Real.mul_rpow (by positivity) (by positivity),L,mul_pow (4:ℝ)]
  have H : ((1/4:ℝ)^n)*4^n = 1 := by rw [← mul_pow];norm_num
  linear_combination -2*c^3*c^1*c*(α/16)^(-logb 2 c)*((1/4:ℝ)^(-logb 2 c))^n*H

theorem reduce_step (hc : 1 ≤ c) (hC : 0 ≤ C) (a : 0 < α) (hr : 0 < r)
    (v : 0 < V) (b : 0 ≤ Y) (n : ℕ) (u : M * r ^ 2 ≤ 1)
    (q : gap n ^ 2 * Z ≤
      2 * (C * (α * gap n ^ 2 * r) ^ 2) * (c ^ 3 * ((((gap n * r)⁻¹) ^ 2 + M) * Y)) +
      (2 * Y * netCost c (α * gap n ^ 2) 1 / V) * (c ^ 3 * Y)) :
    Z ≤ (4 * C * c ^ 3 * α ^ 2 + coeff c α * ratio c ^ n * Y / V) * Y := by
  obtain ⟨p,l⟩ := gap_bounds n
  apply le_of_mul_le_mul_left (q.trans _) (pow_pos p 2)
  have L : ((gap n*r)⁻¹)^2 + M ≤ 2/(gap n*r)^2 := by
    rw [inv_pow,← one_div]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left u (sq_nonneg (gap n)),pow_le_one₀ p.le l (n:=2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right L b) (by positivity : 0 ≤ c^3))
      (by positivity : 0 ≤ 2*(C*(α * gap n ^ 2 * r)^2))) le_rfl).trans_eq ?_
  have E := cost_scale (c:=c) a n
  field_simp
  linear_combination Y^2 * E


theorem scale_choice (hc : 1 ≤ c) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
    ∀ V : ℝ, 0 < V → ∀ Y : ℕ → ℝ, (∀ n, 0 ≤ Y n) → Y 0 ≤ η*V →
      (∀ n, Y (n+1) ≤ (4*C*c^3*α^2 + coeff c α * ratio c ^ n * Y n / V)*Y n) →
      Tendsto Y atTop (𝓝 0) := by
  let T := 2 + ratio c
  have p : 0 < ratio c := by unfold ratio; positivity
  have t : 1 < T := by unfold T; linarith
  let α := 1/(1+8*C*c^3*T)
  have a : 0 < α := by unfold α; positivity
  have b : α ≤ 1 := div_le_self (by norm_num) (le_add_of_nonneg_right (by positivity))
  have L : 4*C*c^3*α^2 ≤ 1/(2*T) := by
    refine (mul_le_mul_of_nonneg_left (show α^2 ≤ α by nlinarith) (by positivity : 0 ≤
      4*C*c^3)).trans ?_
    unfold α
    field_simp
    linarith
  have q : 0 < coeff c α := by unfold coeff netCost; positivity
  let η := 1/(2*T*coeff c α)
  have e : 0 < η := by unfold η; positivity
  refine ⟨η,e,α,a,b,fun V v Y hY y step => ?_⟩
  have g (n : ℕ) : Y n ≤ η*V / T^n := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have i : coeff c α * ratio c ^ n * Y n / V ≤ 1/(2*T) := by
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ih
          (by positivity : 0 ≤ coeff c α * ratio c ^ n)) v.le).trans ?_
        have H := pow_le_pow_left₀ p.le (show ratio c ≤ T by unfold T;linarith) n
        unfold η
        field_simp
        exact H
      refine (step n).trans ((mul_le_mul (add_le_add L i) ih (hY n) (by positivity)).trans_eq ?_)
      rw [pow_succ]
      field_simp
      ring
  exact squeeze_zero hY g (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt t))

end Regularity
end
end LiYau.FormData.IsDirichlet
