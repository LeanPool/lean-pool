/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Power
public import LeanPool.LiYau.Form.EntropyRate

/-! # Polynomial growth forces unimodularity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsHaarMeasure]
  [IsIsometricSMul X X] [ProperSpace X]

namespace PolynomialGrowth

omit [IsTopologicalGroup X] [BorelSpace X] [IsIsometricSMul X X] in
theorem power_bound (p : PolynomialGrowth μ 1) (a : ℝ) (ha : 0 < a) {r : ℝ}
    (b : ∀ n : ℕ, 1 ≤ n → r ^ n * μ.real (ball (1:X) 1) ≤
      μ.real (ball 1 (n*a))) : r ≤ 1 := by
  by_contra! h
  obtain ⟨C,d,hC,hd,H⟩ := p
  obtain ⟨k,hk⟩ := exists_nat_gt d
  have v : 0 < μ.real (ball (1:X) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 1 one_pos).ne' measure_ball_lt_top.ne
  have l := (tendsto_pow_const_div_const_pow_of_one_lt k h).const_mul (C*a^k)
  rw [mul_zero] at l
  obtain ⟨n,i,j,m⟩ := ((l.eventually (gt_mem_nhds v)).and
    ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/a))))).exists
  have u := (div_le_iff₀ ha).mp m
  have z := (b n j).trans ((H _ u).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le u hk.le) hC.le))
  rw [Real.rpow_natCast,mul_pow] at z
  exact i.not_ge (by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    convert z using 1 <;> ring)

theorem modular_le (p : PolynomialGrowth μ 1) (g : X) :
    Measure.modularCharacter g ≤ 1 := by
  have d : ∀ n : ℕ, dist (g^n) 1 ≤ n * dist g 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine (dist_triangle _ (g^n) _).trans ?_
      rw [pow_succ,show dist (g^n*g) (g^n) = dist g 1 by
        simpa using dist_mul_left (g^n) g 1,Nat.cast_succ]
      linarith
  change (Measure.modularCharacter g : ℝ) ≤ 1
  apply p.power_bound (dist g 1 + 1) (by positivity)
  intro n hn
  have s : (· * g^n) ⁻¹' ball (1:X) 1 ⊆ ball 1 (n*(dist g 1 + 1)) := by
    intro x hx
    change dist (x*g^n) 1 < 1 at hx
    change dist x 1 < (n:ℝ)*(dist g 1 + 1)
    refine (dist_triangle x (x*g^n) 1).trans_lt ?_
    have a : dist x (x*g^n) = dist (g^n) 1 := by
      simpa [dist_comm] using dist_mul_left x (g^n) 1
    rw [a]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [d n]
  have z := measureReal_mono (μ:=μ) s measure_ball_lt_top.ne
  rw [Measure.real_def,← Measure.map_apply (measurable_mul_const _) measurableSet_ball,
    Measure.map_right_mul_eq_modularCharacterFun_smul,smul_apply] at z
  change ((Measure.modularCharacter (g^n) : ENNReal) * μ (ball (1:X) 1)).toReal ≤ _ at z
  simpa [ENNReal.toReal_mul,Measure.real_def] using z

theorem unimodular (p : PolynomialGrowth μ 1) : μ.IsMulRightInvariant := by
  constructor
  intro g
  have l := mul_le_mul' (p.modular_le g⁻¹) (le_refl (Measure.modularCharacter g))
  rw [← map_mul,inv_mul_cancel,map_one,one_mul] at l
  have e : Measure.modularCharacterFun g = 1 := le_antisymm (p.modular_le g) l
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul,e,one_smul]

end PolynomialGrowth
end
end LiYau.FormData.IsDirichlet
