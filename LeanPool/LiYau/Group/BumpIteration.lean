/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.BumpNash

/-! # Uniform L² estimates on the heat of normalized bumps -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [Group X]
  [IsTopologicalGroup X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulLeftInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {t r s c R M N : ℝ} {a b : F} {f g : X → ℝ}
variable [SigmaFinite μ] [μ.IsOpenPosMeasure] [IsIsometricSMul X X]
  {v : Lp ℝ 2 μ} (Z : LeftForm D)
variable [LocallyCompactSpace X] [μ.Regular] (d : h.EnergyDominant)
  (m : h.Intrinsic d) [CompleteSpace X]
open Kernel
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
include Z m hc Dbl

theorem bump_step (B : UnitBump v) (hr : 0 < r) (j : r ≤ R) :
    μ.real (ball 1 (r/(2*c))) * ‖h.heat (r^2) v‖^2 ≤
      2 + (μ.real (ball 1 (r/2/(2*c))) * ‖h.heat ((r/2)^2) v‖^2)/2 := by
  let : μ.IsHaarMeasure := ⟨⟩
  have p := zero_lt_one.trans_le hc
  let s := r/(2*c)
  have hs : 0 < s := by unfold s; positivity
  have k : s ≤ R := (div_le_self hr.le (by linarith : 1 ≤ 2*c)).trans j
  have V : 0 < μ.real (ball 1 s) := ENNReal.toReal_pos (measure_ball_pos μ 1 hs).ne'
    (h.intrinsic_ball_finite d m 1 s).ne
  have q := bump_nash Z d m B (pow_pos hr 2) hs p.le
    (right_control (h.intrinsic_ball_finite d m _ _) Dbl hs k hc)
  have Y : μ.real (ball 1 s) ≤ c * μ.real (ball 1 (s/2)) := by
    have g := Dbl 1 (s/2) (half_pos hs) ((half_le_self hs.le).trans k)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at g
    have L := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (h.intrinsic_ball_finite d m 1 _).ne) g
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal p.le] at L
  have W := h.heat_energy_step v hr
  let A := D.energy (h.heatLift v (r^2)) (h.heatLift v (r^2))
  have W' : s^2*(c*A) ≤ ‖h.heat ((r/2)^2) v‖^2/(2*c) := by
    unfold s A
    field_simp
    rw [div_pow] at W
    exact W
  refine (mul_le_mul_of_nonneg_left q V.le).trans ?_
  rw [mul_add,show r/2/(2*c) = s/2 by unfold s;ring]
  have e : μ.real (ball 1 s) * (2/(μ (ball 1 s)).toReal) = 2 :=
    mul_div_cancel₀ _ V.ne'
  rw [e,add_comm]
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left W' V.le).trans ?_
  refine (mul_le_mul_of_nonneg_right Y (by positivity : 0 ≤ ‖h.heat
    ((r/2)^2) v‖^2/(2*c))).trans_eq ?_
  field_simp

theorem bump_bound (B : UnitBump v) (hr : 0 < r) (j : r ≤ R) :
    μ.real (ball 1 (r/(2*c))) * ‖h.heat (r^2) v‖^2 ≤ 4 := by
  have p := zero_lt_one.trans_le hc
  let A := μ.real (ball 1 R) * ‖v‖^2
  have q (n : ℕ) (s : ℝ) (hs : 0 < s) (k : s ≤ R) :
      μ.real (ball 1 (s/(2*c))) * ‖h.heat (s^2) v‖^2 ≤ 4 + (1/2:ℝ)^n * A := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,one_mul]
      refine le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4))
      exact mul_le_mul (ENNReal.toReal_mono (h.intrinsic_ball_finite d m _ _).ne
        (measure_mono (ball_subset_ball ((div_le_self hs.le (by linarith)).trans k))))
        (pow_le_pow_left₀ (norm_nonneg _) (h.heat_contract _ v) 2)
        (sq_nonneg _) ENNReal.toReal_nonneg
    | succ n ih =>
      refine (bump_step Z d m hc Dbl B hs k).trans ?_
      rw [pow_succ _ n]
      linarith [ih (s/2) (half_pos hs) ((half_le_self hs.le).trans k)]
  have L := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const A).const_add 4
  rw [zero_mul,add_zero] at L
  exact ge_of_tendsto' L fun n => q n r hr j

end
end LiYau.FormData.IsDirichlet
