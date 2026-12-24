/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.GeometricLaw
public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HeatKernel
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal

/-! Geometric kernels at rounded, centered coordinates. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The centered geometric-walk transition mass embedded as a cell density. -/
noncomputable def centeredGeometricCell (ε : TASEP.Positive) (n : ℕ) (u v : ℝ) : ℝ :=
  (Real.sqrt ε.val)⁻¹ *
    TASEP.qPower n (-⌊u / Real.sqrt ε.val⌋) (-⌊v / Real.sqrt ε.val⌋ - 2 * (n : ℤ))

theorem heatLocal_mesh_tendsto :
    Tendsto (fun ε : TASEP.Positive => ε.val) positiveAtZero (𝓝 (0 : ℝ)) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

theorem heatLocal_scaled_floor_bounds {d : ℝ} (hd : 0 < d) (u : ℝ) :
    u - d < d * (⌊u / d⌋ : ℝ) ∧ d * (⌊u / d⌋ : ℝ) ≤ u := by
  have hlo := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (u / d))
  have hhi := (le_div_iff₀ hd).mp (Int.floor_le (u / d))
  rw [mul_comm d]
  constructor
  · linarith only [hlo]
  · exact hhi

theorem heatLocal_scaled_floor_tendsto {α : Type*} {F : Filter α} {d u : α → ℝ} {v : ℝ}
    (hd : ∀ i, 0 < d i) (hd₀ : Tendsto d F (𝓝 0)) (hu : Tendsto u F (𝓝 v)) :
    Tendsto (fun i => d i * (⌊u i / d i⌋ : ℝ)) F (𝓝 v) := by
  have hlo := hu.sub hd₀
  rw [sub_zero] at hlo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hu
    (fun i => (heatLocal_scaled_floor_bounds (hd i) (u i)).1.le)
    (fun i => (heatLocal_scaled_floor_bounds (hd i) (u i)).2)

theorem heatLocal_qPower_binomial (a b : ℕ) (ha : 0 < a) (p q : ℤ)
    (hgap : p - q = (a : ℤ) + (b : ℤ)) :
    TASEP.qPower a p q = (2 : ℝ) ^ (-((a + b : ℕ) : ℤ)) *
      (((a + b - 1).choose (a - 1) : ℕ) : ℝ) := by
  have hle : (a : ℤ) ≤ p - q := by omega
  have hgap' : q - p = -((a + b : ℕ) : ℤ) := by omega
  have hgap₁ : p - q - 1 = ((a + b - 1 : ℕ) : ℤ) := by omega
  simp only [TASEP.qPower, ha.ne', hle, ite_false, ite_true, hgap', hgap₁, TASEP.polyChoose_natCast]

/-- A positive scaled limit forces the number of steps to diverge. -/
theorem heatLocal_length_tendsto {α : Type*} {F : Filter α} {d : α → ℝ} {a : α → ℕ}
    (hd : ∀ i, 0 ≤ d i) (hd₀ : Tendsto d F (𝓝 0)) {t : ℝ} (ht : 0 < t)
    (ha : Tendsto (fun i => d i * (a i : ℝ)) F (𝓝 t)) :
    Tendsto a F atTop := by
  refine tendsto_atTop.2 fun N => ?_
  have hN : 0 < (N : ℝ) + 1 := by positivity
  filter_upwards [hd₀.eventually_lt_const
    (show 0 < t / 2 / ((N : ℝ) + 1) by positivity),
    ha.eventually_const_lt (half_lt_self ht)] with i hi hai
  by_contra! h
  have hc : (a i : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.le
  have hsmall : d i * ((N : ℝ) + 1) < t / 2 := (lt_div_iff₀ hN).mp hi
  have hle : d i * (a i : ℝ) ≤ d i * ((N : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (hc.trans (by linarith)) (hd i)
  exact (not_lt_of_ge (hle.trans hsmall.le)) hai

end KPZDirectedLandscape.KPZFixedPoint
