/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call18DominatedLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! # Joint dominated continuity of a real observed coefficient in L² -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C173.Call47

variable {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [MeasurableSpace Y]

/-- Joint continuity of real path or observation representatives on one
common conull set and one integrable squared envelope give joint strong
continuity in (L^2) on the parameter chart. This is convergence in the
full parameter topology; no reduction to separate lines is used. -/
theorem continuousOn_toL2_of_joint_dominated_sq {μ : Measure Y} {s : Set X}
    {f : X → Y → ℝ} (hf : ∀ t, MemLp (f t) 2 μ) {E : Y → ℝ}
    (hE : Integrable E μ)
    (hPoint : ∀ᵐ y ∂μ, ContinuousOn (fun t ↦ f t y) s ∧ ∀ t ∈ s, (f t y) ^ 2 ≤ E y) :
    ContinuousOn (fun t ↦ (hf t).toLp (f t)) s := by
  intro a ha
  change Tendsto (fun t ↦ (hf t).toLp (f t)) (𝓝[s] a) (𝓝 ((hf a).toLp (f a)))
  apply C173.Call18.tendsto_toLp_of_dominated_error (by simp : (2 : ℝ≥0∞) ≠ ∞)
    hf (hf a) (fun y ↦ ENNReal.ofReal (4*E y))
  · have hE₀ : 0 ≤ᵐ[μ] fun y ↦ 4*E y := by
      filter_upwards [hPoint] with y hy
      exact mul_nonneg (by norm_num) ((sq_nonneg _).trans (hy.2 a ha))
    rw [← ofReal_integral_eq_lintegral_ofReal (hE.const_mul 4) hE₀]
    exact ENNReal.ofReal_ne_top
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hPoint] with y hy
    rw [← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs,sq_abs]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hy.2 t ht,hy.2 a ha,sq_nonneg (f t y+f a y)]
  · exact hPoint.mono (fun y hy ↦ hy.1 a ha)

end C173.Call47
