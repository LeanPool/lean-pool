/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CoupledPairOccupation
public import LeanPool.C187.C187PathJointMeasurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Spatial continuity for the exact continuous trap on each sampled path. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace C187.PassB

variable {L : ℕ}

local notation "Cfg" => KatoConfiguration L
local notation "Path" => BrownianConfigurationPaths L

theorem continuous_coupledConfigBrownian_start_time (ω : Path) :
    Continuous (fun p : Cfg × ℝ => continuousConfigBrownian p.1 p.2.toNNReal ω) := by
  have hp : Continuous (fun p : Cfg × ℝ => continuousConfigBrownian 0 p.2.toNNReal ω) :=
    (continuous_continuousConfigBrownian 0 ω).comp (continuous_real_toNNReal.comp continuous_snd)
  have hq : Continuous (fun p : Cfg × ℝ => p.1 - (0 : Cfg)) := continuous_fst.sub continuous_const
  exact (hp.add hq).congr fun p => (continuousConfigBrownian_start_shift p.1 0 p.2.toNNReal ω).symm

private theorem continuous_Icc_parameter_integral {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {f : Y × ℝ → ℝ} (hf : Continuous f) (T : ℝ) :
    Continuous (fun a : Y => ∫ s in Icc 0 T, f (a, s)) := by
  apply continuous_iff_continuousAt.2
  intro a
  let S := (closedBall a 1) ×ˢ Icc (0 : ℝ) T
  have hS : IsCompact S := (isCompact_closedBall a 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  let ν := volume.restrict (Icc (0 : ℝ) T)
  change Tendsto (fun b => ∫ s, f (b, s) ∂ν) (𝓝 a) (𝓝 (∫ s, f (a, s) ∂ν))
  have hFs (b : Y) : Continuous (fun s : ℝ => f (b, s)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hFb (s : ℝ) : Continuous (fun b : Y => f (b, s)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hMInt : Integrable (fun _ : ℝ => M) ν :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun b => (hFs b).aestronglyMeasurable) ?_ hMInt ?_
  · filter_upwards [ball_mem_nhds a zero_lt_one] with b hb
    apply (ae_restrict_iff' measurableSet_Icc).2
    exact ae_of_all volume fun s hs => hM (b, s) ⟨ball_subset_closedBall hb, hs⟩
  · exact ae_of_all ν fun s => (hFb s).tendsto a

theorem continuous_continuousConfigBrownian_trapAction
    {U : Cfg → ℝ} (hU : Continuous U) (T : ℝ) (ω : Path) :
    Continuous (fun a : Cfg => continuousConfigBrownianAction a T U ω) :=
  continuous_Icc_parameter_integral
    (hU.comp (continuous_coupledConfigBrownian_start_time ω)) T

theorem continuous_continuousConfigBrownian_trap_terminal
    {U F : Cfg → ℝ} (hU : Continuous U) (hF : Continuous F) (T : ℝ) (ω : Path) :
    Continuous (fun a : Cfg => Real.exp (-continuousConfigBrownianAction a T U ω) *
      F (continuousConfigBrownian a T.toNNReal ω)) := by
  have hA := continuous_continuousConfigBrownian_trapAction hU T ω
  have hShift : Continuous (fun a : Cfg => a - (0 : Cfg)) := continuous_id.sub continuous_const
  have hP : Continuous (fun a : Cfg => continuousConfigBrownian a T.toNNReal ω) :=
    (continuous_const.add hShift).congr fun a => (continuousConfigBrownian_start_shift a 0
        T.toNNReal ω).symm
  exact (Real.continuous_exp.comp hA.neg).mul (hF.comp hP)

theorem abs_continuousConfigBrownian_trap_terminal_le
    {U F : Cfg → ℝ} (hU₀ : ∀ x, 0 ≤ U x) {m : ℝ} (hF : ∀ x, |F x| ≤ m)
    (a : Cfg) (T : ℝ) (ω : Path) :
    |Real.exp (-continuousConfigBrownianAction a T U ω) * F (continuousConfigBrownian a
          T.toNNReal ω)| ≤ m := by
  have hA : 0 ≤ continuousConfigBrownianAction a T U ω := integral_nonneg (fun s => hU₀ _)
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      hA))).trans (hF _)

end C187.PassB
