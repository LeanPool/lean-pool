/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import LeanPool.LiYau.Form.Weak
public import LeanPool.LiYau.HilbertUltra

/-! # Lower semicontinuity and contraction for graph form domains -/

@[expose] public section

open Filter MeasureTheory Topology

namespace LiYau.FormData

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (D : FormData μ F)

/-- A convergent sequence of values with bounded energies has a representative at the limit
with energy bounded by the limit of the energy bounds. -/
theorem lower_of_graph_norm
    (graphNorm : ∀ a : F, ‖a‖ ^ 2 = ‖D.j a‖ ^ 2 + D.energy a a)
    {u : ℕ → F} {v : Lp ℝ 2 μ} {bound : ℕ → ℝ} {limit : ℝ}
    (hvalue : Tendsto (fun n => D.j (u n)) atTop (𝓝 v))
    (hbound : ∀ n, D.energy (u n) (u n) ≤ bound n)
    (hlimit : Tendsto bound atTop (𝓝 limit)) :
    ∃ a : F, D.j a = v ∧ D.energy a a ≤ limit := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hfilter : U.toFilter ≤ atTop := Ultrafilter.of_le _
  have hsum := ((hvalue.norm.pow 2).add hlimit).mono_left hfilter
  have hnorm (n) : ‖u n‖ ^ 2 ≤ ‖D.j (u n)‖ ^ 2 + bound n := by
    rw [graphNorm]
    exact add_le_add_right (hbound n) _
  obtain ⟨a, hweak⟩ := weak_ultralimit (a := u) (C := Real.sqrt (‖v‖ ^ 2 + limit + 1)) U (by
    intro z
    filter_upwards [hsum.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    rw [mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le ((hnorm n).trans hn.le)) (norm_nonneg z)))
  have hrepresentative : D.j a = v := by
    apply ext_inner_left ℝ
    intro z
    have h := hweak (D.j.adjoint z)
    simp only [ContinuousLinearMap.adjoint_inner_left] at h
    exact tendsto_nhds_unique h (tendsto_const_nhds.inner (hvalue.mono_left hfilter))
  refine ⟨a, hrepresentative, ?_⟩
  have hinner : 2 * inner ℝ a a ≤ ‖a‖ ^ 2 + (‖v‖ ^ 2 + limit) := by
    apply le_of_tendsto_of_tendsto ((hweak a).const_mul 2) (hsum.const_add _)
    filter_upwards with n
    have h := sq_nonneg ‖a - u n‖
    rw [norm_sub_sq_real] at h
    linarith [hnorm n]
  rw [real_inner_self_eq_norm_sq, graphNorm, hrepresentative] at hinner
  linarith

/-- Contract the limit of a graph-norm approximation whose terms admit Markov contractions. -/
theorem markov_of_core
    (graphNorm : ∀ a : F, ‖a‖ ^ 2 = ‖D.j a‖ ^ 2 + D.energy a a)
    {a : F} {u : ℕ → F} (converges : Tendsto u atTop (𝓝 a))
    (contracts : ∀ n, ∃ w : F,
      (∀ᵐ x ∂μ, D.j w x = min 1 (max 0 (D.j (u n) x))) ∧
      D.energy w w ≤ D.energy (u n) (u n)) :
    ∃ b : F, (∀ᵐ x ∂μ, D.j b x = min 1 (max 0 (D.j a x))) ∧ D.energy b b ≤ D.energy a a := by
  let clamp (x : ℝ) := min 1 (max 0 x)
  have lipschitz : LipschitzWith 1 clamp := (LipschitzWith.id.const_max 0).const_min 1
  have zero : clamp 0 = 0 := by simp [clamp]
  let clampLp : Lp ℝ 2 μ → Lp ℝ 2 μ := lipschitz.compLp zero
  have continuousClamp : Continuous clampLp := lipschitz.continuous_compLp zero
  choose w hw henergy using contracts
  have hvalue (n : ℕ) : D.j (w n) = clampLp (D.j (u n)) := by
    have hae : (D.j (w n) : X → ℝ) =ᵐ[μ] clamp ∘ D.j (u n) := hw n
    exact Lp.ext (hae.trans (lipschitz.coeFn_compLp zero (D.j (u n))).symm)
  have hclamp : Tendsto (fun n => D.j (w n)) atTop (𝓝 (clampLp (D.j a))) :=
    ((continuousClamp.tendsto (D.j a)).comp ((D.j.continuous.tendsto a).comp converges)).congr
      (fun n => (hvalue n).symm)
  have hlimit := ((D.energy.continuous.clm_apply continuous_id).tendsto a).comp converges
  obtain ⟨b, hb, hbound⟩ := D.lower_of_graph_norm graphNorm hclamp henergy hlimit
  refine ⟨b, ?_, hbound⟩
  rw [hb]
  exact lipschitz.coeFn_compLp zero (D.j a)

end LiYau.FormData
