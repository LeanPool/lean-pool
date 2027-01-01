/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import LeanPool.LiYau.Haar.Rate
public import LeanPool.LiYau.Haar.ChartCompare

/-! # The Jacobian at a fixed point determines local constant volume scaling -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace HaarChart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  {z : E} {U : Set E} {F : E → E} {V : Set E → ℝ} {a b c l r : ℝ}

theorem det_rate (u : U ∈ 𝓝 z) (e : F z = z) (k : ContDiffAt ℝ 1 F z)
    (i : InjOn F U) (p : ∀ S ⊆ U, IsCompact S → a * ν.real S ≤ V S ∧ V S ≤ b * ν.real S)
    (q : ∀ S ⊆ U, IsCompact S → V (F '' S) = c * V S)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    c = |(fderiv ℝ F z).det| := by
  let d := |(fderiv ℝ F z).det|
  have m : ContinuousAt (fun y => |(fderiv ℝ F y).det|) z :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp (k.continuousAt_fderiv (by simp))).abs
  have l (ε : ℝ) (h : 0 < ε) : max 0 (d-ε) ≤ c ∧ c ≤ d+ε := by
    have j : 0 < d+ε := add_pos_of_nonneg_of_pos (abs_nonneg _) h
    let W := U ∩ {y | ContDiffAt ℝ 1 F y} ∩ {y | |(fderiv ℝ F y).det| ∈ Ioo (d-ε) (d+ε)}
    have w : W ∈ 𝓝 z := inter_mem (inter_mem u (k.eventually (by simp)))
      (m.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨sub_lt_self _ h,lt_add_of_pos_right _ h⟩))
    have bW : W ⊆ U := inter_subset_left.trans inter_subset_left
    have t : ContinuousOn F W :=
      fun y hy => (show ContDiffAt ℝ 1 F y from hy.1.2).continuousAt.continuousWithinAt
    apply rate w e t (fun S s => p S (s.trans bW)) _ ha hb hc (le_max_left _ _) j.le
    intro S s hS
    obtain ⟨A,B⟩ := jac_bounds (ν:=ν) (a:=d-ε) (b:=d+ε) hS (i.mono (s.trans bW))
      (fun y hy => (show ContDiffAt ℝ 1 F y from (s hy).1.2).differentiableAt (by simp))
      (fun y hy => (s hy).2)
    have a' := ENNReal.toReal_mono (hS.image_of_continuousOn
      (t.mono s)).measure_lt_top.ne A
    have b' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.measure_lt_top.ne) B
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal'] at a'
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal j.le] at b'
    exact ⟨q S (s.trans bW) hS,by simpa [max_comm] using! a',b'⟩
  exact le_antisymm (le_of_forall_pos_le_add fun ε h => (l ε h).2)
    (le_of_forall_pos_le_add fun ε h => sub_le_iff_le_add.mp
      ((le_max_right _ _).trans (l ε h).1))

end HaarChart
end
end LiYau
