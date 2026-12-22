/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import LeanPool.LiYau.HilbertRows

/-! # Testing the order of real L² rows against a countable dense set -/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u v w : Lp ℝ 2 μ}

theorem inner_L2_mono (i : 0 ≤ u) (j : v ≤ w) :
    inner ℝ u v ≤ inner ℝ u w := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) u v) (L2.integrable_inner (𝕜 := ℝ) u w)
  filter_upwards [(Lp.coeFn_nonneg _).mpr i,(Lp.coeFn_le _ _).mpr j] with x hx hy
  exact mul_le_mul_of_nonneg_right hy hx

theorem posPart_nonneg (u : Lp ℝ 2 μ) : 0 ≤ Lp.posPart u := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_posPart u] with x hx
  exact (le_max_right _ _).trans_eq hx.symm

theorem le_of_inner_L2 (i : ∀ f : Lp ℝ 2 μ, inner ℝ (Lp.posPart f) u ≤ inner ℝ (Lp.posPart f) v) :
    u ≤ v := by
  let f := u-v
  have a : inner ℝ (Lp.posPart f) f = ‖Lp.posPart f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_posPart f] with x hx
    change f x * Lp.posPart f x = Lp.posPart f x * Lp.posPart f x
    rw [hx]
    rcases le_total 0 (f x) with j | j
    · rw [max_eq_left j]
    rw [max_eq_right j,mul_zero,mul_zero]
  have z : Lp.posPart f = 0 := by
    have e : inner ℝ (Lp.posPart f) f ≤ 0 := by
      unfold f
      rw [inner_sub_right]
      exact sub_nonpos.mpr (i _)
    rw [a] at e
    exact norm_eq_zero.mp (by nlinarith)
  have e := Lp.coeFn_posPart f
  rw [z] at e
  apply sub_nonpos.mp
  apply (Lp.coeFn_le f 0).mp
  filter_upwards [e] with x hx
  exact (le_max_left _ _).trans_eq hx.symm

variable [SecondCountableTopology (Lp ℝ 2 μ)] {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {R Q : Y → Lp ℝ 2 μ}

theorem rows_le_ae (a : ∀ v, 0 ≤ v → ∀ᵐ y ∂ν, inner ℝ v (R y) ≤ inner ℝ v (Q y)) :
    ∀ᵐ y ∂ν, R y ≤ Q y := by
  filter_upwards [ae_all_iff.mpr fun n => a _ (posPart_nonneg (denseSeq (Lp ℝ 2 μ) n))] with y hy
  apply le_of_inner_L2
  intro v
  obtain ⟨k,i⟩ := dense_seq_limit v
  have j := Lp.continuous_posPart.continuousAt.tendsto.comp i
  exact le_of_tendsto_of_tendsto (j.inner tendsto_const_nhds) (j.inner tendsto_const_nhds)
    (Eventually.of_forall fun n => hy (k n))

theorem rows_eq_ae (a : ∀ v, ∀ᵐ y ∂ν, inner ℝ v (R y) = inner ℝ v (Q y)) :
    ∀ᵐ y ∂ν, R y = Q y := by
  filter_upwards [rows_le_ae (R := R) (Q := Q) (ν := ν) (fun v _ => (a v).mono fun _ e => e.le),
    rows_le_ae (R := Q) (Q := R) (ν := ν) (fun v _ => (a v).mono fun _ e => e.ge)] with y h k
  exact le_antisymm h k

end
end LiYau
