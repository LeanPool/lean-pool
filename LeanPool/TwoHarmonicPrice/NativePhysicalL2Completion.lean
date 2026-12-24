/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeOriginalCoefficientModulus
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # The original same-law L² completion of finite adapted sums
The finite sums remain functions on the original sample. Pairwise
mean-square convergence completes them in real L² on that same measure.
A fixed original L² past test retains its centering under the limit. -/
@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal MeasureTheory InnerProductSpace

namespace C201.AppendixB.Path

private theorem native_L2_normSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (v : Lp ℝ 2 P) : ‖v‖ ^ 2 = ∫ ω, (v ω) ^ 2 ∂P := by
  simpa only [L2.inner_def, Real.inner_apply, pow_two] using
    (real_inner_self_eq_norm_sq v).symm

private theorem native_L2_sq_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (g : Ω → ℝ)
    (hg : MemLp g 2 P) (v : Lp ℝ 2 P) : ‖hg.toLp g - v‖ ^ 2 = ∫ ω, (g ω - v ω) ^ 2 ∂P := by
  rw [native_L2_normSq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hg.toLp g) v, hg.coeFn_toLp] with ω a b
  rw [a]
  change ((hg.toLp g) ω - v ω) ^ 2 = _
  rw [b]

private theorem native_L2_sq_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (g h : Ω → ℝ) (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    ‖hg.toLp g - hh.toLp h‖ ^ 2 = ∫ ω, (g ω - h ω) ^ 2 ∂P := by
  rw [native_L2_sq_error]
  exact integral_congr_ae (hh.coeFn_toLp.mono fun ω a => by dsimp only; rw [a])

/-- Square-integrable original sums with vanishing two-grid energy
have a unique L² limit on exactly their original probability measure.
The displayed mean-square limit is of the original functions, not of
independent copies or substituted path laws. -/
theorem native_original_sum_L2_completion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (Sm : ∀ n, AEStronglyMeasurable (S n) P)
    (Si : ∀ n, Integrable (fun ω => (S n ω) ^ 2) P)
    (pair0 : Tendsto (fun p : ℕ × ℕ => ∫ ω, (S p.1 ω - S p.2 ω) ^ 2 ∂P) atTop (𝓝 0)) :
    ∃! v : Lp ℝ 2 P,
      (Tendsto (fun n => ((memLp_two_iff_integrable_sq (Sm n)).2 (Si n)).toLp (S n)) atTop
          (𝓝 v)) ∧
        Tendsto (fun n => ∫ ω, (S n ω - v ω) ^ 2 ∂P) atTop (𝓝 0) := by
  let m (n : ℕ) : MemLp (S n) 2 P := (memLp_two_iff_integrable_sq (Sm n)).2 (Si n)
  let S' (n : ℕ) : Lp ℝ 2 P := (m n).toLp (S n)
  have ca : CauchySeq S' := by
    apply Metric.cauchySeq_iff.mpr
    intro ε ep
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop_prod_self.mp
        (Metric.tendsto_nhds.mp pair0 (ε ^ 2) (sq_pos_of_pos ep))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) ep.le).mp
    rw [native_L2_sq_pair (S i) (S j) (m i) (m j)]
    have a := hN i j hi hj
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun ω => sq_nonneg (S i ω - S j ω))] at a
    exact a
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete ca
  refine ⟨v, ⟨hv, ?_⟩, fun q hq => tendsto_nhds_unique hq.1 hv⟩
  have z : Tendsto (fun n => ‖S' n - v‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hv.sub (tendsto_const_nhds (x := v))).norm.pow 2
  exact z.congr fun n => native_L2_sq_error (S n) (m n) v

/-- An original signed fixed L² test retains centering under completion.
For the native martingale take a bounded test from the actual past. -/
theorem native_original_test_centered_at_L2_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℕ → Ω → ℝ) (Sm : ∀ n, MemLp (S n) 2 P) (v : Lp ℝ 2 P)
    (cv : Tendsto (fun n => (Sm n).toLp (S n)) atTop (𝓝 v)) (Z : Ω → ℝ) (Zm : MemLp Z 2 P)
    (center : ∀ n, (∫ ω, Z ω * S n ω ∂P) = 0) : (∫ ω, Z ω * v ω ∂P) = 0 := by
  let Z' := Zm.toLp Z
  have h := cv.inner (tendsto_const_nhds (x := Z')) (𝕜 := ℝ)
  have z (n : ℕ) : ⟪(Sm n).toLp (S n), Z'⟫_ℝ = ∫ ω, Z ω * S n ω ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Sm n).coeFn_toLp, Zm.coeFn_toLp] with ω x y
    rw [Real.inner_apply, x]
    change S n ω * (Zm.toLp Z) ω = _
    rw [y, mul_comm]
  have zv : ⟪v, Z'⟫_ℝ = ∫ ω, Z ω * v ω ∂P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Zm.coeFn_toLp] with ω y
    rw [Real.inner_apply]
    change v ω * (Zm.toLp Z) ω = _
    rw [y, mul_comm]
  rw [← zv]
  exact tendsto_nhds_unique (h.congr (fun n => (z n).trans (center n))) tendsto_const_nhds

/-- Complete original finite stochastic readings from their exact,
two-grid common-refinement energy. The hypothesis pairEq is the literal
same-driver isometry after coarse sums are recovered on the common
refinement; no independent samples or arbitrary error law are admitted.
The coefficient modulus proves that energy vanishes as both meshes refine. -/
theorem native_original_L2_completion_of_refinement {Ω S ι : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P]
    {a b : ℝ} (X : Icc a b → Ω → S) (σ : S → ι → ℝ) (Xm : ∀ r, Measurable (X r))
    (σm : ∀ j, Measurable (fun x => σ x j)) (Xc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω))
    (σc : ∀ j, Continuous (fun x => σ x j)) (C T : ℝ) (Cp : 0 ≤ C) (Tp : 0 ≤ T)
    (σb : ∀ x j, ‖σ x j‖ ≤ C) (N : ℕ × ℕ → ℕ) (w : ℕ × ℕ → ℕ → ℝ)
    (left right : ℕ × ℕ → ℕ → Icc a b) (mesh : ℕ × ℕ → ℝ) (wn : ∀ p k, k < N p → 0 ≤ w p k)
    (wt : ∀ p, ∑ k ∈ range (N p), w p k ≤ T)
    (md : ∀ p k, k < N p → dist (left p k) (right p k) ≤ mesh p)
    (mesh0 : Tendsto mesh atTop (𝓝 0)) (U : ℕ → Ω → ℝ)
    (Um : ∀ n, AEStronglyMeasurable (U n) P) (Ui : ∀ n, Integrable (fun ω => (U n ω) ^ 2) P)
    (pairEq :
      ∀ p : ℕ × ℕ,
        (∫ ω, (U p.1 ω - U p.2 ω) ^ 2 ∂P) =
          ∑ k ∈ range (N p),
            w p k * ∫ ω, ∑ j, (σ (X (left p k) ω) j - σ (X (right p k) ω) j) ^ 2 ∂P) :
    ∃! v : Lp ℝ 2 P,
      (Tendsto (fun n => ((memLp_two_iff_integrable_sq (Um n)).2 (Ui n)).toLp (U n)) atTop
          (𝓝 v)) ∧
        Tendsto (fun n => ∫ ω, (U n ω - v ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have er :=
    native_original_coefficient_refinement_energy P (atTop : Filter (ℕ × ℕ)) X σ Xm σm Xc σc C
      T Cp Tp σb N w left right mesh wn wt md mesh0
  exact native_original_sum_L2_completion P U Um Ui (er.congr (fun p => (pairEq p).symm))

end C201.AppendixB.Path
