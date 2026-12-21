/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual common-refinement coefficient modulus on a physical horizon
Both left coefficients evaluate the same original continuous path. A
measurable random uniform modulus need not be chosen: the exact finite
Riemann energy is measurable, uniformly bounded, and tends to zero. -/
@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal MeasureTheory

namespace C201.AppendixB.Path

private theorem real_dct_zero_of_bound {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (l : Filter J) [l.IsCountablyGenerated] (f : J → Ω → ℝ) (K : ℝ)
    (fm : ∀ n, Measurable (f n)) (fp : ∀ n ω, 0 ≤ f n ω) (fb : ∀ n ω, f n ω ≤ K)
    (fc : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) l (𝓝 0)) :
    Tendsto (fun n => ∫ ω, f n ω ∂P) l (𝓝 0) := by
  have fi (n : J) : Integrable (f n) P :=
    (integrable_const K).mono' (fm n).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (fp n ω)]
        exact fb n ω)
  have hf : (∫⁻ _ω, ENNReal.ofReal K ∂P) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top P univ).ne
  have h : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) l (𝓝 0) := by
    have t :=
      tendsto_lintegral_filter_of_dominated_convergence (l := l) (fun _ => ENNReal.ofReal K)
        (Eventually.of_forall fun n => ENNReal.measurable_ofReal.comp (fm n))
        (Eventually.of_forall fun n =>
          Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal (fb n ω))
        hf (fc.mono (fun ω a => ENNReal.continuous_ofReal.continuousAt.tendsto.comp a))
    simpa only [Function.comp_def, ENNReal.ofReal_zero, lintegral_const, zero_mul] using t
  have p (n : J) : (∫⁻ ω, ENNReal.ofReal (f n ω) ∂P).toReal = ∫ ω, f n ω ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal (fi n) (Eventually.of_forall (fp n)),
      ENNReal.toReal_ofReal (integral_nonneg (fp n))]
  simpa only [Function.comp_def, p, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal (show (0 : ℝ≥0∞) ≠ ∞ by simp)).tendsto.comp h

private theorem finite_weighted_grid_le {ι : Type*} [Fintype ι]
    (N : ℕ) (w : ℕ → ℝ) (u : ℕ → ι → ℝ) (T q : ℝ) (qp : 0 ≤ q)
    (wn : ∀ k < N, 0 ≤ w k) (wt : ∑ k ∈ range N, w k ≤ T)
    (hu : ∀ k < N, ∀ j, u k j ≤ q) :
    (∑ k ∈ range N, w k * ∑ j, u k j) ≤ (T*(Fintype.card ι : ℝ))*q := by
  have c : 0 ≤ (Fintype.card ι : ℝ)*q := by positivity
  calc
    _ ≤ ∑ k ∈ range N, w k * ((Fintype.card ι : ℝ)*q) := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (wn k (mem_range.mp hk))
      calc
        _ ≤ ∑ _j : ι, q := sum_le_sum fun j _ => hu k (mem_range.mp hk) j
        _ = _ := by simp
    _ = (∑ k ∈ range N, w k) * ((Fintype.card ι : ℝ)*q) := (sum_mul _ _ _).symm
    _ ≤ T * ((Fintype.card ι : ℝ)*q) := mul_le_mul_of_nonneg_right wt c
    _ = _ := by ring

/-- Exact time-weighted mean-square discrepancy of two coefficient
readings on the same physical path and a common refinement tends to zero.
Every fine cell uses its actual elapsed time weight. The original state
path is continuous a.e. on the original finite horizon; the same bounded
physical coefficient is evaluated at the two actual old left dates of
the cell. The deterministic mesh discrepancy controls their time distance. -/
theorem native_original_coefficient_refinement_energy {Ω S ι J : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P]
    (l : Filter J) [l.IsCountablyGenerated] {a b : ℝ} (X : Icc a b → Ω → S) (σ : S → ι → ℝ)
    (Xm : ∀ r, Measurable (X r)) (σm : ∀ j, Measurable (fun x => σ x j))
    (Xc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω)) (σc : ∀ j, Continuous (fun x => σ x j))
    (C T : ℝ) (Cp : 0 ≤ C) (Tp : 0 ≤ T) (σb : ∀ x j, ‖σ x j‖ ≤ C) (N : J → ℕ) (w : J → ℕ → ℝ)
    (left right : J → ℕ → Icc a b) (mesh : J → ℝ) (wn : ∀ n k, k < N n → 0 ≤ w n k)
    (wt : ∀ n, ∑ k ∈ range (N n), w n k ≤ T)
    (md : ∀ n k, k < N n → dist (left n k) (right n k) ≤ mesh n)
    (mesh0 : Tendsto mesh l (𝓝 0)) :
    Tendsto
      (fun n =>
        ∑ k ∈ range (N n),
          w n k * ∫ ω, ∑ j, (σ (X (left n k) ω) j - σ (X (right n k) ω) j) ^ 2 ∂P)
      l (𝓝 0) := by
  let u (n : J) (k : ℕ) (j : ι) (ω : Ω) := (σ (X (left n k) ω) j - σ (X (right n k) ω) j) ^ 2
  let f (n : J) (ω : Ω) := ∑ k ∈ range (N n), w n k * ∑ j, u n k j ω
  let B := T * (Fintype.card ι : ℝ)
  have Bp : 0 ≤ B := mul_nonneg Tp (by positivity)
  have um (n : J) (k : ℕ) (j : ι) : Measurable (u n k j) :=
    (((σm j).comp (Xm (left n k))).sub ((σm j).comp (Xm (right n k)))).pow_const 2
  have ui (n : J) (k : ℕ) : Integrable (fun ω => ∑ j, u n k j ω) P := by
    apply integrable_finsetSum
    intro j _
    refine (integrable_const ((2 * C) ^ 2)).mono' (um n k j).aestronglyMeasurable ?_
    exact
      Eventually.of_forall fun ω => by
        have r :=
          (norm_sub_le _ _).trans
            (add_le_add (σb (X (left n k) ω) j) (σb (X (right n k) ω) j))
        change ‖(σ (X (left n k) ω) j - σ (X (right n k) ω) j) ^ 2‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rw [Real.norm_eq_abs, ← two_mul] at r
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr r
  have fm (n : J) : Measurable (f n) :=
    measurable_fun_sum _
      (fun k _ => measurable_const.mul (measurable_fun_sum _ (fun j _ => um n k j)))
  have fp (n : J) (ω : Ω) : 0 ≤ f n ω := by
    exact
      sum_nonneg fun k hk =>
        mul_nonneg (wn n k (mem_range.mp hk)) (sum_nonneg fun _ _ => sq_nonneg _)
  have fb (n : J) (ω : Ω) : f n ω ≤ B * (2 * C) ^ 2 :=
    finite_weighted_grid_le (N n) (w n) (fun k j => u n k j ω) T ((2 * C) ^ 2) (sq_nonneg _)
      (wn n) (wt n) fun k _ j => by
      have r :=
        (norm_sub_le (σ (X (left n k) ω) j) (σ (X (right n k) ω) j)).trans
          (add_le_add (σb (X (left n k) ω) j) (σb (X (right n k) ω) j))
      rw [Real.norm_eq_abs, ← two_mul] at r
      simpa only [u, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr r
  have fc : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) l (𝓝 0) := by
    filter_upwards [Xc] with ω hw
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let z := Real.sqrt (ε / (B + 1))
    have zp : 0 < z := Real.sqrt_pos.2 (div_pos ep (by positivity))
    have zB : B * z ^ 2 < ε := by
      dsimp only [z]
      rw [Real.sq_sqrt (div_nonneg ep.le (by positivity)), ← mul_div_assoc,
        div_lt_iff₀ (by positivity)]
      nlinarith only [ep]
    have ev : ∀ᶠ n in l, ∀ j : ι, ∀ k < N n, u n k j ω ≤ z ^ 2 := by
      apply Filter.eventually_all.mpr
      intro j
      have cont : Continuous (fun r => σ (X r ω) j) := (σc j).comp hw
      obtain ⟨δ, δp, δh⟩ :=
        Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous cont) z
          zp
      filter_upwards [mesh0.eventually (Iio_mem_nhds δp)] with n hn
      intro k hk
      have lt : dist (left n k) (right n k) < δ := lt_of_le_of_lt (md n k hk) hn
      have e := δh lt
      rw [Real.dist_eq] at e
      simpa only [u, sq_abs] using (sq_le_sq₀ (abs_nonneg _) zp.le).mpr e.le
    filter_upwards [ev] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (fp n ω)]
    exact
      (finite_weighted_grid_le (N n) (w n) (fun k j => u n k j ω) T (z ^ 2) (sq_nonneg _)
            (wn n) (wt n) fun k hk j => hn j k hk).trans_lt
        zB
  have out := real_dct_zero_of_bound P l f (B * (2 * C) ^ 2) fm fp fb fc
  have eq (n : J) : (∫ ω, f n ω ∂P) = ∑ k ∈ range (N n), w n k * ∫ ω, ∑ j, u n k j ω ∂P := by
    unfold f
    rw [integral_finsetSum _ (fun k _ => (ui n k).const_mul (w n k))]
    exact sum_congr rfl fun k _ => integral_const_mul _ _
  simpa only [eq, u] using out

end C201.AppendixB.Path
