/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173PalomarModel
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Native finite common-grid kernel covariance and the L² limit adapter

This module uses ordered deterministic common-grid Brownian increments on
the original realization. It carries only site, cell, and finite output
labels; no Gaussian-start or nonlinear likelihood hypothesis is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ProbabilityTheory BigOperators ENNReal NNReal Topology

namespace C173.Call28

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The original unscaled native increment at this common-grid cell and site. -/
def coordinateStep (path : GibbsQuarticPath P K 0 0 T)
    (t : ℕ → ℝ≥0) (j : ℕ) (i : ι) (ω : Ω) : ℝ :=
  path.noise i (t (j+1)) ω - path.noise i (t j) ω

private theorem eval_memLp (path : GibbsQuarticPath P K 0 0 T) (i : ι) (s : ℝ≥0) :
    MemLp (path.noise i s) 2 P :=
  ((path.brownian i).isGaussianProcess.hasGaussianLaw_eval s).memLp_two

/-- Finite endpoint increments are square integrable on the native realization. -/
theorem coordinateStep_memLp (path : GibbsQuarticPath P K 0 0 T)
    (t : ℕ → ℝ≥0) (j : ℕ) (i : ι) : MemLp (coordinateStep path t j i) 2 P :=
  (eval_memLp path i (t (j+1))).sub (eval_memLp path i (t j))

/-- Each native coordinate increment has mean zero, before any physical scale. -/
theorem coordinateStep_mean (path : GibbsQuarticPath P K 0 0 T)
    (t : ℕ → ℝ≥0) (j : ℕ) (i : ι) :
    (∫ ω, coordinateStep path t j i ω ∂P) = 0 := by
  simp only [coordinateStep]
  rw [integral_sub ((path.brownian i).integrable_eval _)
    ((path.brownian i).integrable_eval _), (path.brownian i).integral_eval,
    (path.brownian i).integral_eval, sub_self]

open Classical in
/-- Cell/site covariance. Equal repeated dates are permitted and give zero
diagonal duration; distinct cells remain orthogonal even at shared endpoints. -/
theorem coordinateStep_covariance [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) {t : ℕ → ℝ≥0}
    (ht : Monotone t) (p q : ℕ) (i j : ι) :
    cov[coordinateStep path t p i, coordinateStep path t q j; P] =
      if p = q ∧ i = j then (t (p+1) : ℝ) - t p else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [and_true]
    change cov[fun ω ↦ path.noise i (t (p+1)) ω - path.noise i (t p) ω,
      fun ω ↦ path.noise i (t (q+1)) ω - path.noise i (t q) ω; P] = _
    rw [covariance_fun_sub_fun_sub (eval_memLp path i _) (eval_memLp path i _)
      (eval_memLp path i _) (eval_memLp path i _)]
    simp only [(path.brownian i).covariance_fun_eval]
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have h₁ : t (p+1) ≤ t q := ht hpq
      have h₂ : t (p+1) ≤ t (q+1) := ht (by omega)
      have h₃ : t p ≤ t q := ht hpq.le
      have h₄ : t p ≤ t (q+1) := ht (by omega)
      rw [min_eq_left h₂, min_eq_left h₁, min_eq_left h₄, min_eq_left h₃,
        ite_eq_right hpq.ne]
      ring
    · have h₁ : t p ≤ t (p+1) := ht (by omega)
      rw [min_self, min_eq_right h₁, min_eq_left h₁, min_self, ite_eq_left rfl]
      ring
    · have h₁ : t (q+1) ≤ t p := ht hqp
      have h₂ : t (q+1) ≤ t (p+1) := ht (by omega)
      have h₃ : t q ≤ t p := ht hqp.le
      have h₄ : t q ≤ t (p+1) := ht (by omega)
      rw [min_eq_right h₂, min_eq_right h₄, min_eq_right h₁, min_eq_right h₃,
        ite_eq_right hqp.ne.symm]
      ring
  · rw [ite_eq_right (fun h ↦ hij h.2)]
    have hi := (path.independentCoordinates.indepFun hij).comp
      ((measurable_pi_apply (t (p+1))).sub (measurable_pi_apply (t p)))
      ((measurable_pi_apply (t (q+1))).sub (measurable_pi_apply (t q)))
    exact hi.covariance_eq_zero (coordinateStep_memLp path t p i)
      (coordinateStep_memLp path t q j)

/-- One output row of the kernel, already zero on cells after its own terminal. -/
def stepSum (path : GibbsQuarticPath P K 0 0 T) (t : ℕ → ℝ≥0) {n : ℕ}
    (a : Fin n × ι → ℝ) (ω : Ω) : ℝ :=
  ∑ j, a j * coordinateStep path t j.1 j.2 ω

/-- The true finite Brownian rows are square integrable, with no restriction
on the chosen output labels or on repetition of their time/site data. -/
theorem stepSum_memLp (path : GibbsQuarticPath P K 0 0 T) (t : ℕ → ℝ≥0) {n : ℕ}
    (a : Fin n × ι → ℝ) : MemLp (stepSum path t a) 2 P := by
  unfold stepSum
  exact memLp_finsetSum univ (fun j _ ↦ (coordinateStep_memLp path t j.1 j.2).const_mul (a j))

/-- Covariance of two output rows computed on the very same Brownian mesh.
The finite diagonal contains one physical duration per cell and coordinate. -/
theorem stepSum_bilinear_isometry [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) {t : ℕ → ℝ≥0} (ht : Monotone t) {n : ℕ}
    (a b : Fin n × ι → ℝ) :
    cov[stepSum path t a, stepSum path t b; P] =
      ∑ j, a j * b j * ((t (j.1+1) : ℝ) - t j.1) := by
  classical
  unfold stepSum
  rw [covariance_fun_sum_fun_sum
    (fun j ↦ (coordinateStep_memLp path t j.1 j.2).const_mul (a j))
    (fun j ↦ (coordinateStep_memLp path t j.1 j.2).const_mul (b j))]
  apply sum_congr rfl
  intro j hj
  simp_rw [covariance_const_mul_left, covariance_const_mul_right,
    coordinateStep_covariance path ht]
  rw [sum_eq_single j]
  · rw [ite_eq_left ⟨rfl, rfl⟩]
    ring
  · intro k _ hkj
    have hn : ¬ (j.1.val = k.1.val ∧ j.2 = k.2) := by
      intro h
      apply hkj
      exact Prod.ext (Fin.val_injective h.1.symm) h.2.symm
    simp [hn]
  · intro hnj
    exact False.elim (hnj (mem_univ j))

/-- Every finite deterministic step row is centered on the reference law. -/
theorem stepSum_mean [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) (t : ℕ → ℝ≥0) {n : ℕ}
    (a : Fin n × ι → ℝ) : (∫ ω, stepSum path t a ω ∂P) = 0 := by
  classical
  unfold stepSum
  rw [integral_finsetSum univ (fun j _ ↦
    ((coordinateStep_memLp path t j.1 j.2).const_mul (a j)).integrable (by norm_num))]
  simp_rw [integral_const_mul, coordinateStep_mean, mul_zero, sum_const_zero]

/-- Cross second moment for actual Brownian kernel rows, including their exact
physical noise scale when it is included in the deterministic coefficients. -/
theorem stepSum_cross_second_moment [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) {t : ℕ → ℝ≥0} (ht : Monotone t) {n : ℕ}
    (a b : Fin n × ι → ℝ) :
    (∫ ω, stepSum path t a ω * stepSum path t b ω ∂P) =
      ∑ j, a j * b j * ((t (j.1.val+1) : ℝ) - t j.1.val) := by
  have h := stepSum_bilinear_isometry path ht a b
  rw [covariance_eq_sub (stepSum_memLp path t a) (stepSum_memLp path t b),
    stepSum_mean path t a, stepSum_mean path t b, mul_zero, sub_zero] at h
  exact h

/-- Finite output labels merely pick rows of the deterministic coefficient
array. No injectivity of the row labels, times or sites is assumed. -/
theorem stepBlock_cross_second_moment [IsProbabilityMeasure P]
    {D : Type*} (path : GibbsQuarticPath P K 0 0 T) {t : ℕ → ℝ≥0}
    (ht : Monotone t) {n : ℕ} (A : D → Fin n × ι → ℝ) (p q : D) :
    (∫ ω, stepSum path t (A p) ω * stepSum path t (A q) ω ∂P) =
      ∑ j, A p j * A q j * ((t (j.1.val+1) : ℝ) - t j.1.val) :=
  stepSum_cross_second_moment path ht (A p) (A q)

/-- A known pathwise limit inherits the common-grid pairwise L² bound by Fatou.
One can supply radius m = C (ε_m + 1/(m+1)) from the weighted mesh bound.
The statement is independent of any regularity of the sample path beyond the
actual almost-sure convergence premise. -/
theorem tendsto_L2_to_known_ae_limit [IsFiniteMeasure P]
    {S : ℕ → Ω → ℝ} {Z : Ω → ℝ} {radius : ℕ → ℝ≥0∞}
    (hS : ∀ j, MemLp (S j) 2 P)
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun j ↦ S j ω) atTop (𝓝 (Z ω)))
    (hpair : ∀ m, ∀ᶠ j in atTop, eLpNorm (S m - S j) 2 P ≤ radius m)
    (hrad : Tendsto radius atTop (𝓝 0)) :
    (∀ m, eLpNorm (S m - Z) 2 P ≤ radius m) ∧
      Tendsto (fun m ↦ eLpNorm (S m - Z) 2 P) atTop (𝓝 0) := by
  have hb (m : ℕ) : eLpNorm (S m - Z) 2 P ≤ radius m := by
    apply eLpNorm_le_of_tendstoInMeasure (hpair m)
    · apply tendstoInMeasure_of_tendsto_ae (fun j ↦ ((hS m).sub (hS j)).aestronglyMeasurable)
      filter_upwards [hZ] with ω hω
      exact tendsto_const_nhds.sub hω
    · exact fun j ↦ ((hS m).sub (hS j)).aestronglyMeasurable
  exact ⟨hb, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrad
    (fun _ ↦ zero_le) hb⟩

end C173.Call28
