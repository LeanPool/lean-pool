/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeEnlargedDriverPast
public import LeanPool.TwoHarmonicPrice.NativeFreshDriverPair
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Original finite Brownian drivers on the exact initially enlarged past
This is the direct physical donor from the same original driver paths and
initial variable. No tilted or replacement process is used, and no Girsanov
or actual signed SDE solution is asserted by the finite-cell identity. -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal MeasureTheory ProbabilityTheory

namespace C201.AppendixB.Path

/-- At original nonnegative times s≤t, Brownian's own finite-dimensional
laws give exact fresh increment moments and independence from its past. -/
theorem native_scalar_brownian_cell {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (B : IsPreBrownianReal W P) {s t : ℝ≥0}
    (st : s ≤ t) :
    IndepFun (fun ω (r : Iic s) => W r.val ω) (fun ω => W t ω - W s ω) P ∧
      Integrable (fun ω => W t ω - W s ω) P ∧
        Integrable (fun ω => (W t ω - W s ω) ^ 2) P ∧
          (∫ ω, (W t ω - W s ω) ∂P) = 0 ∧ (∫ ω, (W t ω - W s ω) ^ 2 ∂P) = (t : ℝ) - (s : ℝ) := by
  have eq : s + (t - s) = t := add_tsub_cancel_of_le st
  have fresh := (B.indepFun_shift s).symm.comp measurable_id (measurable_pi_apply (t - s))
  have law : HasLaw (fun ω => W t ω - W s ω) (gaussianReal 0 (t - s)) P := by
    simpa only [eq] using (B.shift s).hasLaw_eval (t - s)
  have mean : (∫ ω, (W t ω - W s ω) ∂P) = 0 := by
    rw [law.integral_eq, integral_id_gaussianReal]
  have sqInt : Integrable (fun ω => (W t ω - W s ω) ^ 2) P :=
    law.hasGaussianLaw.memLp_two.integrable_sq
  have v : Var[fun ω => W t ω - W s ω; P] = ((t - s : ℝ≥0) : ℝ) :=
    law.variance_eq.trans variance_id_gaussianReal
  rw [variance_eq_integral law.aemeasurable, mean] at v
  simp only [sub_zero] at v
  exact
    ⟨by simpa only [Function.comp_def, id_eq, eq] using fresh,
      (B.integrable_eval t).sub (B.integrable_eval s), sqInt, mean,
      v.trans (NNReal.coe_sub st)⟩

/-- Direct Brownian-to-frozen-Taylor readback on the actual observed time
grid. The preserved physical past F must be a subfield of the same original
initial/driver history at s. All mixed Hessian terms remain, at exact lag
t−s and the original sqrt(2) amplitude. Only Fin m paths are required. -/
theorem native_timed_signed_hessian_of_original_brownian {Ω E : Type*} [M : MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → E)
    (W : ℕ → ℝ → Ω → ℝ) (s t : ℝ≥0) (st : s ≤ t) (d m : ℕ) (Ym : Measurable Y)
    (Wm : ∀ (i : Fin m) (r : ℝ≥0), Measurable (W i r))
    (initial : IndepFun Y (fun ω (i : Fin m) (r : ℝ≥0) => W i r ω) P)
    (paths : iIndepFun (fun (i : Fin m) ω (r : ℝ≥0) => W i r ω) P)
    (B : ∀ i : Fin m, IsPreBrownianReal (fun (r : ℝ≥0) => W i r) P) (F : MeasurableSpace Ω)
    (hF : F ≤ nativeDriverPastSigma Y (fun (i : Fin m) (r : ℝ≥0) => W i r) s)
    (A σ : Ω → ℕ → ℕ → ℝ) (C : ℝ)
    (coefMeas :
      ∀ i < d,
        ∀ j < d,
          ∀ k < m, ∀ l < m, @Measurable Ω ℝ F _ (fun ω => A ω i j * (σ ω i k * σ ω j l)))
    (coefBound :
      ∀ i < d, ∀ j < d, ∀ k < m, ∀ l < m, ∀ ω, ‖A ω i j * (σ ω i k * σ ω j l)‖ ≤ C) :
    let dW := fun k ω => W k t ω - W k s ω
    (∫ ω,
        (1 / 2 : ℝ) *
          ∑ i ∈ range d,
            ∑ j ∈ range d,
              A ω i j *
                ((Real.sqrt 2 * frozenNativeNoise m σ dW i ω) *
                  (Real.sqrt 2 * frozenNativeNoise m σ dW j ω)) ∂P) =
      ((t : ℝ) - (s : ℝ)) *
        ∫ ω, ∑ i ∈ range d, ∑ j ∈ range d, A ω i j * nativeNoiseCovariance m (σ ω) i j ∂P := by
  let : MeasurableSpace Ω := M
  let V := fun (i : Fin m) (r : ℝ≥0) => W i r
  have data (i : Fin m) := native_scalar_brownian_cell P (V i) (B i) st
  have independent :=
    native_driver_enlarged_fresh P Y V s t Ym Wm initial paths (fun i => (data i).1)
  have ambient : nativeDriverPastSigma Y V s ≤ M :=
    (Ym.prodMk
        (Measurable.of_eval fun i => Measurable.of_eval fun r : Iic s => Wm i r.val)).comap_le
  exact
    native_timed_signed_hessian_of_adapted_driver P F (hF.trans ambient) d m W s t A σ C
      coefMeas coefBound (fun i => (Wm i t).sub (Wm i s))
      (indep_of_indep_of_le_left independent.1 hF) independent.2 (fun i => (data i).2.1)
      (fun i => (data i).2.2.1) (fun i => (data i).2.2.2.1) (fun i => (data i).2.2.2.2)

end C201.AppendixB.Path
