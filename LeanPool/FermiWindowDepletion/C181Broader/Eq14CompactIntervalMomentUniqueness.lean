/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Eq14 Compact Interval Moment Uniqueness -/

public section
noncomputable section
open Set Filter MeasureTheory Polynomial
open scoped ENNReal Topology Polynomial

namespace C181Broader

private theorem eq14_compact_continuous_integral {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] :
    Continuous (fun f : C(K, ℝ) => ∫ t, f t ∂μ) := by
  let T := ContinuousMap.toLp (E := ℝ) 1 μ ℝ
  have h0 : Continuous (fun f : C(K, ℝ) => L1.integral (T f)) :=
    L1.continuous_integral.comp T.continuous
  have he : (fun f : C(K, ℝ) => L1.integral (T f)) = (fun f : C(K, ℝ) => ∫ x, f x ∂μ) := by
    funext f
    rw [L1.integral_eq_integral]
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (E := ℝ) (p := 1) (μ := μ) (𝕜 := ℝ) f)
  rwa [he] at h0

/-- Hausdorff uniqueness for finite measures on the compact value interval:
power moments, including the equal total mass (the zero moment), determine
the measure. No strict comparison or profile convergence is assumed. -/
theorem eq14_compact_interval_measure_eq_of_power_moments (B : ℝ)
    (μ ν : Measure ↥(Icc (0 : ℝ) B)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hMom : ∀ k : ℕ,
      (∫ x, (x.val : ℝ)^k ∂μ) = ∫ x, (x.val : ℝ)^k ∂ν) : μ = ν := by
  let K := Icc (0 : ℝ) B
  have hInt (ξ : Measure ↥K) [IsFiniteMeasure ξ] (p : ℝ[X]) :
      Integrable (fun x : ↥K => p.eval x.val) ξ :=
    memLp_one_iff_integrable.mp ((p.toContinuousMapOn K).memLp (p := 1) ξ ℝ)
  have hPoly (p : ℝ[X]) : (∫ x : ↥K, p.eval x.val ∂μ) = ∫ x : ↥K, p.eval x.val ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (hInt μ p) (hInt μ q), integral_add (hInt ν p) (hInt ν q), hp, hq]
    | monomial k r =>
      simp only [Polynomial.eval_monomial]
      exact (integral_const_mul (μ := μ) r (fun x : ↥K => (x.val : ℝ)^k)).trans
        ((congrArg (r * ·) (hMom k)).trans
          (integral_const_mul (μ := ν) r (fun x : ↥K => (x.val : ℝ)^k)).symm)
  let E : Set C(↥K, ℝ) := {f | (∫ x, f x ∂μ) = ∫ x, f x ∂ν}
  have hClosed : IsClosed E :=
    isClosed_eq (eq14_compact_continuous_integral μ) (eq14_compact_continuous_integral ν)
  have hSub : (polynomialFunctions K : Set C(↥K, ℝ)) ⊆ E := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    exact hPoly p
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hDense : f.toContinuousMap ∈ (polynomialFunctions K).topologicalClosure := by
    rw [polynomialFunctions.topologicalClosure]
    exact trivial
  exact closure_minimal hSub hClosed hDense

end C181Broader
