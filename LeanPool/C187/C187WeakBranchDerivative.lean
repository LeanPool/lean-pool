/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ExpansionDifferenceQuotient
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Differentiation of the weak eigenvalue equation in its form graph. -/

@[expose] public section

open Filter InnerProductSpace
open scoped Topology InnerProductSpace

namespace C187

theorem HasQuadraticExpansion.hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {u d : E} (h : HasQuadraticExpansion φ u d) : HasDerivAt φ d 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add, h.at_zero] using h.tendsto_difference_quotient

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The derivative of a normalized state is perpendicular to the initial state. -/
theorem inner_eq_zero_of_deriv_norm_one {φ : ℝ → H} {u d : H}
    (hφ : HasQuadraticExpansion φ u d) (hn : ∀ᶠ g in 𝓝 (0 : ℝ), ‖φ g‖ = 1) :
    ⟪u, d⟫_ℝ = 0 := by
  have hInner : (fun g => ⟪φ g, φ g⟫_ℝ) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
    filter_upwards [hn] with g hg
    simp [hg]
  have h := (hφ.hasDerivAt.inner ℝ hφ.hasDerivAt).unique
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hInner)
  rw [hφ.at_zero, real_inner_comm u d] at h
  linarith

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [CompleteSpace H]

/-- Lift a differentiable weak eigenbranch through the inverse of the affine shifted graph form.
The differentiated equation holds in the graph, including its exact form-dual forcing. -/
theorem exists_weak_branch_graph_derivative (J : X →L[ℝ] H) (B : X ≃L[ℝ] X) (W : X →L[ℝ] X)
    {φ : ℝ → H} {u d : H} {energy : ℝ → ℝ} {E E₁ : ℝ}
    (hφ : HasQuadraticExpansion φ u d) (hE : HasQuadraticExpansion energy E E₁)
    (hLift : ∀ᶠ g in 𝓝 (0 : ℝ), ∃ x, J x = φ g ∧
      B x + g • W x = energy g • J.adjoint (φ g)) :
    ∃ x₀ x₁, J x₀ = u ∧ J x₁ = d ∧ B x₀ = E • J.adjoint u ∧
      W x₀ + B x₁ = E₁ • J.adjoint u + E • J.adjoint d := by
  let A (g : ℝ) := B.toContinuousLinearMap + g • W
  let rhs (g : ℝ) := energy g • J.adjoint (φ g)
  have hA : HasDerivAt A W 0 := by
    simpa only [A, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add B.toContinuousLinearMap
  have hA₀ : A 0 = B.toContinuousLinearMap := by simp [A]
  have hU₀ : IsUnit (A 0) := by
    rw [hA₀]
    refine ⟨⟨B.toContinuousLinearMap, B.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
    · ext x : 1
      exact B.apply_symm_apply x
    · ext x : 1
      exact B.symm_apply_apply x
  have hu : ∀ᶠ g in 𝓝 (0 : ℝ), IsUnit (A g) :=
    hA.continuousAt.tendsto (Units.isOpen.mem_nhds hU₀)
  have hRhs : HasDerivAt rhs (E₁ • J.adjoint u + E • J.adjoint d) 0 := by
    have hAdj := J.adjoint.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hφ.hasDerivAt
    have hr := hE.hasDerivAt.smul hAdj
    change HasDerivAt rhs (energy 0 • J.adjoint d + E₁ • J.adjoint (φ 0)) 0 at hr
    rwa [hE.at_zero, hφ.at_zero, add_comm] at hr
  let x (g : ℝ) := Ring.inverse (A g) (rhs g)
  have hInv : DifferentiableAt ℝ (fun g => Ring.inverse (A g)) 0 :=
    (differentiableAt_inverse hU₀).comp 0 hA.differentiableAt
  have hx : DifferentiableAt ℝ x 0 :=
    (hInv.hasDerivAt.clm_apply hRhs).differentiableAt
  have hNear : ∀ᶠ g in 𝓝 (0 : ℝ), J (x g) = φ g ∧ A g (x g) = rhs g := by
    filter_upwards [hu, hLift] with g hg ⟨y, hy, hyEq⟩
    have hAy : A g y = rhs g := hyEq
    have hxy : x g = y := by
      change Ring.inverse (A g) (rhs g) = y
      rw [← hAy]
      exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ hg) y
    rw [hxy]
    exact ⟨hy, hAy⟩
  have hEqJ : (fun g => J (x g)) =ᶠ[𝓝 0] φ := hNear.mono fun _ hg => hg.1
  have hEqA : (fun g => A g (x g)) =ᶠ[𝓝 0] rhs := hNear.mono fun _ hg => hg.2
  refine ⟨x 0, deriv x 0, hφ.at_zero ▸ hEqJ.self_of_nhds, ?_, ?_, ?_⟩
  · exact (J.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hx.hasDerivAt).unique
      (hφ.hasDerivAt.congr_of_eventuallyEq hEqJ)
  · simpa only [hA₀, rhs, ContinuousLinearEquiv.coe_coe, hE.at_zero, hφ.at_zero]
        using hEqA.self_of_nhds
  · simpa only [hA₀, ContinuousLinearEquiv.coe_coe] using
      (hA.clm_apply hx.hasDerivAt).unique (hRhs.congr_of_eventuallyEq hEqA)

/-- Form version of the affine branch derivative, written directly in weak tests. -/
theorem exists_weak_branch_bilin_derivative (J : X →L[ℝ] H)
    (B V : X →L[ℝ] X →L[ℝ] ℝ) (hB : IsCoercive B)
    {φ : ℝ → H} {u d : H} {energy : ℝ → ℝ} {E E₁ : ℝ}
    (hφ : HasQuadraticExpansion φ u d) (hE : HasQuadraticExpansion energy E E₁)
    (hLift : ∀ᶠ g in 𝓝 (0 : ℝ), ∃ x, J x = φ g ∧
      ∀ y, B x y + g * V x y = energy g * ⟪φ g, J y⟫_ℝ) :
    ∃ x₀ x₁, J x₀ = u ∧ J x₁ = d ∧
      ∀ y, V x₀ y + B x₁ y = E₁ * ⟪u, J y⟫_ℝ + E * ⟪d, J y⟫_ℝ := by
  let A := hB.continuousLinearEquivOfBilin
  let W := continuousLinearMapOfBilin V
  have hLift' : ∀ᶠ g in 𝓝 (0 : ℝ), ∃ x, J x = φ g ∧
      A x + g • W x = energy g • J.adjoint (φ g) := by
    filter_upwards [hLift] with g ⟨x, hx, he⟩
    refine ⟨x, hx, ext_inner_right (𝕜 := ℝ) fun y => ?_⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, J.adjoint_inner_left]
    exact (congrArg₂ (· + g * ·) (hB.continuousLinearEquivOfBilin_apply x y)
      (continuousLinearMapOfBilin_apply V x y)).trans (he y)
  obtain ⟨x₀, x₁, h₀, h₁, _, hd⟩ := exists_weak_branch_graph_derivative J A W hφ hE hLift'
  refine ⟨x₀, x₁, h₀, h₁, fun y => ?_⟩
  have h := congrArg (fun x : X => ⟪x, y⟫_ℝ) hd
  change ⟪W x₀ + A x₁, y⟫_ℝ = ⟪E₁ • J.adjoint u + E • J.adjoint d, y⟫_ℝ at h
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    J.adjoint_inner_left, J.adjoint_inner_left] at h
  exact (congrArg₂ (· + ·) (continuousLinearMapOfBilin_apply V x₀ y)
    (hB.continuousLinearEquivOfBilin_apply x₁ y)).symm.trans h

end

end C187
