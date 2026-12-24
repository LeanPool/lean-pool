/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import LeanPool.LiYau.Lie.Form
public import LeanPool.LiYau.Form.JumpTest

/-! # The carré du champ on the smooth horizontal core -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace FormData.IsDirichlet
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {a b : F}
variable [FiniteDimensional ℝ E] [SecondCountableTopology X] [LocallyCompactSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace HorizontalForm
variable (B : HorizontalForm D V)
include B

theorem gamma_core (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    h.localGamma d f =ᵐ[μ] horizontalPair V f f := by
  obtain ⟨a,e⟩ := B.mem _ c k
  refine (h.localGamma_global d e).trans ?_
  apply ae_eq_of_integral_contMDiff_smul_eq I (h.formGamma_integrable d a).locallyIntegrable
    (horizontalPair_continuous V c c).locallyIntegrable
  intro g i j
  obtain ⟨b,r⟩ := B.mem _ i j
  obtain ⟨w,l⟩ := B.mem _ (c.mul c) k.mul_right
  obtain ⟨y,q⟩ := B.mem _ (c.mul i) k.mul_right
  obtain ⟨M,hM⟩ := k.exists_bound_of_continuous c.continuous
  obtain ⟨N,hN⟩ := j.exists_bound_of_continuous i.continuous
  have u : ∀ᵐ x ∂μ, |D.j a x| ≤ M := by
    filter_upwards [e] with x hx
    rw [hx]; exact hM x
  have v : ∀ᵐ x ∂μ, |D.j b x| ≤ N := by
    filter_upwards [r] with x hx
    rw [hx]; exact hN x
  have z := h.gamma_bounded_test d (a₂:=w) (y:=y) u v (by
    filter_upwards [l,e] with x hx hy
    rw [hx,hy,sq]; rfl) (by
    filter_upwards [q,e,r] with x hx hy hz
    rw [hx,hy,hz]; rfl)
  rw [B.energy (c.mul c) k.mul_right i j l r,B.energy c k (c.mul i) k.mul_right e q] at z
  have E' : (∫ x, g x • h.formGamma d a x ∂μ) = ∫ x, h.formGamma d a x * D.j b x ∂μ := by
    apply integral_congr_ae
    filter_upwards [r] with x hx
    rw [hx,smul_eq_mul,mul_comm]
  simp_rw [E',smul_eq_mul,horizontalPair_test V c i]
  have A := (horizontalPair_continuous V c (c.mul i)).integrable_of_hasCompactSupport
    (μ:=μ) (horizontalPair_support V _ k)
  have C := (horizontalPair_continuous V (c.mul c) i).integrable_of_hasCompactSupport
    (μ:=μ) (horizontalPair_support V _ k.mul_right)
  rw [integral_sub A (C.const_mul _),integral_const_mul]
  linarith

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
