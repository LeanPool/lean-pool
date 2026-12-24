/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import LeanPool.LiYau.Vector.Core

/-! # Measure determination by smooth tests and the energy identity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
private theorem approx {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f g : X → ℝ} (ν : Measure X) [IsFiniteMeasure ν] (c : Continuous f)
    (k : HasCompactSupport f) (p : Continuous g) (q : HasCompactSupport g)
    {ε : ℝ} (e : ∀ x, |g x - f x| < ε) :
    |(∫ x, g x ∂ν) - ∫ x, f x ∂ν| ≤ ε * ν.real univ := by
  rw [← integral_sub (p.integrable_of_hasCompactSupport q)
    (c.integrable_of_hasCompactSupport k),← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => (e x).le)

theorem smooth_ext (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
    [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
    {ν ρ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (e : ∀ g : X → ℝ, CMDiff ∞ g → HasCompactSupport g →
      (∫ x, g x ∂ν) = ∫ x, g x ∂ρ) : ν = ρ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have t : Tendsto (fun ε : ℝ => ε * (ν.real univ + ρ.real univ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α := ℝ) (x := 𝓝 0))
      (s := Ioi 0)).mul_const (ν.real univ + ρ.real univ)
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with ε h
  obtain ⟨g,r,s⟩ := f.continuous.exists_contMDiff_approx I ⊤
    (ε:=fun _ => ε) continuous_const (fun _ => h)
  have k : HasCompactSupport (g : X → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport.isCompact
      (s.trans subset_closure)
  have l := g.contMDiff
  have b : ∀ x, |g x - f x| < ε := fun x => by simpa [Real.dist_eq] using r x
  have w := e _ l k
  rw [mul_add]
  apply (abs_sub_le _ (∫ x, g x ∂ν) _).trans
  rw [abs_sub_comm (∫ x, f x ∂ν)]
  apply add_le_add (approx ν f.continuous f.hasCompactSupport l.continuous k b)
  rw [w]
  exact approx ρ f.continuous f.hasCompactSupport l.continuous k b

omit [MeasurableSpace X] [BorelSpace X]
theorem horizontalPair_nonneg (V : ι → Field I X) (f : X → ℝ) (x : X) :
    0 ≤ horizontalPair V f f x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem horizontalPair_support (V : ι → Field I X) (g : X → ℝ)
    (k : HasCompactSupport f) : HasCompactSupport (horizontalPair V f g) := by
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro x hx
  by_contra H
  have i : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp H
  apply hx
  unfold horizontalPair
  apply Finset.sum_eq_zero
  intro j _
  rw [horizontal_congr _ i]
  simp [horizontal,mvfderiv_zero]

theorem horizontalPair_test (V : ι → Field I X) (a : CMDiff ∞ f)
    (b : CMDiff ∞ g) (x : X) :
    g x * horizontalPair V f f x =
      horizontalPair V f (f*g) x - 2⁻¹ * horizontalPair V (f*f) g x := by
  unfold horizontalPair
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [horizontal_mul _ a b,horizontal_mul _ a a]
  ring
end VectorForm
end
end LiYau
