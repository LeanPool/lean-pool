/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import LeanPool.LiYau.Smooth.Parameter

/-! # Smooth dependence of compact integrals with a continuous weight -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E F H J Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup J] [NormedSpace ℝ J]
  {I : ModelWithCorners ℝ J H} [TopologicalSpace Y] [ChartedSpace H Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → Y → F} {x : E} {y : Y}
variable [IsManifold I ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  {μ : Measure Y} {U : Set E} {K : Set Y} {w : Y → ℝ}

theorem compact_derivative (o : IsOpen U) (k : IsCompact K) (m : μ K ≠ ⊤)
    (b : Continuous w)
    (a : ∀ z ∈ U, ∀ y ∈ K, ContMDiffAt (𝓘(ℝ, E).prod I) 𝓘(ℝ, F) ∞ f.uncurry (z, y))
    (j : x ∈ U) :
    HasFDerivAt (fun z => ∫ y in K, w y • f z y ∂μ)
      (∫ y in K, w y • fderiv ℝ (fun z => f z y) x ∂μ) x := by
  have c (z) (hz : z ∈ U) (y) (hy : y ∈ K) : DifferentiableAt ℝ (fun r => f r y) z := by
    have i : ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod I) ∞ (fun r => (r,y)) z :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact (contMDiffAt_iff_contDiffAt.mp ((a z hz y hy).comp z i)).differentiableAt (by simp)
  have e (z) (hz : z ∈ U) (y) (hy : y ∈ K) :
      fderiv ℝ (fun r => w y • f r y) z = w y • fderiv ℝ (fun r => f r y) z :=
    ((c z hz y hy).hasFDerivAt.const_smul (w y)).fderiv
  have q : (∫ y in K, fderiv ℝ (fun r => w y • f r y) x ∂μ) =
      ∫ y in K, w y • fderiv ℝ (fun r => f r y) x ∂μ :=
    setIntegral_congr_fun k.measurableSet (e x j)
  rw [← q]
  apply hasFDerivAt_integral_of_continuousOn_fderiv (F:=fun r y => w y • f r y)
    (o.mem_nhds j) k k.measurableSet m Subset.rfl
  · rintro ⟨z,y⟩ ⟨hz,hy⟩
    exact ((b.comp continuous_snd).continuousAt.smul (a z hz y hy).continuousAt).continuousWithinAt
  · intro y hy z hz
    exact ((c z hz y hy).const_smul _).differentiableWithinAt
  apply ContinuousOn.congr (f:=fun p : E × Y =>
    w p.2 • fderiv ℝ (fun r => f r p.2) p.1)
  · rintro ⟨z,y⟩ ⟨hz,hy⟩
    exact ((b.comp continuous_snd).continuousAt.smul
      (smooth_partial (a z hz y hy)).continuousAt).continuousWithinAt
  rintro ⟨z,y⟩ ⟨hz,hy⟩
  exact e z hz y hy

end
end LiYau
