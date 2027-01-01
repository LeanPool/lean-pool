/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.StrongRow
public import LeanPool.LiYau.Vector.KernelSmooth

/-! # Joint smoothness of the heat kernel by the half-time identity -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet
variable (B : ∀ i, Adjoint μ (V i) (A i))
  {p : ℝ → X → X → ℝ} (K : (dirichlet μ V (adjointsOf B)).Kernel p)
  [I.Boundaryless] {s t : ℝ}
local notation "H₂" => Lp ℝ 2 μ
local notation "D₁" => (dirichlet μ V (adjointsOf B))
local notation "d₁" => (dominant (adjointsOf B))
variable {T : ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 μ}
local notation "L" => Ioo (0:ℝ) T
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "J" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (I.prod I)
include B K

theorem WeakRegular.smooth_kernel (q : WeakRegular μ V) : SmoothKernel I p := by
  intro t j x y
  have a : ContMDiffAt J 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × X × X => z.1 / 2) (t,x,y) :=
    (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.div_const (2:ℝ))).comp _ contMDiffAt_fst
  have b : ContMDiffAt J P ∞ (fun z : ℝ × X × X => (z.1/2,z.2.1)) (t,x,y) :=
    a.prodMk (contMDiffAt_fst.comp _ contMDiffAt_snd)
  have c : ContMDiffAt J P ∞ (fun z : ℝ × X × X => (z.1/2,z.2.2)) (t,x,y) :=
    a.prodMk (contMDiffAt_snd.comp _ contMDiffAt_snd)
  have l := (q.strong_row B K (half_pos j) x).comp (t,x,y) b
  have r := (q.strong_row B K (half_pos j) y).comp (t,x,y) c
  have d : ContMDiff 𝓘(ℝ,H₂ × H₂) 𝓘(ℝ,ℝ) ∞ (fun z : H₂ × H₂ => inner ℝ z.1 z.2) :=
    contDiff_inner.contMDiff
  apply ((d _).comp (t,x,y) (l.prodMk_space r)).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,x,y)).eventually (lt_mem_nhds j)] with z hz
  exact ((K.row_inner (half_pos hz) (half_pos hz) z.2.1 z.2.2).trans
    (by rw [add_halves])).symm

end
end LiYau.VectorForm
