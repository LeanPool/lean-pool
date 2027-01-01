/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.HeatInitial

/-! # The initial Dirac trace on moving tests -/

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
variable {w : ℝ → X → ℝ} {x : X}
include B K

omit [I.Boundaryless] in
theorem moving_initial (c : ContMDiff P 𝓘(ℝ, ℝ) ∞ w.uncurry) (k : HasCompactSupport w.uncurry)
    (x : X) : Tendsto (fun t => ∫ y, p t x y * w t y ∂μ) (𝓝[>] 0) (𝓝 (w 0 x)) := by
  let U := Prod.snd '' tsupport w.uncurry
  have r : IsCompact U := k.image continuous_snd
  have a (t : ℝ) : CMDiff ∞ (w t) :=
    fun y => (c (t,y)).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have b (t : ℝ) : HasCompactSupport (w t) :=
    HasCompactSupport.of_support_subset_isCompact r fun y hy =>
      ⟨(t,y),subset_tsupport w.uncurry hy,rfl⟩
  have l (t : ℝ) := (a t).continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) (b t)
  obtain ⟨C,j,h⟩ := heat_initial B K (a 0) (b 0)
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,m,u⟩ := Metric.uniformContinuous_iff.mp
    (k.uniformContinuous_of_continuous c.continuous) (ε/2) (half_pos e)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds m),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0 < ε/2/C))] with t ht ht₁ ht₂
  have i : 0 < t := ht
  have g (y : X) : |(w t - w 0) y| ≤ ε/2 := by
    have d : dist (t,y) (0,y) < δ := by
      simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos i,m] using (show t < δ from ht₁)
    simpa [Real.dist_eq,Function.uncurry] using (u d).le
  have v := K.pair_bound ((l t).sub (l 0)) g i x
  simp only [Pi.sub_apply,mul_sub] at v
  erw [integral_sub ((K.mem i x).integrable_mul (l t))
    ((K.mem i x).integrable_mul (l 0))] at v
  rw [Real.dist_eq]
  simp only [Pi.mul_apply] at v
  refine (abs_sub_le _ (∫ y, p t x y * w 0 y ∂μ) _).trans_lt ?_
  have p := (lt_div_iff₀ j).mp (show t < ε/2/C from ht₂)
  linarith [h t i x]

end
end LiYau.VectorForm
