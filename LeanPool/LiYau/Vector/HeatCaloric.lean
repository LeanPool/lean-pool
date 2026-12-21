/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Fundamental
public import LeanPool.LiYau.Vector.StrongRow

/-! # Classical heat evolution of smooth compact data -/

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
local notation "Ω" => Measure.prod (volume : Measure ℝ) μ
include B K

omit [μ.IsOpenPosMeasure] [I.Boundaryless] in
theorem heat_deriv_smooth (c : CMDiff ∞ f) (k : HasCompactSupport f)
    (j : 0 < t) (x : X) :
    HasDerivAt (fun s => ∫ y, p s x y * f y ∂μ)
      (∫ y, p t x y * laplace V A f y ∂μ) t := by
  obtain ⟨a,r⟩ := smooth_mem μ V c k
  have v : ⇑((form μ V).j a) =ᵐ[μ] f := r none
  have y := K.pair_derivative j x v
  have e := K.formRow_equation 0 j x a
  rw [(D₁).symm,by_parts V A B c k v] at e
  have b : ⇑((form μ V).j (K.formRow 0 t x)) =ᵐ[μ] p t x := by
    rw [K.j_formRow 0 j,K.rowD_zero]
    exact K.row_ae j x
  have l : inner ℝ ((form μ V).j a) ((form μ V).j (K.formRow 1 t x)) =
      ∫ y, p t x y * laplace V A f y ∂μ := by
    refine (neg_inj.mp e).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [b] with z hz
    rw [hz,mul_comm]
  rwa [l] at y

omit [I.Boundaryless] in
theorem heat_caloric (q : WeakRegular μ V) (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    Caloric V A (fun s x => ∫ y, p s x y * f y ∂μ) (Ioi 0 ×ˢ univ) := by
  have d := c.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) k
  rintro ⟨t,x⟩ ⟨i,_⟩
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (lt_mem_nhds (show 0 < t from i))]
    with ⟨s,z⟩ j
  change 0 < s at j
  constructor
  · apply (q.evaluation B K (d.toLp _) j z).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (s,z)).eventually (lt_mem_nhds j)] with w h
    exact K.pair_eq h w.2 d.coeFn_toLp
  have e := laplacian_pointwise B (q.pair B K j d)
    (K.pair_continuous j (laplace_mem V A B c k).coeFn_toLp)
    (K.laplacian_heat (generator V A B c k) j)
  exact (heat_deriv_smooth B K c k j z).deriv.trans (congrFun e z)


omit [μ.IsOpenPosMeasure] [I.Boundaryless] in
theorem diagonal_monotone (j : 0 < t) (l : t < s) (x : X) : p s x x ≤ p t x x := by
  have a := half_pos j
  have b := half_pos (j.trans l)
  have v := (D₁).heat_contract (s/2-t/2) (K.row (t/2) x)
  rw [← K.rowD_zero (t/2),K.rowD_heat _ a (by linarith : 0 < s/2-t/2),
    add_sub_cancel,K.rowD_zero,K.rowD_zero] at v
  have r := pow_le_pow_left₀ (norm_nonneg _) v 2
  rwa [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    K.row_inner b b,K.row_inner a a,add_halves,add_halves] at r

end
end LiYau.VectorForm
