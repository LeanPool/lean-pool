/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Causal

/-! # The fundamental solution with pole at time zero -/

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

omit [I.Boundaryless] in
theorem causal_test (c : ContMDiff P 𝓘(ℝ, ℝ) ∞ w.uncurry) (k : HasCompactSupport w.uncurry)
    (x : X) : Integrable (adjointTest V A w * causal p x) Ω := by
  obtain ⟨r,h⟩ := (k.image continuous_fst).isBounded.subset_closedBall (0:ℝ)
  let U := Icc (-|r|) |r| ×ˢ (univ : Set X)
  have a : HasCompactSupport (adjointTest V A w) :=
    HasCompactSupport.of_support_subset_isCompact k.isCompact adjoint_support
  have b := adjoint_continuous B c
  obtain ⟨C,d⟩ := a.exists_bound_of_continuous b
  have l : IntegrableOn (causal p x) U Ω :=
    (causal_mass B K x _ _ (by linarith [abs_nonneg r])).1
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero
    (s:=U) (l.bdd_mul b.aestronglyMeasurable (Eventually.of_forall d))
  intro z hz
  have e : adjointTest V A w z = 0 := by
    by_contra q
    have t := h (show z.1 ∈ Prod.fst '' tsupport w.uncurry from ⟨z,adjoint_support q,rfl⟩)
    rw [mem_closedBall,Real.dist_eq,sub_zero] at t
    exact hz ⟨abs_le.mp (t.trans (le_abs_self _)),mem_univ _⟩
  rw [e,zero_mul]

omit [I.Boundaryless] in
theorem fundamental (c : ContMDiff P 𝓘(ℝ, ℝ) ∞ w.uncurry) (k : HasCompactSupport w.uncurry)
    (x : X) : (∫ z, (adjointTest V A w * causal p x) z ∂Ω) = -w 0 x := by
  let F := fun t => if 0 < t then ∫ y, p t x y * w t y ∂μ else w 0 x
  let G := fun t => ∫ y, (adjointTest V A w * causal p x) (t,y) ∂μ
  have i := causal_test B K c k x
  have d : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,show F 0 = w 0 x by simp [F]]
    apply (moving_initial B K c k x).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_left (show 0 < t from ht)).symm
  have a (t) (j : t ∈ Ioi (0:ℝ)) : HasDerivAt F (G t) t := by
    have l : 0 < t := j
    simp only [G,Pi.mul_apply,causal,ite_eq_left l]
    apply (moving_test B K c k l x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds l] with s hs
    exact ite_eq_left hs
  have m : Tendsto F atTop (𝓝 0) := by
    obtain ⟨r,h⟩ := (k.image continuous_fst).bddAbove
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop r,eventually_gt_atTop (0:ℝ)] with t ht p
    have z (y : X) : w t y = 0 :=
      image_eq_zero_of_notMem_tsupport (f:=w.uncurry) (x:=(t,y))
        fun j => ht.not_ge (h ⟨_,j,rfl⟩)
    simp [F,p,z]
  rw [integral_prod _ i,← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi (0:ℝ))
    (fun t ht => by simp [causal,show ¬0 < t from ht])]
  simpa only [F,lt_self_iff_false,ite_false,zero_sub] using
    integral_Ioi_of_hasDerivAt_of_tendsto d a i.integral_prod_left.integrableOn m

end
end LiYau.VectorForm
