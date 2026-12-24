/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeakRegularity
public import LeanPool.LiYau.Vector.KernelEquation

/-! # Recovering smooth heat rows from weak regularity on strips -/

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
open FormData.IsDirichlet
variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] {A : ι → X → ℝ} (B : ∀ i, Adjoint μ (V i) (A i))
local notation "D" => adjointsOf B
local notation "hV" => dirichlet μ V D
variable [SigmaFinite μ]
local notation "dV" => dominant D

variable [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} {s t δ M : ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)
open FormData.IsDirichlet.HorizontalForm (smooth_bump)
variable [I.Boundaryless]
include B

omit [I.Boundaryless] [SigmaFinite μ] in
theorem WeakRegular.rows (q : WeakRegular μ V) (K : FormData.IsDirichlet.Kernel (hV) p) :
    SmoothRows I p := by
  intro x t j y
  have l : 0 < t+1 := by linarith
  obtain ⟨w,a,c⟩ := q _ l _ (K.row_weak x l).1
  let L := Ioo 0 (t+1)
  have i : t ∈ L := ⟨j,by linarith⟩
  have b : ContinuousOn w.uncurry (L ×ˢ univ) := fun z hz =>
    (c z.1 hz.1 z.2).self_of_nhds.continuousAt.continuousWithinAt
  have e : w.uncurry =ᶠ[𝓝 (t,y)] (fun s => p s x).uncurry := by
    filter_upwards [(continuous_fst.tendsto (t,y)).eventually (isOpen_Ioo.mem_nhds i)]
      with z hz
    exact congrFun (agree (u:=fun s => p s x) isOpen_Ioo (K.row_cont x) b a hz) z.2
  filter_upwards [c _ i y,e.eventuallyEq_nhds] with z hz he
  exact hz.congr_of_eventuallyEq he.symm

theorem WeakRegular.kernel [CompleteSpace X] (q : WeakRegular μ V)
    (e : SubunitDistance V) : ∃ p, FormData.IsDirichlet.Kernel (hV) p ∧ SmoothRows I p := by
  obtain ⟨p,K⟩ := kernel_exists B e (fun _ j => q.heat B j)
  exact ⟨p,K,q.rows B K⟩

omit [I.Boundaryless] [SigmaFinite μ] in
theorem WeakRegular.pair (q : WeakRegular μ V) (K : FormData.IsDirichlet.Kernel (hV) p)
    (j : 0 < t) (m : MemLp f 2 μ) :
    CMDiff ∞ (fun z => ∫ y, p t z y * f y ∂μ) := by
  obtain ⟨g,c,r⟩ := q.heat B j (m.toLp f)
  have e := Measure.eq_of_ae_eq (r.symm.trans (K.pair_version m j)) c.continuous
    (K.pair_continuous j m.coeFn_toLp)
  rwa [← e]

end VectorForm
end
end LiYau
