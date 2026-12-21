/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.RegularKernel
public import LeanPool.LiYau.Operator.Manifold

/-! # Smooth spacetime dependence of the heat row in L² -/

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

omit [I.Boundaryless] in
theorem WeakRegular.evaluation (q : WeakRegular μ V) (w : H₂) (j : 0 < t) (x : X) :
    ContMDiffAt P 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × X => inner ℝ w (K.row z.1 z.2)) (t,x) := by
  obtain ⟨u,h,r,_⟩ := (D₁).heat_weak w
  obtain ⟨g,a,c⟩ := q (t+1) (by linarith) u
    (h.restrict isOpen_Ioo isOpen_univ Ioo_subset_Ioi_self Subset.rfl)
  have i : t ∈ Ioo 0 (t+1) := ⟨j,by linarith⟩
  apply (c t i x).self_of_nhds.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (isOpen_Ioo.mem_nhds i)] with z hz
  have b := continuous_slice isOpen_Ioo hz ((D₁).heat_continuous w)
    (w:=g) (fun y => (c _ hz y).time.continuousAt)
    (a.mono fun s hs k => (hs k).trans (r s).symm)
  have l := K.pair_version (Lp.memLp w) hz.1
  rw [Lp.toLp_coeFn] at l
  have d := Measure.eq_of_ae_eq (b.symm.trans l)
    (show CMDiff ∞ (g z.1) from fun y => (c _ hz y).space).continuous
    (K.pair_continuous hz.1 (Lp.memLp w).coeFn_toLp)
  exact (K.pair_eq (v:=w) hz.1 z.2 (EventuallyEq.refl _ _)).symm.trans (congrFun d z.2).symm

theorem WeakRegular.strong_row (q : WeakRegular μ V) (j : 0 < t) (x : X) :
    ContMDiffAt P 𝓘(ℝ,H₂) ∞ (fun z : ℝ × X => K.row z.1 z.2) (t,x) :=
  OperatorSmooth.hilbert (s:=Ioi 0 ×ˢ univ) (isOpen_Ioi.prod isOpen_univ)
    (fun w z hz => q.evaluation B K w hz.1 z.2) ⟨j,mem_univ _⟩

end
end LiYau.VectorForm
