/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SmoothODE
public import LeanPool.LiYau.Vector.ChartTravel
public import LeanPool.LiYau.Vector.SliceMotion

/-! # Constructing local smooth flows in manifold charts -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
namespace LiYau.VectorForm
noncomputable section
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
local notation "J" => 𝓘(ℝ,E)
variable {ι : Type*} {V : ι → Field I X} {Y : ι → Field 𝓘(ℝ, E) E} {x : X} {z : E}
open VectorField
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)
local notation "T" => 𝓘(ℝ,ℝ)
local notation "P" => ModelWithCorners.prod T I

omit [BorelSpace X] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem DensityChart.flow (h : DensityChart I μ ν e ρ) (a : ChartFields V Y e)
    (b : x ∈ e.source) (i : ι) :
    ∃ F : ℝ × X → X, (∀ y, F (0,y) = y) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),x), ContMDiffAt P I ∞ F p ∧
        HasMFDerivAt T I (fun t => F (t,p.2)) p.1
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((V i).val (F (p.1,p.2)))) := by
  classical
  let _ := FiniteDimensional.completeSpace ℝ E
  let v : E → E := (Y i).val
  have c : ContDiff ℝ ∞ v := contMDiff_vectorSpace_iff_contDiff.mp (Y i).property
  obtain ⟨G,d,g⟩ := SmoothODE.flow v c (e x)
  let A := fun p : ℝ × X => (p.1,e p.2)
  let F := fun p : ℝ × X => if p.2 ∈ e.source then e.symm (G (A p)) else p.2
  have k (p : ℝ × X) (j : p.2 ∈ e.source) : ContMDiffAt P 𝓘(ℝ,ℝ × E) ∞ A p :=
    contMDiffAt_fst.prodMk_space ((h.forward _ j).comp _ contMDiffAt_snd)
  have m := (k (0,x) b).continuousAt
  have t : ContinuousAt (G ∘ A) (0,x) :=
    g.self_of_nhds.1.continuousAt.comp (f:=A) m
  have u : (G ∘ A) (0,x) ∈ e.target := by
    simp only [Function.comp_apply,A,d]
    exact e.map_source b
  refine ⟨F,fun y => ?_,?_⟩
  · by_cases j : y ∈ e.source
    · simp [F,A,j,d,e.left_inv j]
    simp [F,j]
  filter_upwards [m.eventually g,t.eventually (e.open_target.mem_nhds u),
    continuousAt_snd.eventually (e.open_source.mem_nhds b)] with p q l j
  constructor
  · have C := (h.inverse _ l).comp p (q.1.contMDiffAt.comp p (k p j))
    apply C.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (e.open_source.mem_nhds j)] with z w
    change z.2 ∈ e.source at w
    simp [F,w,Function.comp_def]
  change p.2 ∈ e.source at j
  have Z (s : ℝ) : F (s,p.2) = e.symm (G (s,e p.2)) := by simp [F,A,j]
  suffices B : ∀ γ : ℝ → X, γ = (fun s => e.symm (G (s,e p.2))) →
      HasMFDerivAt T I γ p.1 ((1 : ℝ →L[ℝ] ℝ).smulRight ((V i).val (γ p.1))) from
    B _ (funext Z)
  intro γ u'
  subst γ
  apply (HasMFDerivAt.comp p.1 (g:=e.symm) (f:=fun s => G (s,e p.2))
    ((h.inverse _ l).mdifferentiableAt (by simp)).hasMFDerivAt
    q.2.hasFDerivAt.hasMFDerivAt).congr_mfderiv
  ext1
  change mfderiv J I e.symm (G (A p)) ((1:ℝ) • v (G (A p))) = (1:ℝ) • _
  rw [one_smul,one_smul]
  exact h.inverse_push a l i

omit [BorelSpace X] in
theorem SmoothDensity.flows [Finite ι] [Nontrivial E] (h : SmoothDensity I μ ν)
    (V : ι → Field I X) : LocalFlows V := by
  intro i x
  obtain ⟨e,g,b⟩ := h.volume_chart x
  obtain ⟨F,Y,l,j,a⟩ := g.fields b V
  exact l.flow a j i

end
end LiYau.VectorForm
