/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.OpenWeak
public import LeanPool.LiYau.Vector.HormanderAll

/-! # Local weak Li–Yau and the complete Hörmander heat kernel -/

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
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : Measure E} {e : OpenPartialHomeomorph X E} {ρ : E → ℝ}
variable [ν.IsAddHaarMeasure] [LocallyCompactSpace X] [SecondCountableTopology X]

variable [I.Boundaryless] [PreconnectedSpace X]

namespace SmoothDensity
variable [Nontrivial X] (h : SmoothDensity I μ ν)

theorem local_weak_hormander (b : ∀ x, BracketRank V x) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    ControlDistance W ∧ SubunitDistance W ∧ LocalEstimate W A ∧
      LocalComparison W A ∧ LocalWeakEstimate μ W A := by
  let A := h.correction V
  have a := (h.localFlows V).accessible b
  have d := a.control
  have g := h.local_hormander b
  have m := h.correction_spec V
  let F := fun w : Word ι => (w.eval V).val
  have el (i) : F (.leaf i) = (V i).val := rfl
  have eb (u v) : F (.bracket u v) = VectorField.mlieBracket I (F u) (F v) := rfl
  let _ := h.locallyFinite
  let _ := h.full
  let _ := h.nontrivial_model
  let _ := a.metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have l : ControlDistance W := d
  have z : LocalEstimate W A := g.2.2.1
  have h₀ : SmoothDensity I μ ν := by
    intro x
    obtain ⟨e,ρ,d,k⟩ := h x
    obtain ⟨f,g,s,p,r⟩ := d
    exact ⟨e,ρ,⟨f,g,s,p,r⟩,k⟩
  have m₀ : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (W i) (A i) := m
  have b₀ : ∀ x, BracketRank W x := by
    have e (w : Word ι) : (w.eval W).val = F w := by
      induction w with
      | leaf i => exact (el i).symm
      | bracket u v i j => rw [eb,← i,← j];rfl
    intro x
    obtain ⟨w,c⟩ := b x
    refine ⟨w,?_⟩
    simp_rw [e]
    exact c
  exact ⟨l,g.1,z,z.comparison l,h₀.local_weak m₀ b₀ l g.1 z⟩

theorem complete_smooth_kernel (b : ∀ x, BracketRank V x) :
    let A := h.correction V
    letI := h.locallyFinite
    letI := ((h.localFlows V).accessible b).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    CompleteSpace X → SubunitDistance W ∧ WeakRegular μ W ∧
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p, (dirichlet μ W (adjointsOf B)).Kernel p ∧ SmoothKernel I p := by
  let _ := h.nontrivial_model
  let _ := h.locallyFinite
  let _ := h.full
  let A := h.correction V
  have a := h.correction_spec V
  have f := h.localFlows V
  have e := f.subunit b
  have q := (h.bracket_hypoelliptic b).weak_regular (fun i => (a i).2)
  let _ := (f.accessible b).metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  have w : SubunitDistance W := e
  have t : WeakRegular μ W := q
  have B : ∀ i, Adjoint μ (W i) (A i) := fun i => (a i).2
  intro _ _ j
  obtain ⟨p,K,_⟩ := t.kernel B w
  exact ⟨w,t,B,p,K,t.smooth_kernel B K⟩

end SmoothDensity
end VectorForm
end
end LiYau
