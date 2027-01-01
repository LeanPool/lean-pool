/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.StepKernel
public import LeanPool.LiYau.Vector.BracketJoint
public import LeanPool.LiYau.Vector.BracketGap

/-! # All-time compact Li–Yau and optimal spectral decay with transverse symmetries -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
variable {α : Type*} [Fintype α] {Z : α → Field I X} {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X} {A : ι → X → ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
  (s : SmoothDensity I μ ν)
include s

variable [I.Boundaryless] [CompactSpace X] [Nontrivial X] [PreconnectedSpace X]
open FormData.IsDirichlet
open Bochner
omit [Fintype α] in
theorem SmoothDensity.compact_step_two [Finite α] (b : ∀ x, StepTwo V x)
    (z : ∀ x, FullRank (Sum.elim V Z) x) (t : Symmetries V (s.correction V) Z) :
    let A := s.correction V
    letI := s.locallyFinite
    letI := ((s.localFlows V).accessible (fun x => (b x).bracket)).metric
    let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
    SubunitDistance W ∧
      ∃ B : ∀ i, Adjoint μ (W i) (A i),
        ∃ p δ M, SmoothKernel I p ∧ 1 ≤ δ ∧ 0 < M ∧ Estimates B p δ M ∧
          ∃ r : ℝ, (form μ W).positiveSpectrum = smoothSpectrum W A ∧
            IsLeast (smoothSpectrum W A) r ∧
            IsGreatest ((dirichlet μ W (adjointsOf B)).formRates (dominant (adjointsOf B)) p) r ∧
            IsGreatest (smoothRates W μ p) r := by
  let _ := Fintype.ofFinite α
  let _ := s.nontrivial_model
  let _ := s.locallyFinite
  let _ := s.full
  have a := s.correction_spec V
  have h := fun x => (b x).bracket
  obtain ⟨w,q,B,p,K,c⟩ := s.compact_smooth_kernel h
  let _ := ((s.localFlows V).accessible h).metric
  let W : ι → Field I X := fun i => ⟨(V i).val,(V i).property⟩
  let U : α → Field I X := fun i => ⟨(Z i).val,(Z i).property⟩
  have g : SmoothDensity I μ ν := by
    intro x
    obtain ⟨e,ρ,⟨r,j,u,v,l⟩,i⟩ := s x
    exact ⟨e,ρ,⟨r,j,u,v,l⟩,i⟩
  obtain ⟨C,R,δ,d,l,i,o⟩ := g.step_kernel (V:=W) (Z:=U) B b z t (fun j => (a j).1) w K c.rows
  have m := w.intrinsic (adjointsOf B)
  have y := zero_lt_one.trans_le i
  obtain ⟨⟨M,j,f⟩,r,k,u⟩ := Kernel.compact_abstract _ _ m K d.le l y one_pos
    (fun t' h _ => o t' h)
  obtain ⟨e,_⟩ := q.gap B K w
  rw [e] at k
  refine ⟨w,B,p,δ,M,c,i,j,q.estimates B K f (fun _ _ _ a => intrinsic_compact_LY _ _ m K y f a),
    r,e,k,u,?_⟩
  have E' := smooth_rates_of_pair B K (fun t ht f c =>
    q.pair B K ht (c.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
  rwa [E']

end
end LiYau.VectorForm
