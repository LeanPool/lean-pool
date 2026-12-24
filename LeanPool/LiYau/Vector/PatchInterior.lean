/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import LeanPool.LiYau.Vector.PatchBalls
public import LeanPool.LiYau.Vector.DGUniform

/-! # Transferring the local DG estimate from an extended system -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {V : ι → Field I X} {W : ι ⊕ β → Field I X} {U : Set X} {x : X}


variable [Fintype ι] [Fintype β] {A : ι → X → ℝ} {B : ι ⊕ β → X → ℝ}

/-- The cylinder before choosing the travel time as ambient metric. -/
def travelCylinder (V : ι → Field I X) (t : ℝ) (y : X) (R : ℝ) :=
  Icc (t-R^2) t ×ˢ {z | duration V y z ≤ R}

/-- A uniform interior gradient bound near a point for small travel cylinders. -/
def InteriorAt (V : ι → Field I X) (A : ι → X → ℝ) (x : X) :=
  ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ t R : ℝ, 0 < R → R ≤ r →
    ∀ u : ℝ → X → ℝ, Caloric V A u (travelCylinder V t y (2*R)) →
      (∀ q ∈ travelCylinder V t y (2*R), 0 ≤ u q.1 q.2) →
      ∀ s ∈ Ioo (t - R^2/4) (t - R^2/16),
        u s y + R * (∑ i, |horizontal (V i) (u s) y|) ≤ C * u t y

theorem ControlDistance.localInterior (h : ControlDistance V) (b : ∀ x, InteriorAt V A x) :
    LocalInterior V A := by
  have e (t : ℝ) (y : X) (R : ℝ) : travelCylinder V t y R = cyl t y R := by
    have j (z : X) : duration V y z = dist y z := (h y z).csInf_eq (h y z).nonempty
    unfold travelCylinder cyl
    congr 1
    ext z
    simp only [mem_ofPred_eq,mem_closedBall,j,dist_comm z]
  intro x
  obtain ⟨r,C,p,q,k⟩ := b x
  obtain ⟨T,l,o,i⟩ := _root_.mem_nhds_iff.mp k
  refine ⟨T,r,C,o,i,p,q,fun y j => ?_⟩
  have g := l j
  simp only [mem_ofPred_eq,e] at g
  exact g

variable [PreconnectedSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [FiniteDimensional ℝ E]

theorem Agrees.interior (h : Agrees V W U) (v : Accessible V) (w : Accessible W)
    (o : IsOpen U) (i : x ∈ U) (b : ∀ y ∈ U, ∀ j, B (.inl j) y = A j y)
    (d : InteriorAt W B x) : InteriorAt V A x := by
  obtain ⟨a,p,l⟩ := h.balls v w o i
  obtain ⟨r,C,q,j,k⟩ := d
  refine ⟨min r (a/4),C,by positivity,j,?_⟩
  filter_upwards [l,k,o.mem_nhds i] with y m n f
  intro t R g u z c s T L
  obtain ⟨e,sub⟩ := m (2*R) (by linarith [(le_min_iff.mp u).2])
  have eq : travelCylinder W t y (2*R) = travelCylinder V t y (2*R) := by
    unfold travelCylinder
    rw [e]
  have z' := n t R g (le_min_iff.mp u).1 z
  rw [eq,h.caloric (D:=travelCylinder V t y (2*R)) o b (fun _ i => sub i.2)] at z'
  have r' := z' c s T L
  rwa [h.first f] at r'

end
end LiYau.VectorForm
