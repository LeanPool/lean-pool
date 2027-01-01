/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.SliceExtend

/-! # Local accessibility by the maximal reachable slice argument -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E} {u w : E} {ψ : E → X}
open VectorField
local notation "J" => 𝓘(ℝ,E)
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)
local notation "T" => 𝓘(ℝ,ℝ)
local notation "K" => ModelWithCorners.prod T I
variable {F : ℝ × X → X} {L : E →L[ℝ] ℝ} {R : E →L[ℝ] E}

theorem Slice.maximal [I.Boundaryless] (V : ι → Field I X) (x : X) (p : 0 < r) :
    ∃ P, Slice V x r P ∧ ∀ Q, P < Q → ¬Slice V x r Q := by
  classical
  let D (n : ℕ) := ∃ P : Submodule ℝ E, Slice V x r P ∧ Module.finrank ℝ P = n
  let N := Nat.findGreatest D (Module.finrank ℝ E)
  have m : D N := Nat.findGreatest_spec (Submodule.finrank_le (⊥ : Submodule ℝ E))
    ⟨_,Slice.start V x p,rfl⟩
  obtain ⟨P,h,e⟩ := m
  refine ⟨P,h,fun Q l j => ?_⟩
  have b : Module.finrank ℝ Q ≤ N := Nat.le_findGreatest Q.finrank_le
    (show D (Module.finrank ℝ Q) from ⟨Q,j,rfl⟩)
  rw [← e] at b
  exact (Submodule.finrank_lt_finrank_of_lt l).not_ge b

theorem LocalFlows.full [I.Boundaryless] (h : LocalFlows V)
    (b : ∀ y, BracketRank V y) (x : X) (p : 0 < r) : Slice V x r ⊤ := by
  obtain ⟨P,l,m⟩ := Slice.maximal V x p
  suffices e : P = ⊤ by rwa [← e]
  obtain ⟨s,u,ψ,j,a,d,c,k⟩ := l
  apply slice_top a c d (b (ψ u))
  intro i
  filter_upwards [eventually_eventually_nhds.mpr c,eventually_eventually_nhds.mpr k]
    with z C K'
  intro w
  by_contra o
  obtain ⟨Q,l,t⟩ := Slice.extend h j w C K' i o
  exact m Q l t

/-- The small-time neighborhood conclusion of the Chow–Rashevskii
theorem, conditional only on joint smooth local ODE solvability. -/
theorem LocalFlows.accessible [I.Boundaryless] (h : LocalFlows V)
    (b : ∀ y, BracketRank V y) : Accessible V := by
  intro x r p
  simpa only [add_halves] using (h.full b x (half_pos p)).finish

theorem LocalFlows.subunit [I.Boundaryless] [PreconnectedSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (h : LocalFlows V) (b : ∀ y, BracketRank V y) :
    @SubunitDistance E H X ι _ _ _ I (h.accessible b).metric _ _ _ V :=
  (h.accessible b).subunit

end VectorForm
end
end LiYau
