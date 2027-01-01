/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ChartCaloric
public import LeanPool.LiYau.Vector.ChartAccess
public import LeanPool.LiYau.Vector.DGDimensions

/-! # Transporting the DG interior estimate through a volume chart -/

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
variable {A : ι → X → ℝ}
variable [Fintype ι] [LocallyCompactSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem DensityChart.interior_of_extension {β : Type*} [Fintype β]
    {W : ι ⊕ β → Field J E} {U : Set E} (h : DensityChart I μ ν e (fun _ => 1))
    (a : ChartFields V Y e) (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (o : IsOpen U) (s : U ⊆ e.target) (i : x ∈ e.source) (j : e x ∈ U)
    (k : Agrees Y W U) (w : Accessible W)
    (d : InteriorAt W (euclideanCorrection W) (e x)) : InteriorAt V A x := by
  obtain ⟨r,p,l⟩ := (h.carry_out a k s).window w o j
  obtain ⟨q,C,f,g,m⟩ := d
  refine ⟨min q (r/4),C,by positivity,g,?_⟩
  have t := e.continuousAt i
  filter_upwards [e.open_source.mem_nhds i,t.eventually l,t.eventually m,
    t.eventually (o.mem_nhds j)] with y hy L M J'
  intro T R P Q u c n S H'
  have map (z) (v : z ∈ travelCylinder W T (e y) (2*R)) :
      z.2 ∈ U ∧ (z.1,e.symm z.2) ∈ travelCylinder V T y (2*R) := by
    obtain ⟨a',b'⟩ := L z.2 (lt_of_le_of_lt (show duration W (e y) z.2 ≤ 2*R from v.2)
      (by linarith [(le_min_iff.mp Q).2]))
    rw [e.left_inv hy] at b'
    exact ⟨a',v.1,b'.trans v.2⟩
  have D := h.pull_caloric a b (S:=travelCylinder W T (e y) (2*R))
    (fun z v => ⟨s (map z v).1,(map z v).2⟩) c
  have B := M T R P (le_min_iff.mp Q).1 _
    ((k.caloric o (k.correction o) (fun z v => (map z v).1) (fun s => u s ∘ e.symm)).mpr D)
    (fun z v => n _ (map z v).2) S H'
  have v : (S,y) ∈ travelCylinder V T y (2*R) := by
    refine ⟨⟨by nlinarith [H'.1],by nlinarith [H'.2]⟩,?_⟩
    exact (Travel.refl V y).lower.trans (by positivity)
  have F : CMDiffAt ∞ (u S) (e.symm (e y)) := by
    rw [e.left_inv hy]
    exact (c.joint v).space
  rw [k.first J'] at B
  simpa only [h.pull_test a (s J') F,Function.comp_apply,e.left_inv hy] using B


variable [PreconnectedSpace X] [Nontrivial E]

/-- The Euclidean model family with an extra index for each chart coordinate. -/
abbrev chartFamily (E ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  paddedFamily E (ι ⊕ Fin (Module.finrank ℝ E))

theorem SmoothDensity.dg (h : SmoothDensity I μ ν)
    (b : ∀ i, CMDiff ∞ (A i) ∧ Adjoint μ (V i) (A i))
    (a : Accessible V) (m : ∀ y, BracketRank V y)
    (g : DGInput (E × (ℝ × ℝ)) (chartFamily E ι)) (x : X) :
    InteriorAt V A x := by
  obtain ⟨F,u,v⟩ := h.volume_chart x
  obtain ⟨e,Y,h',i,c⟩ := u.fields v V
  obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source i))
  let D := Module.finBasis ℝ E
  obtain ⟨W,_,k,w,f⟩ := h'.extension c a m D D.span_eq (half_pos p)
    (z:=e x) (by rwa [mul_div_cancel₀ _ two_ne_zero])
  exact h'.interior_of_extension c b isOpen_ball
    ((ball_subset_ball (half_le_self p.le)).trans s) i (mem_ball_self (half_pos p)) f w
      (dg_dimensions w k.rank g (e x))

end
end LiYau.VectorForm
