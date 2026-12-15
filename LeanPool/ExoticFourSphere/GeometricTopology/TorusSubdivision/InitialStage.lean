/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.GeometricTopology.TorusSubdivision.SimultaneousPlugs

/-! Each subdivision stage records the identified closed sets and the remaining cells. -/

namespace ExoticFourSphere

@[expose] public section

namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter
  _root_.ExoticFourSphere.GeometricTopology.Shrinking
  NestedDecomposition InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
noncomputable section

/-- Bookkeeping for the plugs to maintain agreement at the NEXT stage only. -/
abbrev IsMarker (S Flat Except : Set CompactifiedSpace) (x : CompactifiedSpace) :=
    x ∈ frontier S ∧ x ∈ Flat ∧ x ∉ Except

/-- Data for subdivision cell consisting of `chart`, `I`, `subdivision`, `region`, `profile`. -/
structure SubdivisionCell where
  /-- Chart of `SubdivisionCell`, of type `TorusChart`. -/
  chart : TorusChart
  /-- I of `SubdivisionCell`, of type `HeightInterval`. -/
  I : HeightInterval
  /-- Subdivision of `SubdivisionCell`, of type `IntervalSubdivision I`. -/
  subdivision : IntervalSubdivision I
  /-- Region of `SubdivisionCell`, of type `AttachingRegion`. -/
  region : AttachingRegion
  /-- Profile of `SubdivisionCell`, of type `RadiusProfile I`. -/
  profile : RadiusProfile I
  /-- Ball of `SubdivisionCell`, of type `Set CompactifiedSpace`. -/
  ball : Set CompactifiedSpace
  coordinateBall : CoordinateBall 4 ball
  region_subset : region.carrier ⊆ interior ball

namespace SubdivisionCell
variable (g : SubdivisionCell)

/-- Abbreviation for `g.chart.boundaryBand g.I.closedInterval`. -/
abbrev lateralBoundary := g.chart.boundaryBand g.I.closedInterval
/-- Abbreviation for `g.chart.region g.I.closedInterval`. -/
abbrev wholeBand := g.chart.region g.I.closedInterval
/-- Abbreviation for `g.chart.region g.subdivision.heightUnion`. -/
abbrev remainder := g.chart.region g.subdivision.heightUnion
/-- Abbreviation for `g.wholeBand ∩ x`. -/
abbrev identifiedPart (x : Set CompactifiedSpace) := g.wholeBand ∩ x

/-- The compatible with `wall`, `interior_disjoint`, `removed_subset`, `finite_heights`. -/
structure Compatible (g : SubdivisionCell) {S V : Set CompactifiedSpace} (b : CompactGraph S V)
    (G : Set CompactifiedSpace) : Prop where
  boundary_match (x y : SquareBoundary) (k) (v : k ∈ g.I.closedInterval)
    : b.rel (g.chart.map ((circlePoint x, y), k)) (g.region.attachingMap (x, g.profile.disk y v))
  wall : g.identifiedPart S ⊆ g.lateralBoundary
  interior_disjoint : Disjoint (interior g.region.carrier) V
  removed_subset : g.wholeBand \ g.remainder ⊆ G
  finite_heights : (Prod.snd '' ((solid ×ˢ g.subdivision.heightUnion) ∩ (g.chart.map ⁻¹' G))).Finite

/-- The heights at which the cell chart meets the given set in its solid-torus region. -/
def previousHeights (L : Set CompactifiedSpace) :=
    Prod.snd '' ((solid ×ˢ g.subdivision.heightUnion) ∩ (g.chart.map ⁻¹' L))

variable {g} {S V G : Set CompactifiedSpace} {b : CompactGraph S V} (p : g.Compatible b G)

lemma remainder_subset : g.remainder ⊆ g.wholeBand :=
    g.chart.region_mono g.subdivision.intervals_subset

lemma rest_compact : IsCompact g.remainder := g.chart.compact_region (IsCompact.of_isClosed_subset
  (isCompact_Icc (α := ℝ) (a := g.I.a) (b := g.I.z)) g.subdivision.run_closed
    g.subdivision.intervals_subset)

include p
lemma Compatible.mem_region {x y} (h : x ∈ g.lateralBoundary) (f : b.rel x y) :
    y ∈ g.region.carrier := by
  obtain ⟨⟨v, t⟩, ⟨i, d⟩, rfl⟩ := h
  let u := boundaryEquivSphere.symm ⟨v.1, (show v ∈ boundaryTorus from i).1⟩
  rw [b.unique_right f (p.boundary_match u v.2 t d)]; exact g.region.maps_into _

lemma Compatible.boundary_subset : g.lateralBoundary ⊆ S := by
  rintro _ ⟨x, ⟨v, i⟩, rfl⟩
  exact b.mem_source (p.boundary_match (boundaryEquivSphere.symm ⟨x.1.1,
    (show x.1 ∈ boundaryTorus from v).1⟩) x.1.2 x.2 i)

lemma Compatible.intersects_both : (S ∩ g.wholeBand).Nonempty ∧ (V ∩ g.region.carrier).Nonempty
  := by
  let x : BandSpace := ((circlePoint markedAngle, markedAngle), g.I.a)
  have v : g.chart.map x ∈ g.lateralBoundary := mem_image_of_mem _ (show x ∈ boundaryTorus ×ˢ _ from
    ⟨(mem_boundaryTorus _).mpr (norm_ring _), g.I.low⟩)
  obtain ⟨y, c⟩ := b.source_iff.mpr (p.boundary_subset v)
  exact ⟨⟨_, b.mem_source c, TorusChart.lip_sub _ v⟩, ⟨y, b.mem_target c, p.mem_region v c⟩⟩
end SubdivisionCell

/--
Data for subdivision stage consisting of `modelSet`, `ambientSet`, `identification`,
`connected`, `Index`.
-/
structure SubdivisionStage (f : AttachingRegion → Prop) where
  /-- Model set of `SubdivisionStage`, of type `Set CompactifiedSpace`. -/
  modelSet : Set CompactifiedSpace
  /-- Ambient set of `SubdivisionStage`, of type `Set CompactifiedSpace`. -/
  ambientSet : Set CompactifiedSpace
  /-- Identification of `SubdivisionStage`, of type `CompactGraph modelSet ambientSet`. -/
  identification : CompactGraph modelSet ambientSet
  connected : IsConnected ambientSet
  /-- Index of `SubdivisionStage`, of type `Type`. -/
  Index : Type
  [fin : Finite Index]
  /-- Cells of `SubdivisionStage`, of type `Index → SubdivisionCell`. -/
  cells : Index → SubdivisionCell
  /-- Collapse sets of `SubdivisionStage`, of type `Set (Set CompactifiedSpace)`. -/
  collapseSets : Set (Set CompactifiedSpace)
  finite_collapseSets : collapseSets.Finite
  compatible (i) : (cells i).Compatible identification (⋃₀ collapseSets)
  refinable (i) : f (cells i).region
  disjoint_models : Pairwise (Disjoint on fun i => (cells i).wholeBand)
  disjoint_balls : Pairwise (Disjoint on fun i => (cells i).ball)
  exact_cover : modelSetᶜ ⊆ (⋃₀ collapseSets) ∪ (⋃ i, (cells i).wholeBand)
  disjoint_collapseSets : collapseSets.Pairwise Disjoint
  compact_collapseSets (g) : g ∈ collapseSets → IsCompact g
  shrinkable (g) : g ∈ collapseSets → Shrinkable g
  nontrivial (g) : g ∈ collapseSets → g.Nontrivial
  witness (g) : g ∈ collapseSets → ∃ x, IsMarker g modelSet (⋃ i, (cells i).remainder) x
attribute [instance] SubdivisionStage.fin

namespace SubdivisionStage
variable {f : AttachingRegion → Prop} (p : SubdivisionStage f)
include p
lemma regions_disjoint : Pairwise (Disjoint on fun i => (p.cells i).region.carrier) := fun i j h =>
  Disjoint.mono ((p.cells i).region_subset.trans interior_subset) ((p.cells
    j).region_subset.trans interior_subset) (p.disjoint_balls h)
end SubdivisionStage

end
end GeometricTopology.TorusSubdivision

end

end ExoticFourSphere
