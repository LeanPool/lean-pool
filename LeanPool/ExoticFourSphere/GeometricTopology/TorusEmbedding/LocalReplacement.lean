/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.GeometricTopology.TorusEmbedding.AngularCoordinates
public import LeanPool.ExoticFourSphere.GeometricTopology.TorusEmbedding.RadiusControl
public import LeanPool.ExoticFourSphere.GeometricTopology.EmbeddedArc.Displacement

/-! A supported replacement identifies a perforated band with its image and prescribes boundary
coordinates. -/

namespace ExoticFourSphere

@[expose] public section

namespace GeometricTopology.TorusEmbedding
open Set Function Metric Filter Topology TopologicalSpace SmoothEmbedding EmbeddedArc
  InvarianceOfDomain TorusSubdivision Point _root_.ExoticFourSphere.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point
noncomputable section

/-- Data for invariant condition consisting of `condition`. -/
structure InvariantCondition where
 /--
 Condition of `InvariantCondition`, of type
 `TorusParametrization → Set ComplexPlanePair → Prop`.
 -/
 condition : TorusParametrization → Set ComplexPlanePair → Prop
 invariant {p U} : condition p U → ∀ g : SmoothHomeomorph ComplexPlanePair,
   condition (p.composeMotion g) (g '' U)

/--
The supported embedding with `satisfies`, `admissible`, `isCompact`, `maps_into`,
`avoids_interior`.
-/
structure SupportedEmbedding (H : InvariantCondition) (p : TorusParametrization)
    (K : Set ComplexPlanePair) : Prop where
 satisfies : H.condition p (interior K)
 admissible : p.AdmissibleRegion (interior K)
 isCompact : IsCompact K
 maps_into : MapsTo p (TorusEmbedding.solidTorus 1) K
 avoids_interior : MapsTo p (TorusEmbedding.solidTorus 1) (interior K)ᶜ

variable {K U V : Set ComplexPlanePair} {p : TorusParametrization} {H
  : InvariantCondition} {bars Z : HeightInterval}

/-- Abbreviation for `Icc (a.r bars.a) (a.r bars.z)`. -/
abbrev radiusInterval (a : RadiusProfile bars) := Icc (a.r bars.a) (a.r bars.z)
lemma radius_mem (a : RadiusProfile bars) (s : ℝ) (h : s ∈ bars.closedInterval) : a.r s ∈ Ioo 0 1 :=
 ⟨lt_of_lt_of_le a.pos (a.strictMonoOn.monotoneOn bars.low h h.1),
   lt_of_le_of_lt (a.strictMonoOn.monotoneOn h bars.high h.2) a.bound⟩

lemma image_radius (a : RadiusProfile bars) : a.r '' bars.closedInterval = radiusInterval a :=
 Subset.antisymm (image_subset_iff.mpr (fun s h => show a.r s ∈ radiusInterval a from
  ⟨a.strictMonoOn.monotoneOn bars.low h h.1, a.strictMonoOn.monotoneOn h bars.high h.2⟩))
    (intermediate_value_Icc bars.lt_end.le a.continuousOn)
/-- Restrict a radius profile to a contained height interval. -/
def restrictProfile (a : RadiusProfile bars) (h : Z.closedInterval ⊆ bars.closedInterval) :
    RadiusProfile Z := {
 r := a.r
 continuousOn := a.continuousOn.mono h
 strictMonoOn := a.strictMonoOn.mono h
 pos := (radius_mem a Z.a (h Z.low)).1
 bound := (radius_mem a Z.z (h Z.high)).2 }

/-- Evaluate the torus parametrization at the two indicated angles and radius. -/
abbrev radialPoint (p : TorusParametrization) (x y : SquareBoundary) (r : ℝ) :=
    p (polarPoint (circleEquiv x) (circleEquiv y) r)
lemma solidTorus_needle {x y : SquareBoundary} {t : ℝ} (h : t ∈ Ioo 0 1) : polarPoint
    (circleEquiv x) (circleEquiv y) t ∈ openFiberTorus := by simp [polarPoint, abs_of_pos h.1, h.2]

/-- Data for boundary identification consisting of `identification`. -/
structure BoundaryIdentification (p : TorusParametrization) {ι : Type} [Finite ι]
    (C : DisjointTori ι) (a : RadiusProfile bars) (K U : Set ComplexPlanePair)
    (w : ι → TorusParametrization)
  (b : ι → RadiusProfile bars) where
 /--
 Identification of `BoundaryIdentification`, of type
 `CompactGraph (C.drilledTorus ×ˢ bars.closedInterval) K`.
 -/
 identification : CompactGraph (C.drilledTorus ×ˢ bars.closedInterval) K
 outer_boundary (x y : SquareBoundary) (s) (h : s ∈ bars.closedInterval)
   : identification.rel ((circlePoint x, y), s) (radialPoint p x y (a.r s))
 child_boundary (i : ι) (x y : SquareBoundary) (s) (h : s ∈ bars.closedInterval)
   : identification.rel ((C.charts i).e (circlePoint x, y), s) (radialPoint (w i) x y ((b i).r s))
 outside_subset : K\U ⊆ {k|∃ (x y : SquareBoundary) (s : ℝ), s ∈ bars.closedInterval ∧ k
   = radialPoint p x y (a.r s)}

/-- The replacement support with `movable`. -/
structure ReplacementSupport (K U : Set ComplexPlanePair) (H : InvariantCondition)
    (w : TorusParametrization) (Displaceable : Set ComplexPlanePair) : Prop where
 movable : EmbeddedArc.Displaceable U Displaceable
 exists_embedding (S : Set ComplexPlanePair) (o : IsOpen S) (t : Displaceable ⊆ S) : ∃ A, A ⊆ S
   ∧ SupportedEmbedding H w A ∧ Disjoint (interior A) K

/-- Data for band replacement consisting of `Index`, `tori`, `K`, `child`. -/
structure BandReplacement (p : TorusParametrization) (U : Set ComplexPlanePair)
    (H : InvariantCondition) {s : HeightInterval} (a : RadiusProfile s) (δ : ℝ) where
 /-- Index of `BandReplacement`, of type `Type`. -/
 Index : Type
 [fin : Finite Index]
 /-- Tori of `BandReplacement`, of type `DisjointTori Index`. -/
 tori : DisjointTori Index
 /-- K of `BandReplacement`, of type `Set ComplexPlanePair`. -/
 K : Set ComplexPlanePair
 /-- Child of `BandReplacement`, of type `Index → TorusParametrization`. -/
 child : Index → TorusParametrization
 /-- The profiles of `BandReplacement`, with type `RadiusProfile s`. -/
 profiles (i : Index) : RadiusProfile s
 /-- Patch of `BandReplacement`, of type `BoundaryIdentification p tori a K U child profiles`. -/
 patch : BoundaryIdentification p tori a K U child profiles
 diameter_bound (i : Index) : HasSmallImage δ id (tori.charts i).solidImage
 has_plug (i : Index) : Nonempty (PlugTemplate tori i)
 /-- Supports of `BandReplacement`, of type `Index → Set ComplexPlanePair`. -/
 supports : Index → Set ComplexPlanePair
 supported (i) : ReplacementSupport K U H (child i) (supports i)
 disjoint_supports : Pairwise (Disjoint on supports)

attribute [instance] BandReplacement.fin

/-- With back ignition. The constructor of this is still a geometric hypothesis. -/
structure IteratedReplacement (p : TorusParametrization) (U : Set ComplexPlanePair)
    (H : InvariantCondition) (δ : ℝ) where
 /-- Interval of `IteratedReplacement`, of type `HeightInterval`. -/
 interval : HeightInterval
 /-- Profile of `IteratedReplacement`, of type `RadiusProfile interval`. -/
 profile : RadiusProfile interval
 /-- Replacement of `IteratedReplacement`, of type `BandReplacement p U H profile δ`. -/
 replacement : BandReplacement p U H profile δ
 /-- Proportion of `IteratedReplacement`, of type `ℝ`. -/
 proportion : ℝ
 pos : 0 < proportion
 bound : proportion < profile.r interval.a
 /-- Inner support of `IteratedReplacement`, of type `Set ComplexPlanePair`. -/
 innerSupport : Set ComplexPlanePair
 inside : innerSupport ⊆ U
 opens : (p.scale proportion pos ((bound.trans (radius_mem profile interval.a
   interval.low).2).le)).AdmissibleRegion innerSupport
 clear : Disjoint innerSupport (replacement.K ∪ ⋃ i, replacement.supports i)
 repeatable : H.condition (p.scale proportion pos ((bound.trans (TorusEmbedding.radius_mem
   profile interval.a interval.low).2).le)) innerSupport

namespace InvariantCondition
/--
Every admissible parametrization satisfying the condition admits a replacement at each positive
scale.
-/
def AdmitsIteratedReplacement (H : InvariantCondition) : Prop :=
    ∀ p U, p.AdmissibleRegion U → H.condition p U → ∀ δ>0, Nonempty (IteratedReplacement p U H δ)
end InvariantCondition

namespace SupportedEmbedding
lemma image (b : SupportedEmbedding H p K) (g : SmoothHomeomorph ComplexPlanePair) :
    SupportedEmbedding H (p.composeMotion g) (g '' K) := by
 have e : interior (g '' K) = g '' interior K := (g.homeomorph.image_interior _).symm
 refine ⟨e.symm ▸ H.invariant b.satisfies g, e.symm ▸ b.admissible.shift g,
   b.isCompact.image g.homeomorph.continuous,
  fun _ x => mem_image_of_mem _ (b.maps_into x), fun y x =>?_⟩
 rw [e]; exact fun x' => b.avoids_interior x (g.homeomorph.injective.mem_set_image.mp x')
end SupportedEmbedding

lemma ReplacementSupport.image {A} (b : ReplacementSupport K U H p A)
    (t : SmoothHomeomorph ComplexPlanePair) (u : MapsTo t U V) :
    ReplacementSupport (t '' K) V H (p.composeMotion t) (t '' A) where
 movable := b.movable.image t u
 exists_embedding S i j := by
   obtain ⟨A, j, d, g⟩ := b.exists_embedding _ (i.preimage t.homeomorph.continuous)
     (image_subset_iff.mp j)
   refine ⟨_, image_subset_iff.mpr j, d.image t,?_⟩; rw [← t.homeomorph.image_interior]; exact
     disjoint_image_of_injective t.homeomorph.injective g
lemma ReplacementSupport.mono {A} (b : ReplacementSupport K U H p A) (v : U ⊆ V) :
    ReplacementSupport K V H p A := ⟨b.movable.mono v, b.exists_embedding⟩

namespace BoundaryIdentification
variable {ι : Type} [Finite ι] {C : DisjointTori ι} {s : HeightInterval} {a a'
  : RadiusProfile s} {p' : TorusParametrization} {w : ι → TorusParametrization}
  {b : ι → RadiusProfile s} (r : BoundaryIdentification p C a K U w b)
/--
Transport replacement data through a smooth homeomorphism compatible with the boundary
parametrizations.
-/
def move (g : SmoothHomeomorph ComplexPlanePair) (h : MapsTo g U V)
  (m : ∀ x y : SquareBoundary, ∀ r ∈ s.closedInterval, g (radialPoint p x y (a.r r))
    = radialPoint p' x y (a'.r r)) :
    BoundaryIdentification p' C a' (g '' K) V (fun i => (w i).composeMotion g) b where
 identification := r.identification.trans (CompactGraph.ofInjection r.identification.ran_compact
   g g.homeomorph.continuous.continuousOn rfl g.homeomorph.injective.injOn)
 outer_boundary x y s h := ⟨_, r.outer_boundary x y s h, CompactGraph.ofInjection_iff.mpr
   ⟨r.identification.mem_target (r.outer_boundary x y s h), m _ _ _ h⟩⟩
 child_boundary i x y s h := ⟨_, r.child_boundary i x y s h, CompactGraph.ofInjection_iff.mpr
   ⟨r.identification.mem_target (r.child_boundary i x y s h), rfl⟩⟩
 outside_subset x := by
   rintro ⟨⟨u, m', rfl⟩, v⟩; obtain ⟨x, y, s, v', rfl⟩ := r.outside_subset ⟨m', mt (fun a =>
     h a) v⟩; exact ⟨x, y, s, v', m _ _ _ v'⟩
end BoundaryIdentification

namespace BandReplacement
variable {a a' : RadiusProfile bars} {p'} {δ : ℝ} (r : BandReplacement p U H a δ)
/--
Transport replacement data through a smooth homeomorphism compatible with the boundary
parametrizations.
-/
def move (g : SmoothHomeomorph ComplexPlanePair) (h : MapsTo g U V)
    (m : ∀ x y : SquareBoundary, ∀ r ∈ bars.closedInterval, g (radialPoint p x y (a.r r))
      = radialPoint p' x y (a'.r r)) :
     BandReplacement p' V H a' δ where
 Index := r.Index; tori := r.tori; K := g '' r.K; child i := (r.child i).composeMotion g;
   profiles := r.profiles
 patch := r.patch.move g h m; supports i := g '' r.supports i
 supported i := (r.supported i).image g h
 disjoint_supports _ _ h := disjoint_image_of_injective g.homeomorph.injective
   (r.disjoint_supports h)
 diameter_bound := r.diameter_bound; has_plug := r.has_plug
end BandReplacement
end
end GeometricTopology.TorusEmbedding

end

end ExoticFourSphere
