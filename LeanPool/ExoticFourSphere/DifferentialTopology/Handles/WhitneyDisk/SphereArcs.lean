/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.DifferentialTopology.Handles.WhitneyDisk.BoundaryArcs
public import LeanPool.ExoticFourSphere.DifferentialTopology.Handles.PairIntersections
public import LeanPool.ExoticFourSphere.DifferentialTopology.Handles.MoveFiniteSet

/-! Disjoint arcs on spheres. -/

namespace ExoticFourSphere

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

variable {N I : Type}

/-- The orthogonal splitting of three-space into the complex plane and real axis. -/
def sphereSplitting : OrthogonalSplit (euclidean 3) ℂ ℝ :=
  splitOfDim (by simp[Complex.finrank_real_complex])

lemma isPreconnected_twoSphere : IsPreconnected (univ : Set twoSphere) :=
  letI := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (x := (0 : euclidean 3)) (r := 1)
      (by rw [←finrank_eq_rank]; simp))
  isPreconnected_univ

/-- Horizontal line defined by `z + toComplex 0 t`. -/
def horizontalLine (t : ℝ) (z : ℂ) := z + toComplex 0 t
lemma diffeoOn_horizontalLine (t) : DiffeoOn (horizontalLine t) univ :=
  ⟨fun x _ => (show InverseGerms (horizontalLine t) (fun z => z - toComplex 0 t) x from
     ⟨⟨by unfold horizontalLine; fun_prop, by fun_prop, Eventually.of_forall (by
       simp[horizontalLine])⟩,
       Eventually.of_forall (by simp[horizontalLine])⟩).localDiffeoAt, fun _ _ _ _ =>
         add_right_cancel⟩

/-- Spherical arc defined by `sphereSplitting.stereographic ∘ horizontalLine t`. -/
def sphericalArc (t : ℝ) : ℂ → twoSphere := sphereSplitting.stereographic ∘ horizontalLine t

lemma sphericalArc_sep {t u} {x y} (a : x ∈ realSegment) (b : y ∈ realSegment)
    (l : sphericalArc t x = sphericalArc u y) : t = u ∧ x = y := by
 obtain h := sphereSplitting.stereographic_inj l
 have positions_equal : t = u := by
   simpa [horizontalLine, (mem_realSegment.mp a).2, (mem_realSegment.mp b).2] using
     congrArg Complex.im h
 subst u
 exact ⟨rfl, add_right_cancel h⟩

/-- The point on the sphere assigned to the pole or to the selected intersection endpoint. -/
def pairedParameter (r : N → ℝ) : intersectionIndex I N → twoSphere
 | .inl _ => sphereSplitting.reflect.pole
 | .inr (n, s) => sphericalArc (r n) (signedEndpoint s)

lemma signedEndpoint_inj : Injective signedEndpoint := by
 rintro (_|_) (_|_) h<;> first|rfl|exfalso; norm_num [signedEndpoint, endpointSign,
   Complex.ext_iff] at h

lemma pairedParameter_inj {g : N → I} {r : N → ℝ} (c : Injective r) (k : I) :
   InjOn (pairedParameter r) {w : intersectionIndex I N | sphereIndex g w = k} := by
 rintro (i|⟨n, u⟩) s (j|⟨m, v⟩) t e
 · exact congr_arg _ (Eq.trans (show i = k from s) t.symm)
 · exact (sphereSplitting.stereographic_ne _ e.symm).elim
 · exact (sphereSplitting.stereographic_ne _ e).elim
 obtain ⟨a, b⟩ := sphericalArc_sep (signedEndpoint_realSegment u) (signedEndpoint_realSegment v) e
 rw[c a, signedEndpoint_inj b]

/-- The disjoint charts with `diffeoOn`, `endpoints`, `avoidsDistinguished`, `disjoint`. -/
structure DisjointCharts (g : N → I) (x : intersectionIndex I N → twoSphere)
    (F : N → ℂ → twoSphere) : Prop where
 diffeoOn :∀ n, DiffeoOn (F n) univ
 endpoints :∀ n s, F n (signedEndpoint s) = x (.inr (n, s))
 avoidsDistinguished :∀ n z, F n z ≠ x (.inl (g n))
 disjoint :∀ {z}, z ∈ realSegment →∀ {w}, w ∈ realSegment →∀ {n m}, g n = g m → F n z = F m w →
   n = m ∧ z = w

variable [Finite N] [Finite I]
lemma exists_disjoint_charts {g : N → I} {x : intersectionIndex I N → twoSphere}
    (v : ∀ i, InjOn x {w|sphereIndex g w = i}) :
   ∃ F, DisjointCharts g x F := by
 let r (n : N) : ℝ := ↑((Finite.equivFin N n).val)
 have c : Injective r := Nat.cast_injective.comp <| Fin.val_injective.comp (Finite.equivFin
   N).injective
 choose h a b using fun i => ambientIsotopy_finite (height_euclideanSphere 3) (by decide)
    isOpen_univ isPreconnected_twoSphere (Set.toFinite _)
    (mapsTo_univ _ _) (mapsTo_univ _ _) (pairedParameter_inj c _) (v i)
 refine ⟨fun n => h (g n) ∘ sphericalArc (r n), fun n =>?_,?_,?_,?_⟩
 · exact ((diffeoOn_horizontalLine _).join sphereSplitting.diffeoOn_stereographic (mapsTo_univ
   ..)).join
       (⟨fun _ _ => (a _).localDiffeoAt _, (h (g n)).injective.injOn⟩ : DiffeoOn ⇑(h (g n)) univ)
       (mapsTo_univ ..)
 · exact fun n s => b _ (.inr (n, s)) rfl
 · intro n z
   rw [← b (g n) (.inl (g n)) rfl]
   exact (h _).injective.ne (sphereSplitting.stereographic_ne _)
 intro z Z w W i j e t
 rw [comp_apply, comp_apply, e] at t
 exact (sphericalArc_sep Z W <| (h _).injective t).imp (fun h => c h) id

variable {M : Type} [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 {l : FramedTwoSpheres I M}
 {g : N → I} {x : intersectionIndex I N → twoSphere} {F : N → ℂ → twoSphere}

/-- Sends `z` to `coreSphere l (sphereIndex g z) (x z)`. -/
def intersectionPoint (l : FramedTwoSpheres I M) (g : N → I)
    (x : intersectionIndex I N → twoSphere) : intersectionIndex I N → M :=
  fun z => coreSphere l (sphereIndex g z) (x z)

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] in
lemma exists_charts_of_injective (p : Injective (intersectionPoint l g x)) :
    ∃ F, DisjointCharts g x F :=
   exists_disjoint_charts fun _ _ m _ n h => p (by rw[intersectionPoint, intersectionPoint, h,
     show sphereIndex g _ = _ from m, show sphereIndex g _ = _ from n])

/-- The embedded arcs given by `fun n => coreSphere l (g n) ∘ F n`. -/
def embeddedArcs (l : FramedTwoSpheres I M) (g : N → I) (F : N → ℂ → twoSphere) : N → ℂ → M :=
  fun n => coreSphere l (g n) ∘ F n

omit [Finite N] [Finite I] [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] in
lemma DisjointCharts.arc_endpoint (a : DisjointCharts g x F) (l : FramedTwoSpheres I M)
    (n s) : embeddedArcs l g F n (signedEndpoint s) = intersectionPoint l g x (.inr (n, s)) := by
  rw [embeddedArcs, comp_apply, a.endpoints]; rfl

/-- The distinguished points on the core spheres at the chosen parameters. -/
def distinguishedIntersections (l : FramedTwoSpheres I M) (x : I → twoSphere) :=
    range fun i => coreSphere l i (x i)

namespace DisjointCharts
variable (a : DisjointCharts g x F) (m : AdmissibleAttachingMaps l)
include a m

omit [Finite N] [Finite I] [CompactSpace M] in
lemma isEmbeddedArc (n) : ParametrizesArc (embeddedArcs l g F n) (coreImages l) := by
 rintro z
 refine ⟨mem_coreImages .., fun U h =>?_⟩
 rw [embeddedArcs, image_comp]
 exact m.relativeChartCondition (g n) (F n z) (F n '' U) ((a.diffeoOn _).localDiffeoAt z
   trivial|>.image_mem_nhds h)

omit [Finite N] [Finite I] [CompactSpace M] in
lemma arcs_jointly_injective {z w : ℂ} (Z : z ∈ realSegment) (W : w ∈ realSegment) {n k}
   (e : embeddedArcs l g F n z = embeddedArcs l g F k w) :
   n = k ∧ z = w := by
 have j := m.coreIndex_eq (show coreSphere l (g n) _ = coreSphere l (g k) _ from e)
 change coreSphere l (g n) (F n z) = coreSphere l (g k) (F k w) at e
 rw [j] at e
 exact a.disjoint Z W j ((m.core_embeddingOn (g k)).injOn trivial trivial e)

omit [Finite N] [Finite I] [CompactSpace M] in
lemma not_distinguishedIntersections (n z) :
    embeddedArcs l g F n z ∉ distinguishedIntersections l (x ∘ Sum.inl) := by
 rintro ⟨w, e⟩
 obtain rfl := m.coreIndex_eq (show coreSphere l w _ = coreSphere l (g n) _ from e)
 exact a.avoidsDistinguished _ _ ((m.core_embeddingOn (g n)).injOn trivial trivial e.symm)

omit [Finite N] [Finite I] [CompactSpace M] in
lemma family_of_embeddedArcs {B D : Set M}
   (h : coreImages l ∩ B ⊆ range (intersectionPoint l g x))
   (d : D ⊆ distinguishedIntersections l (x ∘ Sum.inl)) :
  DisjointArcs (coreImages l) B D (embeddedArcs l g F) := by
  refine ⟨fun n => ⟨a.isEmbeddedArc m n, fun z i p =>?_, fun _ _ e =>
    a.not_distinguishedIntersections m _ _ (d e)⟩,
      fun {_} Z {_} W {_ _} e => a.arcs_jointly_injective m Z W e⟩
  obtain ⟨w, e⟩ := h ⟨(a.isEmbeddedArc m n z).1, p⟩
  rcases w with i|⟨k, s⟩
  · exact False.elim (a.not_distinguishedIntersections m _ _ ⟨i, e⟩)
  rw [← a.arc_endpoint] at e
  exact ⟨s, (a.arcs_jointly_injective m (signedEndpoint_realSegment _) i e).2.symm⟩

omit [Finite N] [Finite I] [CompactSpace M] in
lemma exists_arc_thickening (n) :∃ j : complexTwoSpace → M,∀ z ∈ realSegment, ThickeningAt j
    (embeddedArcs l g F n) z := by
 let J:ℂ≃L[ℝ] euclidean 2 :=(linearIsometryOfDim (by
   simp[Complex.finrank_real_complex])).toContinuousLinearEquiv
 have q : LocalDiffeoAt J 0 := by
   refine LocalDiffeoAt.of_iso (by fun_prop) ?_
   rw [differential_iso]
   exact iso_iso _
 refine ⟨l (g n) ∘ Prod.map (F n) ⇑J, fun z h => ⟨?_,?_⟩⟩
 · refine ((a.diffeoOn n|>.localDiffeoAt z trivial).prodMap q).join ?_
   simp only [Prod.map, map_zero]
   exact (m.thickening _ _).localDiffeoAt
 exact Eventually.of_forall fun _ => by simp only [comp_apply, Prod.map, map_zero]; rfl

end DisjointCharts

omit [CompactSpace M] in
lemma distinguishedIntersections_closed (l : FramedTwoSpheres I M) (x : I → twoSphere) :
    IsClosed (distinguishedIntersections l x) :=
   (finite_range _).isClosed
omit [Finite N] [Finite I] [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] in
lemma distinguishedIntersections_subset : distinguishedIntersections l
    (x ∘ Sum.inl) ⊆ coreImages l := by
 rintro _ ⟨_, rfl⟩; exact mem_coreImages ..
omit [Finite N] [Finite I] [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] in
lemma distinguished_or_endpoint (a : DisjointCharts g x F) {P}
    (h : P ⊆ range (intersectionPoint l g x)) :
    P ⊆ distinguishedIntersections l (x ∘ Sum.inl) ∪ ⋃n, range (embeddedArcs l g F n ∘
      signedEndpoint) := by
  intro m w
  obtain ⟨i, rfl⟩ := h w
  rcases i with i|⟨n, s⟩
  · exact Or.inl ⟨i, rfl⟩
  exact Or.inr (mem_iUnion.mpr ⟨n, s, a.arc_endpoint _ _ _⟩)

end DifferentialTopology.Handles.WhitneyDisk

end

end

end ExoticFourSphere
