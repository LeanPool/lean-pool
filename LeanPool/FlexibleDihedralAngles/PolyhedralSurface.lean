/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/PolyhedralSurface.lean`.
Modified for Lean Pool: module paths and the namespace `FlexibleDihedralAngles`. -/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, Evgenii Volokitin, "A
   flexible polyhedron without self-intersections in Euclidean 3-space, all of whose dihedral
   angles change during a flex", arXiv:2406.14147 (v2), https://arxiv.org/abs/2406.14147v2, DOI:
   https://doi.org/10.1134/S003744662406003X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Polyhedral Surfaces, Flexes, and Dihedral Angles in Euclidean 3-Space

Geometric foundations of triangulated polyhedral surfaces in Euclidean 3-space $\mathbb{R}^3$
(`EuclideanSpace ℝ (Fin 3)`), congruence, parameterized and spatial flexes, self-intersections,
sphere homeomorphism for embedded combinatorial 2-spheres, dihedral angles, the dihedral cosine
law, and the velocity non-constancy criterion from `arXiv:2406.14147v2`, proved under standard
Lean axioms.

## Main declarations

* `realizeMap`, `polyhedronSet`: piecewise-affine geometric realization map $|K| \to \mathbb{R}^3$
  and realized polyhedral surface $f(|K|) \subseteq \mathbb{R}^3$.
* `HasNoSelfIntersections`, `IsSelfIntersectionPoint`: injectivity of `realizeMap` and nontrivial
  fibers over points of the polyhedral surface.
* `nonempty_homeomorph_sphere_of_isCombinatorialSphere`: every self-intersection-free realization
  in $\mathbb{R}^3$ of a finite combinatorial 2-sphere is homeomorphic to $\mathbb{S}^2$.
* `hasNoSelfIntersections_of_convexHull_inter`: reduction of global injectivity of `realizeMap` to
  affine independence on covering simplices and pairwise convex-hull intersection along shared
  vertices.
* `AreCongruentSurfaces`, `AreCongruentRealizations`, `areCongruentRealizations_iff_forall_dist_eq`:
  congruence up to ambient Euclidean isometries and pairwise-distance characterization.
* `IsParameterizedFlex`, `IsSpatialFlex`, `IsFlexiblePolyhedron`: continuous edge-length-preserving
  deformations changing vertex congruence or spatial surface congruence.
* `normalComp`, `dihedralAngle`, `edgeDihedralAngle`, `dist_sq_opp_eq_of_dihedralAngle`,
  `dihedralAngle_eq_iff_dist_eq`: orthogonal normal component to an edge, unoriented dihedral
  angle, dihedral cosine law, and opposite-vertex distance characterization.
* `inner_sub_deriv_eq_zero_of_dist_const`, `not_const_dihedralAngle_of_inner_vel_ne_zero`:
  first-order rigidity identity and velocity criterion for non-constancy of a dihedral angle.

## Source correspondence

- `alex_volok_eng.tex` (`arXiv:2406.14147v2`): Sections 1, 2, 7, 8.

## Formalization Notes

None.
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace FlexibleDihedralAngles

section Realization

variable {V : Type*}

/-- The piecewise-affine geometric realization map $|K| \to \mathbb{R}^3$ sending a barycentric
point $x \in |K|$ to $\sum_{v} x(v)\, p(v)$. -/
noncomputable def realizeMap (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (x : K.Realization) : EuclideanSpace ℝ (Fin 3) :=
  x.1.sum fun v c ↦ c • p v

/-- Explicit formula for `realizeMap` as a finitely supported barycentric sum. -/
theorem realizeMap_def (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (x : K.Realization) :
    realizeMap K p x = x.1.sum fun v c ↦ c • p v :=
  rfl

/-- Evaluating `realizeMap` at a canonical vertex of `K.Realization` recovers its spatial position
`p v`. -/
@[simp, grind =]
theorem realizeMap_vertex (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (v : V) :
    realizeMap K p (AbstractSimplicialComplex.vertex K v) = p v := by
  simp [realizeMap]

/-- The geometric realization map `realizeMap K p` is continuous with respect to the weak topology
on `K.Realization`. -/
theorem continuous_realizeMap (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    Continuous (realizeMap K p) := by
  rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
  intro σ
  have hsum : (realizeMap K p ∘ AbstractSimplicialComplex.faceInclusion K σ) =
      fun x : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ ∑ v ∈ σ.1, x.1 v • p v := by
    ext x i
    change ((AbstractSimplicialComplex.faceInclusion K σ x : V →₀ ℝ).sum fun v c ↦ c • p v) i = _
    rw [AbstractSimplicialComplex.faceInclusion_val,
      Finsupp.sum_of_support_subset x.1 (AbstractSimplicialComplex.StandardSimplex.support_subset x)
        (fun v c ↦ c • p v) (fun v _ ↦ zero_smul ℝ (p v))]
  rw [hsum]
  have hcoord : ∀ v : V,
      Continuous (fun x : AbstractSimplicialComplex.StandardSimplex σ.1 ↦ x.1 v) := fun v ↦
    (continuous_apply v).comp (continuous_induced_dom (f := fun x :
      AbstractSimplicialComplex.StandardSimplex σ.1 ↦ (x.1 : V → ℝ)))
  classical
  have hfin : ∀ s : Finset V,
      Continuous (fun x : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
        ∑ v ∈ s, x.1 v • p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x : AbstractSimplicialComplex.StandardSimplex σ.1 ↦
          ∑ v ∈ insert a s, x.1 v • p v) =
          fun x ↦ x.1 a • p a + ∑ v ∈ s, x.1 v • p v := by
        ext x i
        rw [Finset.sum_insert ha]
      rw [heq]
      exact ((hcoord a).smul continuous_const).add ih
  exact hfin σ.1

/-- The polyhedral surface $f(|K|) \subseteq \mathbb{R}^3$ determined by an abstract simplicial
complex $K$ and vertex map $p : V \to \mathbb{R}^3$. -/
noncomputable def polyhedronSet (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range (realizeMap K p)

/-- Definitional expansion of `polyhedronSet` as `Set.range (realizeMap K p)`. -/
theorem polyhedronSet_def (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    polyhedronSet K p = Set.range (realizeMap K p) :=
  rfl

/-- Membership in `polyhedronSet K p` holds if and only if the point is the image of some point of
`K.Realization` under `realizeMap K p`. -/
@[simp, grind =]
theorem mem_polyhedronSet_iff {K : AbstractSimplicialComplex V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ polyhedronSet K p ↔ ∃ x : K.Realization, realizeMap K p x = y :=
  Iff.rfl

/-- Every vertex image $p(v)$ belongs to the polyhedral surface `polyhedronSet K p`. -/
theorem vertex_mem_polyhedronSet (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (v : V) :
    p v ∈ polyhedronSet K p :=
  ⟨AbstractSimplicialComplex.vertex K v, realizeMap_vertex K p v⟩

/-- On a finite vertex set, the realized polyhedral surface `polyhedronSet K p` is compact. -/
theorem isCompact_polyhedronSet [Finite V] (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsCompact (polyhedronSet K p) :=
  isCompact_range (continuous_realizeMap K p)

/-- If the support of $x \in |K|$ is contained in $t$, then `realizeMap K p x` belongs to the
convex hull of $p(t)$. -/
theorem realizeMap_mem_convexHull_of_support_subset {K : AbstractSimplicialComplex V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {x : K.Realization} {t : Finset V}
    (h : x.1.support ⊆ t) :
    realizeMap K p x ∈ convexHull ℝ (p '' (t : Set V)) := by
  have hsum1 : ∑ v ∈ t, x.1 v = 1 := by
    rw [← Finsupp.sum_of_support_subset x.1 h (fun _ r ↦ r) (fun _ _ ↦ rfl)]
    exact AbstractSimplicialComplex.Realization.sum_eq_one K x
  have hval : realizeMap K p x = ∑ v ∈ t, x.1 v • p v :=
    Finsupp.sum_of_support_subset x.1 h (fun v c ↦ c • p v) (fun v _ ↦ zero_smul ℝ (p v))
  rw [hval]
  exact (convex_convexHull ℝ (p '' (t : Set V))).sum_mem
    (fun v _ ↦ AbstractSimplicialComplex.Realization.nonneg K x v) hsum1
    (fun v hv ↦ subset_convexHull ℝ _ ⟨v, hv, rfl⟩)

/-- Every realized polyhedral surface is contained in the convex hull of its vertex positions. -/
theorem polyhedronSet_subset_convexHull_range (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    polyhedronSet K p ⊆ convexHull ℝ (Set.range p) := by
  rintro _ ⟨x, rfl⟩
  refine convexHull_mono (Set.image_subset_range p (x.1.support : Set V)) ?_
  exact realizeMap_mem_convexHull_of_support_subset Finset.Subset.rfl

/-- Applying an affine isometry equivalence of $\mathbb{R}^3$ to a realization point commutes with
`realizeMap`. -/
@[simp, grind =]
theorem affineIsometryEquiv_realizeMap (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : K.Realization) :
    g (realizeMap K p x) = realizeMap K (g ∘ p) x := by
  have hsum1 : ∑ v ∈ x.1.support, x.1 v = 1 :=
    AbstractSimplicialComplex.Realization.sum_eq_one K x
  have hcomb : ∀ q : V → EuclideanSpace ℝ (Fin 3),
      realizeMap K q x = x.1.support.affineCombination ℝ q x.1 := by
    intro q
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
    rfl
  rw [hcomb p, hcomb (g ∘ p)]
  exact x.1.support.map_affineCombination p x.1 hsum1 g.toAffineMap

/-- `polyhedronSet` is equivariant with respect to affine isometry equivalences of
$\mathbb{R}^3$. -/
theorem image_polyhedronSet_affineIsometryEquiv (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    g '' polyhedronSet K p = polyhedronSet K (g ∘ p) := by
  ext y
  simp only [mem_image, mem_polyhedronSet_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (affineIsometryEquiv_realizeMap K p g x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨realizeMap K p x, ⟨x, rfl⟩, affineIsometryEquiv_realizeMap K p g x⟩

/-- Applying an isometric bijection of $\mathbb{R}^3$ to a realization point commutes with
`realizeMap` (via the Mazur-Ulam theorem). -/
@[simp, grind =]
theorem isometryEquiv_realizeMap (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) (x : K.Realization) :
    g (realizeMap K p x) = realizeMap K (g ∘ p) x :=
  affineIsometryEquiv_realizeMap K p g.toRealAffineIsometryEquiv x

/-- `polyhedronSet` is equivariant with respect to isometric bijections of $\mathbb{R}^3$. -/
theorem image_polyhedronSet_isometryEquiv (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) :
    g '' polyhedronSet K p = polyhedronSet K (g ∘ p) :=
  image_polyhedronSet_affineIsometryEquiv K p g.toRealAffineIsometryEquiv

/-- If a vertex permutation $e : V \simeq V$ preserves the faces of $K$ and intertwines a linear
isometry equivalence $g$ via $g(p(v)) = p(e(v))$, then $g$ maps `polyhedronSet K p` onto itself. -/
theorem image_polyhedronSet_of_equiv [DecidableEq V] (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (e : V ≃ V)
    (hK : K.toPreAbstractSimplicialComplex.map e = K.toPreAbstractSimplicialComplex)
    (g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hp : ∀ v, g (p v) = p (e v)) :
    g '' polyhedronSet K p = polyhedronSet K p := by
  have hg : (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) '' polyhedronSet K p =
      polyhedronSet K (p ∘ e) := by
    have hcomp : (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘ p = p ∘ e :=
      funext hp
    simpa [hcomp] using image_polyhedronSet_affineIsometryEquiv K p g.toAffineIsometryEquiv
  rw [hg]
  let fSimp : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.SimplicialMap.ofMapLE e hK.le
  have hmap_inv : K.toPreAbstractSimplicialComplex.map e.symm ≤
      K.toPreAbstractSimplicialComplex := by
    have heq : K.toPreAbstractSimplicialComplex.map e.symm =
        K.toPreAbstractSimplicialComplex := by
      calc K.toPreAbstractSimplicialComplex.map e.symm
          = (K.toPreAbstractSimplicialComplex.map e).map e.symm := by rw [hK]
        _ = K.toPreAbstractSimplicialComplex.map (e.symm ∘ e) := by
            rw [PreAbstractSimplicialComplex.map_map]
        _ = K.toPreAbstractSimplicialComplex := by simp
    exact heq.le
  let gSimp : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.SimplicialMap.ofMapLE e.symm hmap_inv
  have hreal_f (x : K.Realization) : realizeMap K p (fSimp.realizationMap x) =
      realizeMap K (p ∘ e) x := by
    simp only [realizeMap, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    rw [Finsupp.sum_mapDomain_index (fun v ↦ zero_smul ℝ (p v))
      (fun v c₁ c₂ ↦ add_smul c₁ c₂ (p v))]
    congr 1
    ext v c
    simp [fSimp]
  have hreal_g (x : K.Realization) : fSimp.realizationMap (gSimp.realizationMap x) = x := by
    apply Subtype.ext
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE,
      PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE,
      ← Finsupp.mapDomain_comp]
    have hid : (e : V → V) ∘ (e.symm : V → V) = id := funext e.apply_symm_apply
    rw [hid, Finsupp.mapDomain_id]
  ext y
  simp only [mem_polyhedronSet_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fSimp.realizationMap x, hreal_f x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨gSimp.realizationMap x, by rw [← hreal_f, hreal_g]⟩

/-- A realized polyhedron has no self-intersections if its geometric realization map
`realizeMap K p : K.Realization → EuclideanSpace ℝ (Fin 3)` is injective. -/
def HasNoSelfIntersections (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective (realizeMap K p)

/-- `HasNoSelfIntersections K p` unfolds to injectivity of `realizeMap K p`. -/
@[simp, grind =]
theorem hasNoSelfIntersections_iff {K : AbstractSimplicialComplex V}
    {p : V → EuclideanSpace ℝ (Fin 3)} :
    HasNoSelfIntersections K p ↔ Function.Injective (realizeMap K p) :=
  Iff.rfl

/-- A point $x \in \mathbb{R}^3$ is a point of self-intersection of `polyhedronSet K p` if it lies
on the surface and its preimage under `realizeMap K p` contains at least two distinct points. -/
def IsSelfIntersectionPoint (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  x ∈ polyhedronSet K p ∧ (realizeMap K p ⁻¹' {x}).Nontrivial

/-- Unfolding characterization of `IsSelfIntersectionPoint`. -/
@[simp, grind =]
theorem isSelfIntersectionPoint_iff {K : AbstractSimplicialComplex V}
    {p : V → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)} :
    IsSelfIntersectionPoint K p x ↔
      x ∈ polyhedronSet K p ∧ (realizeMap K p ⁻¹' {x}).Nontrivial :=
  Iff.rfl

/-- A realized polyhedron has no self-intersections if and only if it has no self-intersection
points. -/
theorem hasNoSelfIntersections_iff_not_exists_selfIntersectionPoint
    {K : AbstractSimplicialComplex V} {p : V → EuclideanSpace ℝ (Fin 3)} :
    HasNoSelfIntersections K p ↔ ¬ ∃ x, IsSelfIntersectionPoint K p x := by
  constructor
  · rintro hinj ⟨x, _, ⟨a, ha, b, hb, hab⟩⟩
    exact hab (hinj (ha.trans hb.symm))
  · intro h a b hab
    by_contra hne
    exact h ⟨realizeMap K p a, ⟨a, rfl⟩, ⟨a, rfl, b, hab.symm, hne⟩⟩

/-- Every self-intersection-free realization in $\mathbb{R}^3$ of a finite combinatorial 2-sphere
is homeomorphic to the unit sphere $\mathbb{S}^2 \subseteq \mathbb{R}^3$. -/
theorem nonempty_homeomorph_sphere_of_isCombinatorialSphere [Finite V] [DecidableEq V]
    {K : AbstractSimplicialComplex V} {p : V → EuclideanSpace ℝ (Fin 3)}
    (hS : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2)
    (hinj : HasNoSelfIntersections K p) :
    Nonempty (polyhedronSet K p ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨eSphere⟩ := hS.nonempty_homeomorph_sphere (A := K) le_rfl
  let eSub : K.Realization ≃ₜ
      {x : K.Realization // x.1.support ∈ K.toPreAbstractSimplicialComplex} :=
    { toFun := fun x ↦ ⟨x, AbstractSimplicialComplex.support_mem K x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  have hclosed : Topology.IsClosedEmbedding (realizeMap K p) :=
    (continuous_realizeMap K p).isClosedEmbedding hinj
  let eRange : K.Realization ≃ₜ polyhedronSet K p := hclosed.isEmbedding.toHomeomorph
  exact ⟨eRange.symm.trans (eSub.trans eSphere)⟩

/-- Facewise reduction of global self-intersection-freeness: if every face of $K$ is contained in
some simplex $t \in \mathrm{tris}$ whose vertices are affinely independent under $p$, and the
convex hulls of $p(t_1)$ and $p(t_2)$ intersect inside the convex hull of $p(t_1 \cap t_2)$, then
`realizeMap K p` is globally injective. -/
theorem hasNoSelfIntersections_of_convexHull_inter [DecidableEq V]
    {K : AbstractSimplicialComplex V} {p : V → EuclideanSpace ℝ (Fin 3)}
    (tris : Finset (Finset V))
    (hcov : ∀ σ ∈ K, ∃ t ∈ tris, σ ⊆ t)
    (haff : ∀ t ∈ tris, AffineIndependent ℝ (fun v : t ↦ p v.1))
    (hinter : ∀ t₁ ∈ tris, ∀ t₂ ∈ tris,
      convexHull ℝ (p '' (t₁ : Set V)) ∩ convexHull ℝ (p '' (t₂ : Set V)) ⊆
        convexHull ℝ (p '' ((t₁ ∩ t₂ : Finset V) : Set V))) :
    HasNoSelfIntersections K p := by
  intro x y hxy
  obtain ⟨t₁, ht₁, hx_sub⟩ := hcov x.1.support (AbstractSimplicialComplex.support_mem K x)
  obtain ⟨t₂, ht₂, hy_sub⟩ := hcov y.1.support (AbstractSimplicialComplex.support_mem K y)
  have hz_mem : realizeMap K p x ∈ convexHull ℝ (p '' ((t₁ ∩ t₂ : Finset V) : Set V)) := by
    apply hinter t₁ ht₁ t₂ ht₂
    exact ⟨realizeMap_mem_convexHull_of_support_subset hx_sub,
      hxy ▸ realizeMap_mem_convexHull_of_support_subset hy_sub⟩
  have hz_im : realizeMap K p x ∈ convexHull ℝ (((t₁ ∩ t₂).image p : Finset _) : Set _) := by
    simpa only [Finset.coe_image] using hz_mem
  rw [Finset.mem_convexHull'] at hz_im
  obtain ⟨u, _, hu_sum, hu_eq⟩ := hz_im
  have hp_inj₁ : Set.InjOn p (t₁ : Set V) :=
    Set.injOn_iff_injective.mpr (haff t₁ ht₁).injective
  have hp_inj₁₂ : Set.InjOn p ((t₁ ∩ t₂ : Finset V) : Set V) :=
    hp_inj₁.mono (by simp)
  let w : V → ℝ := fun v ↦ if v ∈ t₁ ∩ t₂ then u (p v) else 0
  have hw_sum : ∑ v ∈ t₁ ∩ t₂, w v = 1 := by
    have : ∑ v ∈ t₁ ∩ t₂, w v = ∑ v ∈ t₁ ∩ t₂, u (p v) :=
      Finset.sum_congr rfl fun v hv ↦ ite_eq_left hv
    rw [this, ← Finset.sum_image hp_inj₁₂]
    exact hu_sum
  have hw_eq : ∑ v ∈ t₁ ∩ t₂, w v • p v = realizeMap K p x := by
    have : ∑ v ∈ t₁ ∩ t₂, w v • p v = ∑ v ∈ t₁ ∩ t₂, u (p v) • p v :=
      Finset.sum_congr rfl fun v hv ↦ by rw [show w v = u (p v) from ite_eq_left hv]
    rw [this, ← Finset.sum_image (f := fun z ↦ u z • z) hp_inj₁₂]
    exact hu_eq
  have eq_of_sub : ∀ (z : K.Realization) (t : Finset V),
      t ∈ tris → z.1.support ⊆ t → t₁ ∩ t₂ ⊆ t →
      realizeMap K p z = ∑ v ∈ t₁ ∩ t₂, w v • p v → (z.1 : V → ℝ) = w := by
    intro z t ht hz_sub hinter_sub hz_eq
    have hw_sum_t : ∑ v : t, w v.1 = 1 := by
      rw [Finset.sum_coe_sort t w, ← Finset.sum_subset hinter_sub (fun v _ hv ↦ ite_eq_right hv)]
      exact hw_sum
    have hz_sum_t : ∑ v : t, z.1 v.1 = 1 := by
      rw [Finset.sum_coe_sort t (fun v ↦ z.1 v)]
      rw [← Finsupp.sum_of_support_subset z.1 hz_sub (fun _ r ↦ r) (fun _ _ ↦ rfl)]
      exact AbstractSimplicialComplex.Realization.sum_eq_one K z
    have hcomb_eq :
        (Finset.univ : Finset t).affineCombination ℝ (fun v : t ↦ p v.1) (fun v : t ↦ z.1 v.1) =
        (Finset.univ : Finset t).affineCombination ℝ (fun v : t ↦ p v.1) (fun v : t ↦ w v.1) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hz_sum_t,
        Finset.affineCombination_eq_linear_combination _ _ _ hw_sum_t]
      simp only [Finset.sum_coe_sort t (fun v ↦ z.1 v • p v),
        Finset.sum_coe_sort t (fun v ↦ w v • p v)]
      have h1 : ∑ v ∈ t, z.1 v • p v = realizeMap K p z :=
        (Finsupp.sum_of_support_subset z.1 hz_sub (fun v c ↦ c • p v)
          (fun v _ ↦ zero_smul ℝ (p v))).symm
      have h2 : ∑ v ∈ t, w v • p v = ∑ v ∈ t₁ ∩ t₂, w v • p v :=
        (Finset.sum_subset hinter_sub fun v _ hv ↦ by
          rw [show w v = 0 from ite_eq_right hv, zero_smul]).symm
      rw [h1, h2, hz_eq]
    have hfun := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
      (fun v : t ↦ p v.1)).mp (haff t ht) _ _ hz_sum_t hw_sum_t hcomb_eq
    funext v
    by_cases hv : v ∈ t
    · exact congrFun hfun ⟨v, hv⟩
    · have hz0 : z.1 v = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦ hv (hz_sub hmem)
      have hw0 : w v = 0 := ite_eq_right fun hmem ↦ hv (hinter_sub hmem)
      rw [hz0, hw0]
  have hx_w := eq_of_sub x t₁ ht₁ hx_sub Finset.inter_subset_left hw_eq.symm
  have hy_w := eq_of_sub y t₂ ht₂ hy_sub Finset.inter_subset_right (hxy.symm.trans hw_eq.symm)
  exact Subtype.ext (Finsupp.ext fun v ↦ congrFun (hx_w.trans hy_w.symm) v)

end Realization

section FlexesAndCongruence

variable {V : Type*}

/-- Two vertices $u, v \in V$ form an edge of $K$ if $u \ne v$ and $\{u, v\} \in K$. -/
def IsEdge [DecidableEq V] (K : AbstractSimplicialComplex V) (u v : V) : Prop :=
  u ≠ v ∧ ({u, v} : Finset V) ∈ K

/-- Unfolding characterization of `IsEdge`. -/
@[simp, grind =]
theorem isEdge_iff [DecidableEq V] {K : AbstractSimplicialComplex V} {u v : V} :
    IsEdge K u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∈ K :=
  Iff.rfl

/-- Two vertices $u, v \in V$ form a diagonal of $K$ if $u \ne v$ and $\{u, v\} \notin K$. -/
def IsDiagonal [DecidableEq V] (K : AbstractSimplicialComplex V) (u v : V) : Prop :=
  u ≠ v ∧ ({u, v} : Finset V) ∉ K

/-- Unfolding characterization of `IsDiagonal`. -/
@[simp, grind =]
theorem isDiagonal_iff [DecidableEq V] {K : AbstractSimplicialComplex V} {u v : V} :
    IsDiagonal K u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∉ K :=
  Iff.rfl

/-- A diagonal $(u, v)$ of $K$ is small if $u$ and $v$ lie on two triangular faces of $K$ sharing
an edge. -/
def IsSmallDiagonal [DecidableEq V] (K : AbstractSimplicialComplex V) (u v : V) : Prop :=
  IsDiagonal K u v ∧ ∃ a b : V, a ≠ b ∧ ({a, b, u} : Finset V) ∈ K ∧ ({a, b, v} : Finset V) ∈ K

/-- Unfolding characterization of `IsSmallDiagonal`. -/
@[simp, grind =]
theorem isSmallDiagonal_iff [DecidableEq V] {K : AbstractSimplicialComplex V} {u v : V} :
    IsSmallDiagonal K u v ↔
      IsDiagonal K u v ∧
        ∃ a b : V, a ≠ b ∧ ({a, b, u} : Finset V) ∈ K ∧ ({a, b, v} : Finset V) ∈ K :=
  Iff.rfl

/-- Two subsets $S_1, S_2 \subseteq \mathbb{R}^3$ are congruent if an ambient Euclidean isometric
bijection carries $S_1$ onto $S_2$. -/
def AreCongruentSurfaces (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3), g '' S₁ = S₂

/-- Unfolding characterization of `AreCongruentSurfaces`. -/
@[simp, grind =]
theorem areCongruentSurfaces_iff {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))} :
    AreCongruentSurfaces S₁ S₂ ↔
      ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3), g '' S₁ = S₂ :=
  Iff.rfl

/-- Congruence of spatial surfaces is symmetric. -/
theorem AreCongruentSurfaces.symm {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (h : AreCongruentSurfaces S₁ S₂) : AreCongruentSurfaces S₂ S₁ := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g.symm, g.toEquiv.symm_image_image S₁⟩

/-- Two vertex realizations $p, q : V \to \mathbb{R}^3$ are congruent if an ambient Euclidean
isometric bijection sends $p(v)$ to $q(v)$ for every $v \in V$. -/
def AreCongruentRealizations (p q : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3), ∀ v : V, g (p v) = q v

/-- Unfolding characterization of `AreCongruentRealizations`. -/
@[simp, grind =]
theorem areCongruentRealizations_iff {p q : V → EuclideanSpace ℝ (Fin 3)} :
    AreCongruentRealizations p q ↔
      ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3), ∀ v : V, g (p v) = q v :=
  Iff.rfl

/-- Congruent vertex realizations induce congruent polyhedral surfaces in $\mathbb{R}^3$. -/
theorem AreCongruentRealizations.areCongruentSurfaces {K : AbstractSimplicialComplex V}
    {p q : V → EuclideanSpace ℝ (Fin 3)} (h : AreCongruentRealizations p q) :
    AreCongruentSurfaces (polyhedronSet K p) (polyhedronSet K q) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  rw [image_polyhedronSet_isometryEquiv, show g ∘ p = q from funext hg]

private lemma inner_eq_of_norm_and_dist_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a₁ a₂ b₁ b₂ : E}
    (ha : ‖b₁‖ = ‖a₁‖) (hb : ‖b₂‖ = ‖a₂‖) (hab : dist b₁ b₂ = dist a₁ a₂) :
    ⟪b₁, b₂⟫ = ⟪a₁, a₂⟫ := by
  have h1 : ‖b₁ - b₂‖ ^ 2 = ‖a₁ - a₂‖ ^ 2 := by
    simp only [← dist_eq_norm, hab]
  rw [norm_sub_sq_real, norm_sub_sq_real, ha, hb] at h1
  linarith

/-- Two vertex placements $p, q : V \to \mathbb{R}^3$ are congruent up to an ambient Euclidean
isometry if and only if they have identical pairwise distances. -/
theorem areCongruentRealizations_iff_forall_dist_eq {p q : V → EuclideanSpace ℝ (Fin 3)} :
    AreCongruentRealizations p q ↔ ∀ u v : V, dist (q u) (q v) = dist (p u) (p v) := by
  constructor
  · rintro ⟨g, hg⟩ u v
    rw [← hg u, ← hg v, g.dist_eq]
  · intro hdist
    rcases isEmpty_or_nonempty V with hEmpty | ⟨⟨v₀⟩⟩
    · exact ⟨IsometryEquiv.refl _, fun v ↦ hEmpty.elim v⟩
    · let a : V → EuclideanSpace ℝ (Fin 3) := fun v ↦ p v - p v₀
      let b : V → EuclideanSpace ℝ (Fin 3) := fun v ↦ q v - q v₀
      have hnorm : ∀ v, ‖b v‖ = ‖a v‖ := by
        intro v
        simpa only [a, b, ← dist_eq_norm] using hdist v v₀
      have hinner : ∀ u v, ⟪b u, b v⟫ = ⟪a u, a v⟫ := fun u v ↦
        inner_eq_of_norm_and_dist_eq (hnorm u) (hnorm v) (by
          simpa only [a, b, dist_eq_norm, sub_sub_sub_cancel_right] using hdist u v)
      let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (Set.range a)
      have htop_span : (⊤ : Submodule ℝ S) ≤ Submodule.span ℝ
          (Set.range fun v : V ↦ (⟨a v, Submodule.subset_span ⟨v, rfl⟩⟩ : S)) := by
        rintro ⟨x, hx⟩ -
        have hmap : Submodule.map S.subtype (Submodule.span ℝ
            (Set.range fun v : V ↦ (⟨a v, Submodule.subset_span ⟨v, rfl⟩⟩ : S))) = S := by
          rw [Submodule.map_span]
          congr 1
          ext z
          simp
        have hx_mem : x ∈ Submodule.map S.subtype (Submodule.span ℝ
            (Set.range fun v : V ↦ (⟨a v, Submodule.subset_span ⟨v, rfl⟩⟩ : S))) := by
          rwa [hmap]
        rcases Submodule.mem_map.mp hx_mem with ⟨y, hy, hyx⟩
        have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
        rwa [← hy_eq]
      let B : Module.Basis _ ℝ S := Module.Basis.ofSpan htop_span
      have hB_mem : ∀ i, (B i : S) ∈ Set.range fun v : V ↦
          (⟨a v, Submodule.subset_span ⟨v, rfl⟩⟩ : S) :=
        fun i ↦ Module.Basis.ofSpan_subset htop_span ⟨i, rfl⟩
      choose idx hidx using hB_mem
      have hB_val : ∀ i, ((B i : S) : EuclideanSpace ℝ (Fin 3)) = a (idx i) :=
        fun i ↦ (congrArg Subtype.val (hidx i)).symm
      let Llin : S →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := B.constr ℝ fun i ↦ b (idx i)
      have hL_basis : ∀ i, Llin (B i) = b (idx i) := fun i ↦ B.constr_basis ℝ _ i
      have hL_norm : ∀ x : S, ‖Llin x‖ = ‖x‖ := by
        intro x
        rw [← Submodule.norm_coe x, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        have hx : x = (B.repr x).sum fun i c ↦ c • B i := (B.linearCombination_repr x).symm
        have hx_coe : (x : EuclideanSpace ℝ (Fin 3)) =
            (B.repr x).sum fun i c ↦ c • (B i : EuclideanSpace ℝ (Fin 3)) := by
          have := congrArg S.subtype hx
          simpa [Finsupp.sum, map_sum, map_smul] using this
        have hLx : Llin x = (B.repr x).sum fun i c ↦ c • b (idx i) := by
          conv_lhs => rw [hx]
          simp [Finsupp.sum, map_sum, map_smul, hL_basis]
        rw [hLx, hx_coe]
        simp only [Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left, inner_smul_right,
          hB_val, hinner]
      let Liso : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        { toLinearMap := Llin, norm_map' := hL_norm }
      have hL_apply_a : ∀ v : V, Liso ⟨a v, Submodule.subset_span ⟨v, rfl⟩⟩ = b v := by
        intro v
        let av : S := ⟨a v, Submodule.subset_span ⟨v, rfl⟩⟩
        suffices ‖Liso av - b v‖ ^ 2 = 0 by
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
        rw [norm_sub_sq_real, Liso.norm_map, ← Submodule.norm_coe av]
        have h1 : ‖(av : EuclideanSpace ℝ (Fin 3))‖ = ‖a v‖ := rfl
        have h2 : ⟪Liso av, b v⟫ = ⟪a v, a v⟫ := by
          have hav : av = (B.repr av).sum fun i c ↦ c • B i := (B.linearCombination_repr av).symm
          have hav_coe : a v =
              (B.repr av).sum fun i c ↦ c • (B i : EuclideanSpace ℝ (Fin 3)) := by
            have := congrArg S.subtype hav
            simpa [av, Finsupp.sum, map_sum, map_smul] using this
          have hLav : Liso av = (B.repr av).sum fun i c ↦ c • b (idx i) := by
            change Llin av = _
            conv_lhs => rw [hav]
            simp [Finsupp.sum, map_sum, map_smul, hL_basis]
          calc ⟪Liso av, b v⟫
              = ∑ i ∈ (B.repr av).support, B.repr av i * ⟪b (idx i), b v⟫ := by
                  rw [hLav]; simp [Finsupp.sum, sum_inner, real_inner_smul_left]
            _ = ∑ i ∈ (B.repr av).support, B.repr av i * ⟪a (idx i), a v⟫ := by
                  simp only [hinner]
            _ = ⟪(B.repr av).sum (fun i c ↦ c • (B i : EuclideanSpace ℝ (Fin 3))), a v⟫ := by
                  simp [Finsupp.sum, sum_inner, real_inner_smul_left, hB_val]
            _ = ⟪a v, a v⟫ := by rw [← hav_coe]
        rw [h1, hnorm v, h2, real_inner_self_eq_norm_sq]
        ring
      let Lext : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := Liso.extend
      let Lequiv : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        Lext.toLinearIsometryEquiv rfl
      let gAff : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        ((AffineIsometryEquiv.vaddConst ℝ (p v₀)).symm.trans
          Lequiv.toAffineIsometryEquiv).trans (AffineIsometryEquiv.vaddConst ℝ (q v₀))
      refine ⟨gAff.toIsometryEquiv, fun v ↦ ?_⟩
      change Lequiv (p v - p v₀) + q v₀ = q v
      have hmem : p v - p v₀ ∈ S := Submodule.subset_span ⟨v, rfl⟩
      have hext : Lequiv (p v - p v₀) = Liso ⟨p v - p v₀, hmem⟩ :=
        Liso.extend_apply ⟨p v - p v₀, hmem⟩
      rw [hext, hL_apply_a v]
      exact sub_add_cancel (q v) (q v₀)

/-- Side-side-side (SSS) congruence for triangles in $\mathbb{R}^3$: two triples of points with
matching pairwise distances are related by an ambient Euclidean isometric bijection, which carries
the convex hull of the first triangle onto the convex hull of the second. -/
theorem exists_isometryEquiv_triangle_of_dist_eq
    {a₁ b₁ c₁ a₂ b₂ c₂ : EuclideanSpace ℝ (Fin 3)}
    (hab : dist a₂ b₂ = dist a₁ b₁) (hac : dist a₂ c₂ = dist a₁ c₁)
    (hbc : dist b₂ c₂ = dist b₁ c₁) :
    ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3),
      g a₁ = a₂ ∧ g b₁ = b₂ ∧ g c₁ = c₂ ∧
      g '' convexHull ℝ ({a₁, b₁, c₁} : Set (EuclideanSpace ℝ (Fin 3))) =
        convexHull ℝ ({a₂, b₂, c₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
  let p₁ : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![a₁, b₁, c₁]
  let p₂ : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![a₂, b₂, c₂]
  have hdist : ∀ i j : Fin 3, dist (p₂ i) (p₂ j) = dist (p₁ i) (p₁ j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [p₁, p₂, hab, hac, hbc, dist_comm]
  obtain ⟨g, hg⟩ := areCongruentRealizations_iff_forall_dist_eq.mpr hdist
  have ha : g a₁ = a₂ := hg 0
  have hb : g b₁ = b₂ := hg 1
  have hc : g c₁ = c₂ := hg 2
  refine ⟨g, ha, hb, hc, ?_⟩
  let A := g.toRealAffineIsometryEquiv
  have hcoe : (A.toAffineMap : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = g := rfl
  have himg := A.toAffineMap.image_convexHull
    ({a₁, b₁, c₁} : Set (EuclideanSpace ℝ (Fin 3)))
  rw [hcoe, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, ha, hb, hc] at himg
  exact himg

/-- Convex-hull vertex diameter bound: if all pairwise vertex distances are at most $D$, then all
points on the realized polyhedral surface `polyhedronSet K q` have pairwise distance at most $D$. -/
theorem dist_le_of_mem_polyhedronSet {K : AbstractSimplicialComplex V}
    {q : V → EuclideanSpace ℝ (Fin 3)} {D : ℝ}
    (hD : ∀ u v : V, dist (q u) (q v) ≤ D)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ polyhedronSet K q)
    (hy : y ∈ polyhedronSet K q) :
    dist x y ≤ D := by
  have hx_hull := polyhedronSet_subset_convexHull_range K q hx
  have hy_hull := polyhedronSet_subset_convexHull_range K q hy
  have h_sub : Set.range q ⊆ Metric.closedBall y D := by
    rintro _ ⟨u, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    have hy_ball : y ∈ Metric.closedBall (q u) D := by
      refine convexHull_min ?_ (convex_closedBall (q u) D) hy_hull
      rintro _ ⟨v, rfl⟩
      rw [Metric.mem_closedBall]
      exact hD v u
    rwa [Metric.mem_closedBall] at hy_ball
  have hx_ball := convexHull_min h_sub (convex_closedBall y D) hx_hull
  rwa [Metric.mem_closedBall] at hx_ball

/-- Strict vertex-diameter non-congruence criterion: if every pair of vertices of $q$ is at
distance $\le D$ while two vertices of $p$ lie at distance $> D$, then the realized surfaces
`polyhedronSet K p` and `polyhedronSet K q` are not congruent in $\mathbb{R}^3$. -/
theorem not_areCongruentSurfaces_of_strict_diameter {K : AbstractSimplicialComplex V}
    {p q : V → EuclideanSpace ℝ (Fin 3)} {D : ℝ} {u₀ v₀ : V}
    (hD : ∀ u v : V, dist (q u) (q v) ≤ D) (hlt : D < dist (p u₀) (p v₀)) :
    ¬ AreCongruentSurfaces (polyhedronSet K p) (polyhedronSet K q) := by
  rintro ⟨g, hg⟩
  have hu : g (p u₀) ∈ polyhedronSet K q := hg ▸ ⟨p u₀, vertex_mem_polyhedronSet K p u₀, rfl⟩
  have hv : g (p v₀) ∈ polyhedronSet K q := hg ▸ ⟨p v₀, vertex_mem_polyhedronSet K p v₀, rfl⟩
  have hle := dist_le_of_mem_polyhedronSet hD hu hv
  rw [g.dist_eq] at hle
  exact not_lt_of_ge hle hlt

/-- Symmetric form of `not_areCongruentSurfaces_of_strict_diameter`. -/
theorem not_areCongruentSurfaces_of_strict_diameter_symm {K : AbstractSimplicialComplex V}
    {p q : V → EuclideanSpace ℝ (Fin 3)} {D : ℝ} {u₀ v₀ : V}
    (hD : ∀ u v : V, dist (q u) (q v) ≤ D) (hlt : D < dist (p u₀) (p v₀)) :
    ¬ AreCongruentSurfaces (polyhedronSet K q) (polyhedronSet K p) :=
  fun h ↦ not_areCongruentSurfaces_of_strict_diameter hD hlt h.symm

/-- A continuous 1-parameter vertex deformation $P : \mathbb{R} \to V \to \mathbb{R}^3$ on
$[\alpha, \beta)$ starting at $p_0 = P(\alpha)$, preserving all edge lengths of $K$, and such that
for every $t \in (\alpha, \beta)$ the vertex realization $P(t)$ is not congruent to $p_0$. -/
def IsParameterizedFlex (K : AbstractSimplicialComplex V) [DecidableEq V]
    (p₀ : V → EuclideanSpace ℝ (Fin 3)) (α β : ℝ)
    (P : ℝ → V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  α < β ∧ P α = p₀ ∧
    (∀ v : V, ContinuousOn (fun t ↦ P t v) (Set.Ico α β)) ∧
    (∀ t ∈ Set.Ico α β, ∀ u v : V, ({u, v} : Finset V) ∈ K →
      dist (P t u) (P t v) = dist (p₀ u) (p₀ v)) ∧
    (∀ t ∈ Set.Ioo α β, ¬ AreCongruentRealizations p₀ (P t))

/-- Unfolding characterization of `IsParameterizedFlex`. -/
@[simp, grind =]
theorem isParameterizedFlex_iff [DecidableEq V] {K : AbstractSimplicialComplex V}
    {p₀ : V → EuclideanSpace ℝ (Fin 3)} {α β : ℝ} {P : ℝ → V → EuclideanSpace ℝ (Fin 3)} :
    IsParameterizedFlex K p₀ α β P ↔
      α < β ∧ P α = p₀ ∧
        (∀ v : V, ContinuousOn (fun t ↦ P t v) (Set.Ico α β)) ∧
        (∀ t ∈ Set.Ico α β, ∀ u v : V, ({u, v} : Finset V) ∈ K →
          dist (P t u) (P t v) = dist (p₀ u) (p₀ v)) ∧
        (∀ t ∈ Set.Ioo α β, ¬ AreCongruentRealizations p₀ (P t)) :=
  Iff.rfl

/-- A spatial flex of a polyhedral surface $(K, p_0)$ on $[\alpha, \beta)$: a continuous
edge-length-preserving vertex deformation starting at $p_0$ whose realized surfaces
`polyhedronSet K (P t)` for $t \in (\alpha, \beta)$ are not congruent in $\mathbb{R}^3$ to
`polyhedronSet K p₀`. -/
def IsSpatialFlex (K : AbstractSimplicialComplex V) [DecidableEq V]
    (p₀ : V → EuclideanSpace ℝ (Fin 3)) (α β : ℝ)
    (P : ℝ → V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  α < β ∧ P α = p₀ ∧
    (∀ v : V, ContinuousOn (fun t ↦ P t v) (Set.Ico α β)) ∧
    (∀ t ∈ Set.Ico α β, ∀ u v : V, ({u, v} : Finset V) ∈ K →
      dist (P t u) (P t v) = dist (p₀ u) (p₀ v)) ∧
    (∀ t ∈ Set.Ioo α β, ¬ AreCongruentSurfaces (polyhedronSet K p₀) (polyhedronSet K (P t)))

/-- Unfolding characterization of `IsSpatialFlex`. -/
@[simp, grind =]
theorem isSpatialFlex_iff [DecidableEq V] {K : AbstractSimplicialComplex V}
    {p₀ : V → EuclideanSpace ℝ (Fin 3)} {α β : ℝ} {P : ℝ → V → EuclideanSpace ℝ (Fin 3)} :
    IsSpatialFlex K p₀ α β P ↔
      α < β ∧ P α = p₀ ∧
        (∀ v : V, ContinuousOn (fun t ↦ P t v) (Set.Ico α β)) ∧
        (∀ t ∈ Set.Ico α β, ∀ u v : V, ({u, v} : Finset V) ∈ K →
          dist (P t u) (P t v) = dist (p₀ u) (p₀ v)) ∧
        (∀ t ∈ Set.Ioo α β, ¬ AreCongruentSurfaces (polyhedronSet K p₀) (polyhedronSet K (P t))) :=
  Iff.rfl

/-- Every spatial flex is in particular a parameterized flex. -/
theorem IsSpatialFlex.isParameterizedFlex [DecidableEq V] {K : AbstractSimplicialComplex V}
    {p₀ : V → EuclideanSpace ℝ (Fin 3)} {α β : ℝ} {P : ℝ → V → EuclideanSpace ℝ (Fin 3)}
    (h : IsSpatialFlex K p₀ α β P) :
    IsParameterizedFlex K p₀ α β P := by
  obtain ⟨hαβ, hPα, hcont, hdist, hnot⟩ := h
  exact ⟨hαβ, hPα, hcont, hdist, fun t ht hcongr ↦ hnot t ht hcongr.areCongruentSurfaces⟩

/-- Restricting a parameterized flex on $[\alpha, \beta)$ to a nonempty initial subinterval
$[\alpha, \beta')$ with $\alpha < \beta' \le \beta$ yields a parameterized flex. -/
theorem IsParameterizedFlex.mono_right [DecidableEq V] {K : AbstractSimplicialComplex V}
    {p₀ : V → EuclideanSpace ℝ (Fin 3)} {α β β' : ℝ} {P : ℝ → V → EuclideanSpace ℝ (Fin 3)}
    (h : IsParameterizedFlex K p₀ α β P) (hα : α < β') (hβ : β' ≤ β) :
    IsParameterizedFlex K p₀ α β' P := by
  obtain ⟨_, hPα, hcont, hdist, hnot⟩ := h
  exact ⟨hα, hPα, fun v ↦ (hcont v).mono (Set.Ico_subset_Ico_right hβ),
    fun t ht ↦ hdist t (Set.Ico_subset_Ico_right hβ ht),
    fun t ht ↦ hnot t (Set.Ioo_subset_Ioo_right hβ ht)⟩

/-- Restricting a spatial flex on $[\alpha, \beta)$ to a nonempty initial subinterval
$[\alpha, \beta')$ with $\alpha < \beta' \le \beta$ yields a spatial flex. -/
theorem IsSpatialFlex.mono_right [DecidableEq V] {K : AbstractSimplicialComplex V}
    {p₀ : V → EuclideanSpace ℝ (Fin 3)} {α β β' : ℝ} {P : ℝ → V → EuclideanSpace ℝ (Fin 3)}
    (h : IsSpatialFlex K p₀ α β P) (hα : α < β') (hβ : β' ≤ β) :
    IsSpatialFlex K p₀ α β' P := by
  obtain ⟨_, hPα, hcont, hdist, hnot⟩ := h
  exact ⟨hα, hPα, fun v ↦ (hcont v).mono (Set.Ico_subset_Ico_right hβ),
    fun t ht ↦ hdist t (Set.Ico_subset_Ico_right hβ ht),
    fun t ht ↦ hnot t (Set.Ioo_subset_Ioo_right hβ ht)⟩

/-- Along any spatial flex, every triangular face $\{u, v, w\} \in K$ is congruent at every
parameter $t \in [\alpha, \beta)$ to its initial face via an ambient Euclidean isometry. -/
theorem IsSpatialFlex.exists_face_congruence [DecidableEq V] {K : AbstractSimplicialComplex V}
    {p₀ : V → EuclideanSpace ℝ (Fin 3)} {α β : ℝ} {P : ℝ → V → EuclideanSpace ℝ (Fin 3)}
    (h : IsSpatialFlex K p₀ α β P) {t : ℝ} (ht : t ∈ Set.Ico α β) {u v w : V}
    (hface : ({u, v, w} : Finset V) ∈ K) :
    ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3),
      g (p₀ u) = P t u ∧ g (p₀ v) = P t v ∧ g (p₀ w) = P t w ∧
      g '' convexHull ℝ ({p₀ u, p₀ v, p₀ w} : Set (EuclideanSpace ℝ (Fin 3))) =
        convexHull ℝ ({P t u, P t v, P t w} : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨_, _, _, hdist, _⟩ := h
  have sub_mem : ∀ a b : V, ({a, b} : Finset V) ⊆ ({u, v, w} : Finset V) →
      ({a, b} : Finset V) ∈ K := fun a b hsub ↦
    (K.isRelLowerSet_faces hface).2 hsub ⟨a, by simp⟩
  have huv : dist (P t u) (P t v) = dist (p₀ u) (p₀ v) :=
    hdist t ht u v (sub_mem u v (by intro x hx; simp at hx ⊢; tauto))
  have huw : dist (P t u) (P t w) = dist (p₀ u) (p₀ w) :=
    hdist t ht u w (sub_mem u w (by intro x hx; simp at hx ⊢; tauto))
  have hvw : dist (P t v) (P t w) = dist (p₀ v) (p₀ w) :=
    hdist t ht v w (sub_mem v w (by intro x hx; simp at hx ⊢; tauto))
  exact exists_isometryEquiv_triangle_of_dist_eq huv huw hvw

/-- A polyhedral surface $(K, p_0)$ is flexible if it admits a spatial flex on some interval
$[\alpha, \beta)$. -/
def IsFlexiblePolyhedron (K : AbstractSimplicialComplex V) [DecidableEq V]
    (p₀ : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ α β : ℝ, ∃ P : ℝ → V → EuclideanSpace ℝ (Fin 3), IsSpatialFlex K p₀ α β P

/-- Unfolding characterization of `IsFlexiblePolyhedron`. -/
@[simp, grind =]
theorem isFlexiblePolyhedron_iff [DecidableEq V] {K : AbstractSimplicialComplex V}
    {p₀ : V → EuclideanSpace ℝ (Fin 3)} :
    IsFlexiblePolyhedron K p₀ ↔
      ∃ α β : ℝ, ∃ P : ℝ → V → EuclideanSpace ℝ (Fin 3), IsSpatialFlex K p₀ α β P :=
  Iff.rfl

/-- By reparameterizing time via $t \mapsto t + \alpha$, flexibility of $(K, p_0)$ is equivalent to
the existence of a spatial flex on $[0, \beta)$ for some $\beta > 0$. -/
theorem isFlexiblePolyhedron_iff_exists_zero [DecidableEq V] {K : AbstractSimplicialComplex V}
    {p₀ : V → EuclideanSpace ℝ (Fin 3)} :
    IsFlexiblePolyhedron K p₀ ↔
      ∃ β > 0, ∃ P : ℝ → V → EuclideanSpace ℝ (Fin 3), IsSpatialFlex K p₀ 0 β P := by
  constructor
  · rintro ⟨α, β, P, hαβ, hPα, hcont, hdist, hnot⟩
    refine ⟨β - α, sub_pos.mpr hαβ, fun t ↦ P (t + α), sub_pos.mpr hαβ, ?_, ?_, ?_, ?_⟩
    · simpa using hPα
    · intro v
      have hmaps : Set.MapsTo (fun t : ℝ ↦ t + α) (Set.Ico 0 (β - α)) (Set.Ico α β) := by
        rintro t ⟨ht0, ht1⟩
        exact ⟨by linarith, by linarith⟩
      exact (hcont v).comp (continuous_id.add continuous_const).continuousOn hmaps
    · rintro t ⟨ht0, ht1⟩ u v huv
      exact hdist (t + α) ⟨by linarith, by linarith⟩ u v huv
    · rintro t ⟨ht0, ht1⟩
      exact hnot (t + α) ⟨by linarith, by linarith⟩
  · rintro ⟨β, _, P, hflex⟩
    exact ⟨0, β, P, hflex⟩

end FlexesAndCongruence

section DihedralAngles

private def fin3NeZeroEquiv : {x : Fin 3 // x ≠ 0} ≃ Fin 2 where
  toFun x := ⟨x.1.val - 1, by omega⟩
  invFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  left_inv x := by
    ext
    have := x.2
    have : x.1.val ≠ 0 := fun h ↦ this (Fin.ext h)
    simp
    omega
  right_inv i := by
    ext
    simp

private def fin4NeZeroEquiv : {x : Fin 4 // x ≠ 0} ≃ Fin 3 where
  toFun x := ⟨x.1.val - 1, by omega⟩
  invFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  left_inv x := by
    ext
    have := x.2
    have : x.1.val ≠ 0 := fun h ↦ this (Fin.ext h)
    simp
    omega
  right_inv i := by
    ext
    simp

/-- The component of $p_c - p_a$ orthogonal to the edge vector $p_b - p_a$ in $\mathbb{R}^3$. -/
noncomputable def normalComp (pa pb pc : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (pc - pa) - (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa)

/-- Explicit formula for `normalComp` via orthogonal projection onto `pb - pa`. -/
theorem normalComp_def (pa pb pc : EuclideanSpace ℝ (Fin 3)) :
    normalComp pa pb pc =
      (pc - pa) - (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa) :=
  rfl

/-- The vector `normalComp pa pb pc` is orthogonal to the edge direction $p_b - p_a$. -/
@[simp]
theorem inner_normalComp_sub (pa pb pc : EuclideanSpace ℝ (Fin 3)) :
    ⟪normalComp pa pb pc, pb - pa⟫ = 0 := by
  rw [normalComp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases eq_or_ne (pb - pa) 0 with h0 | hne
  · simp [h0]
  · have hpos : ‖pb - pa‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    rw [div_mul_cancel₀ _ hpos, sub_self]

/-- Reversing the orientation of the edge $(p_a, p_b)$ leaves `normalComp` unchanged. -/
theorem normalComp_swap (pa pb pc : EuclideanSpace ℝ (Fin 3)) :
    normalComp pb pa pc = normalComp pa pb pc := by
  rcases eq_or_ne pa pb with rfl | hab
  · rfl
  · have hne : pb - pa ≠ 0 := sub_ne_zero.mpr hab.symm
    have hnsq : ‖pb - pa‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hnorm : ‖pa - pb‖ ^ 2 = ‖pb - pa‖ ^ 2 := by rw [norm_sub_rev]
    have hrel : pc - pb = (pc - pa) - (pb - pa) := by abel
    have hrev : pa - pb = -(pb - pa) := by abel
    have hinner : ⟪pc - pb, pa - pb⟫ = ‖pb - pa‖ ^ 2 - ⟪pc - pa, pb - pa⟫ := by
      rw [hrel, hrev, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have hdiv : (‖pb - pa‖ ^ 2 - ⟪pc - pa, pb - pa⟫) / ‖pb - pa‖ ^ 2 =
        1 - ⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2 := by
      field_simp [hnsq]
    rw [normalComp, normalComp, hnorm, hinner, hrel, hrev, hdiv, smul_neg, sub_smul, one_smul]
    abel

/-- Applying an isometric bijection of $\mathbb{R}^3$ pushes `normalComp` forward along its
underlying linear isometry. -/
theorem normalComp_map_isometry (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    (pa pb pc : EuclideanSpace ℝ (Fin 3)) :
    normalComp (g pa) (g pb) (g pc) =
      g.toRealAffineIsometryEquiv.linearIsometryEquiv (normalComp pa pb pc) := by
  have hsub : ∀ x y, g x - g y =
      g.toRealAffineIsometryEquiv.linearIsometryEquiv (x - y) :=
    fun x y ↦ (g.toRealAffineIsometryEquiv.map_vsub x y).symm
  rw [normalComp_def, normalComp_def, hsub pc pa, hsub pb pa,
    g.toRealAffineIsometryEquiv.linearIsometryEquiv.inner_map_map,
    g.toRealAffineIsometryEquiv.linearIsometryEquiv.norm_map]
  simp only [map_sub, map_smul]

/-- The unoriented dihedral angle in $[0, \pi]$ at the edge $(p_a, p_b)$ between the triangles
$(p_a, p_b, p_c)$ and $(p_a, p_b, p_d)$, defined as the angle between their normal components. -/
noncomputable def dihedralAngle (pa pb pc pd : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  InnerProductGeometry.angle (normalComp pa pb pc) (normalComp pa pb pd)

/-- Explicit formula for `dihedralAngle` as the unoriented angle between normal components. -/
theorem dihedralAngle_def (pa pb pc pd : EuclideanSpace ℝ (Fin 3)) :
    dihedralAngle pa pb pc pd =
      InnerProductGeometry.angle (normalComp pa pb pc) (normalComp pa pb pd) :=
  rfl

/-- Every unoriented dihedral angle is nonnegative. -/
theorem dihedralAngle_nonneg (pa pb pc pd : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ dihedralAngle pa pb pc pd :=
  InnerProductGeometry.angle_nonneg _ _

/-- Every unoriented dihedral angle is at most $\pi$. -/
theorem dihedralAngle_le_pi (pa pb pc pd : EuclideanSpace ℝ (Fin 3)) :
    dihedralAngle pa pb pc pd ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

/-- Swapping the endpoints of the shared edge preserves `dihedralAngle`. -/
theorem dihedralAngle_swap_edge (pa pb pc pd : EuclideanSpace ℝ (Fin 3)) :
    dihedralAngle pb pa pc pd = dihedralAngle pa pb pc pd := by
  rw [dihedralAngle, dihedralAngle, normalComp_swap pb pa pc, normalComp_swap pb pa pd]

/-- Swapping the two opposite vertices preserves `dihedralAngle`. -/
theorem dihedralAngle_swap_opp (pa pb pc pd : EuclideanSpace ℝ (Fin 3)) :
    dihedralAngle pa pb pd pc = dihedralAngle pa pb pc pd :=
  InnerProductGeometry.angle_comm _ _

/-- Dihedral angles are invariant under ambient Euclidean isometric bijections. -/
@[simp]
theorem dihedralAngle_map_isometry (g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))
    (pa pb pc pd : EuclideanSpace ℝ (Fin 3)) :
    dihedralAngle (g pa) (g pb) (g pc) (g pd) = dihedralAngle pa pb pc pd := by
  rw [dihedralAngle, normalComp_map_isometry, normalComp_map_isometry]
  exact g.toRealAffineIsometryEquiv.linearIsometryEquiv.toLinearIsometry.angle_map _ _

/-- For $p_a \ne p_b$, the orthogonal component `normalComp pa pb pc` is nonzero if and only if
the triple $(p_a, p_b, p_c)$ is affinely independent. -/
theorem normalComp_ne_zero_iff_affineIndependent {pa pb pc : EuclideanSpace ℝ (Fin 3)}
    (hab : pa ≠ pb) :
    normalComp pa pb pc ≠ 0 ↔ AffineIndependent ℝ ![pa, pb, pc] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![pa, pb, pc] 0]
  let f2 : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![pb - pa, pc - pa]
  have hli_iff : (LinearIndependent ℝ fun i : {x : Fin 3 // x ≠ 0} ↦
      (![pa, pb, pc] i -ᵥ ![pa, pb, pc] 0 : EuclideanSpace ℝ (Fin 3))) ↔
      LinearIndependent ℝ f2 := by
    refine linearIndependent_equiv' fin3NeZeroEquiv
      (f := f2)
      (g := fun i : {x : Fin 3 // x ≠ 0} ↦
        (![pa, pb, pc] i -ᵥ ![pa, pb, pc] 0 : EuclideanSpace ℝ (Fin 3))) ?_
    ext ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
  rw [hli_iff, LinearIndependent.pair_iff]
  have hbe : pb - pa ≠ 0 := sub_ne_zero.mpr hab.symm
  constructor
  · intro hnc s t hst
    have hin : ⟪normalComp pa pb pc, s • (pb - pa) + t • (pc - pa)⟫ = 0 := by
      rw [hst, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_normalComp_sub,
      mul_zero, zero_add] at hin
    have hinner_nc : ⟪normalComp pa pb pc, pc - pa⟫ = ‖normalComp pa pb pc‖ ^ 2 := by
      calc ⟪normalComp pa pb pc, pc - pa⟫
          = ⟪normalComp pa pb pc, normalComp pa pb pc +
              (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa)⟫ := by
              congr 1; simp [normalComp]
        _ = ‖normalComp pa pb pc‖ ^ 2 := by
              rw [inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right,
                inner_normalComp_sub, mul_zero, add_zero]
    rw [hinner_nc] at hin
    have ht0 : t = 0 := (mul_eq_zero.mp hin).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hnc))
    subst ht0
    simp only [zero_smul, add_zero, smul_eq_zero] at hst
    exact ⟨hst.resolve_right hbe, rfl⟩
  · intro hli hnc
    have hrel : (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa) + (-1 : ℝ) • (pc - pa) = 0 := by
      have h0 : (pc - pa) - (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa) = 0 := hnc
      calc (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa) + (-1 : ℝ) • (pc - pa)
          = -((pc - pa) - (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa)) := by module
        _ = 0 := by rw [h0, neg_zero]
    have hzero := (hli (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) (-1) hrel).2
    norm_num at hzero

/-- An affinely independent triangle $(p_a, p_b, p_c)$ has nonzero normal component to $(p_a, p_b)$.
-/
theorem normalComp_ne_zero_of_affineIndependent {pa pb pc : EuclideanSpace ℝ (Fin 3)}
    (h : AffineIndependent ℝ ![pa, pb, pc]) :
    normalComp pa pb pc ≠ 0 := by
  have hab : pa ≠ pb := fun heq ↦ by
    have hinj : (0 : Fin 3) = 1 := h.injective (show ![pa, pb, pc] 0 = ![pa, pb, pc] 1 from heq)
    omega
  exact (normalComp_ne_zero_iff_affineIndependent hab).mpr h

/-- Explicit formula for `‖normalComp pa pb pc‖ ^ 2` in terms of the three side lengths of
triangle $(p_a, p_b, p_c)$. -/
theorem norm_normalComp_sq_eq_of_ne {pa pb pc : EuclideanSpace ℝ (Fin 3)} (hab : pa ≠ pb) :
    ‖normalComp pa pb pc‖ ^ 2 =
      dist pa pc ^ 2 -
        ((dist pa pc ^ 2 + dist pa pb ^ 2 - dist pb pc ^ 2) / (2 * dist pa pb)) ^ 2 := by
  have hdab : dist pa pb ≠ 0 := dist_ne_zero.mpr hab
  have hnorm_ab : ‖pb - pa‖ = dist pa pb := by rw [← dist_eq_norm, dist_comm]
  have hnorm_ac : ‖pc - pa‖ = dist pa pc := by rw [← dist_eq_norm, dist_comm]
  have hbc : dist pb pc ^ 2 = dist pa pc ^ 2 + dist pa pb ^ 2 - 2 * ⟪pc - pa, pb - pa⟫ := by
    have : pc - pb = (pc - pa) - (pb - pa) := by abel
    rw [dist_comm pb pc, dist_eq_norm, this, norm_sub_sq_real, hnorm_ac, hnorm_ab]
    ring
  have hinner : ⟪pc - pa, pb - pa⟫ =
      (dist pa pc ^ 2 + dist pa pb ^ 2 - dist pb pc ^ 2) / 2 := by linarith
  have hdecomp : pc - pa = normalComp pa pb pc +
      (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa) := by simp [normalComp]
  have horth : ⟪normalComp pa pb pc,
      (⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa)⟫ = 0 := by
    rw [inner_smul_right, inner_normalComp_sub, mul_zero]
  have hpyth : ‖pc - pa‖ ^ 2 = ‖normalComp pa pb pc‖ ^ 2 +
      ‖(⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2) • (pb - pa)‖ ^ 2 := by
    nth_rw 1 [hdecomp]
    rw [norm_add_sq_real, horth]
    ring
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_ac, hnorm_ab, hinner] at hpyth
  have hsimp : ((dist pa pc ^ 2 + dist pa pb ^ 2 - dist pb pc ^ 2) / 2 / dist pa pb ^ 2) ^ 2 *
      dist pa pb ^ 2 =
      ((dist pa pc ^ 2 + dist pa pb ^ 2 - dist pb pc ^ 2) / (2 * dist pa pb)) ^ 2 := by
    field_simp [hdab]
  linarith

/-- **Dihedral Cosine Law**: for $p_a \ne p_b$, the squared distance between the opposite vertices
$p_c$ and $p_d$ is determined by the five incident edge lengths and the cosine of the dihedral
angle at $(p_a, p_b)$. -/
theorem dist_sq_opp_eq_of_dihedralAngle {pa pb pc pd : EuclideanSpace ℝ (Fin 3)}
    (hab : pa ≠ pb) :
    dist pc pd ^ 2 =
      (((dist pa pc ^ 2 + dist pa pb ^ 2 - dist pb pc ^ 2) -
          (dist pa pd ^ 2 + dist pa pb ^ 2 - dist pb pd ^ 2)) / (2 * dist pa pb)) ^ 2 +
        ‖normalComp pa pb pc‖ ^ 2 + ‖normalComp pa pb pd‖ ^ 2 -
        2 * ‖normalComp pa pb pc‖ * ‖normalComp pa pb pd‖ *
          Real.cos (dihedralAngle pa pb pc pd) := by
  have hdab : dist pa pb ≠ 0 := dist_ne_zero.mpr hab
  have hnorm_ab : ‖pb - pa‖ = dist pa pb := by rw [← dist_eq_norm, dist_comm]
  have hinner_eq : ∀ q : EuclideanSpace ℝ (Fin 3),
      ⟪q - pa, pb - pa⟫ = (dist pa q ^ 2 + dist pa pb ^ 2 - dist pb q ^ 2) / 2 := by
    intro q
    have hnorm_aq : ‖q - pa‖ = dist pa q := by rw [← dist_eq_norm, dist_comm]
    have hrel : q - pb = (q - pa) - (pb - pa) := by abel
    have hsq : dist pb q ^ 2 = dist pa q ^ 2 + dist pa pb ^ 2 - 2 * ⟪q - pa, pb - pa⟫ := by
      rw [dist_comm pb q, dist_eq_norm, hrel, norm_sub_sq_real, hnorm_aq, hnorm_ab]
      ring
    linarith
  set αc := ⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2
  set αd := ⟪pd - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2
  have hdiff : pc - pd = (normalComp pa pb pc - normalComp pa pb pd) +
      (αc - αd) • (pb - pa) := by
    simp only [normalComp, αc, αd, sub_smul]
    abel
  have horth : ⟪normalComp pa pb pc - normalComp pa pb pd, (αc - αd) • (pb - pa)⟫ = 0 := by
    rw [inner_sub_left, inner_smul_right, inner_smul_right, inner_normalComp_sub,
      inner_normalComp_sub]
    ring
  rw [dist_eq_norm, hdiff, norm_add_sq_real, horth, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hnorm_ab]
  have hcos : ⟪normalComp pa pb pc, normalComp pa pb pd⟫ =
      Real.cos (dihedralAngle pa pb pc pd) *
        (‖normalComp pa pb pc‖ * ‖normalComp pa pb pd‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm _ _).symm
  have hαdiff : (αc - αd) ^ 2 * dist pa pb ^ 2 =
      (((dist pa pc ^ 2 + dist pa pb ^ 2 - dist pb pc ^ 2) -
          (dist pa pd ^ 2 + dist pa pb ^ 2 - dist pb pd ^ 2)) / (2 * dist pa pb)) ^ 2 := by
    simp only [αc, αd, hinner_eq pc, hinner_eq pd, hnorm_ab]
    field_simp [hdab]
  rw [hcos, hαdiff]
  ring

/-- Two pairs of nondegenerate triangles sharing five matching edge lengths have the same dihedral
angle at the common edge if and only if their opposite vertices lie at equal distance. -/
theorem dihedralAngle_eq_iff_dist_eq
    {pa₁ pb₁ pc₁ pd₁ pa₂ pb₂ pc₂ pd₂ : EuclideanSpace ℝ (Fin 3)}
    (hab : dist pa₂ pb₂ = dist pa₁ pb₁)
    (hac : dist pa₂ pc₂ = dist pa₁ pc₁) (hbc : dist pb₂ pc₂ = dist pb₁ pc₁)
    (had : dist pa₂ pd₂ = dist pa₁ pd₁) (hbd : dist pb₂ pd₂ = dist pb₁ pd₁)
    (haff_c : AffineIndependent ℝ ![pa₁, pb₁, pc₁])
    (haff_d : AffineIndependent ℝ ![pa₁, pb₁, pd₁]) :
    dihedralAngle pa₁ pb₁ pc₁ pd₁ = dihedralAngle pa₂ pb₂ pc₂ pd₂ ↔
      dist pc₁ pd₁ = dist pc₂ pd₂ := by
  have hne₁ : pa₁ ≠ pb₁ := fun heq ↦ by
    have hinj : (0 : Fin 3) = 1 :=
      haff_c.injective (show ![pa₁, pb₁, pc₁] 0 = ![pa₁, pb₁, pc₁] 1 from heq)
    omega
  have hne₂ : pa₂ ≠ pb₂ := dist_ne_zero.mp (hab.trans_ne (dist_ne_zero.mpr hne₁))
  have hnc₁ : normalComp pa₁ pb₁ pc₁ ≠ 0 := normalComp_ne_zero_of_affineIndependent haff_c
  have hnd₁ : normalComp pa₁ pb₁ pd₁ ≠ 0 := normalComp_ne_zero_of_affineIndependent haff_d
  have hnorm_c : ‖normalComp pa₂ pb₂ pc₂‖ = ‖normalComp pa₁ pb₁ pc₁‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_normalComp_sq_eq_of_ne hne₂, norm_normalComp_sq_eq_of_ne hne₁, hab, hac, hbc]
  have hnorm_d : ‖normalComp pa₂ pb₂ pd₂‖ = ‖normalComp pa₁ pb₁ pd₁‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_normalComp_sq_eq_of_ne hne₂, norm_normalComp_sq_eq_of_ne hne₁, hab, had, hbd]
  have hnc₁_pos : 0 < ‖normalComp pa₁ pb₁ pc₁‖ := norm_pos_iff.mpr hnc₁
  have hnd₁_pos : 0 < ‖normalComp pa₁ pb₁ pd₁‖ := norm_pos_iff.mpr hnd₁
  have hprod_ne : 2 * ‖normalComp pa₁ pb₁ pc₁‖ * ‖normalComp pa₁ pb₁ pd₁‖ ≠ 0 := by
    positivity
  have hlaw₁ := dist_sq_opp_eq_of_dihedralAngle (pc := pc₁) (pd := pd₁) hne₁
  have hlaw₂ := dist_sq_opp_eq_of_dihedralAngle (pc := pc₂) (pd := pd₂) hne₂
  rw [hab, hac, hbc, had, hbd, hnorm_c, hnorm_d] at hlaw₂
  constructor
  · intro hθ
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hlaw₁, hlaw₂, hθ]
  · intro hdist
    have hsq : dist pc₁ pd₁ ^ 2 = dist pc₂ pd₂ ^ 2 := by rw [hdist]
    rw [hlaw₁, hlaw₂] at hsq
    have hcos : Real.cos (dihedralAngle pa₁ pb₁ pc₁ pd₁) =
        Real.cos (dihedralAngle pa₂ pb₂ pc₂ pd₂) := by
      apply mul_left_cancel₀ hprod_ne
      linarith
    exact Real.strictAntiOn_cos.injOn
      ⟨dihedralAngle_nonneg _ _ _ _, dihedralAngle_le_pi _ _ _ _⟩
      ⟨dihedralAngle_nonneg _ _ _ _, dihedralAngle_le_pi _ _ _ _⟩ hcos

/-- Assuming the two adjacent triangles $(p_a, p_b, p_c)$ and $(p_a, p_b, p_d)$ are affinely
independent, their dihedral angle at $(p_a, p_b)$ is neither $0$ nor $\pi$ if and only if the four
vertices $(p_a, p_b, p_c, p_d)$ are affinely independent in $\mathbb{R}^3$. -/
theorem dihedralAngle_ne_zero_and_ne_pi_iff_affineIndependent
    {pa pb pc pd : EuclideanSpace ℝ (Fin 3)}
    (haff_c : AffineIndependent ℝ ![pa, pb, pc])
    (haff_d : AffineIndependent ℝ ![pa, pb, pd]) :
    (dihedralAngle pa pb pc pd ≠ 0 ∧ dihedralAngle pa pb pc pd ≠ Real.pi) ↔
      AffineIndependent ℝ ![pa, pb, pc, pd] := by
  have hab : pa ≠ pb := fun heq ↦ by
    have hinj : (0 : Fin 3) = 1 :=
      haff_c.injective (show ![pa, pb, pc] 0 = ![pa, pb, pc] 1 from heq)
    omega
  have hbe : pb - pa ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnc : normalComp pa pb pc ≠ 0 := normalComp_ne_zero_of_affineIndependent haff_c
  have hnd : normalComp pa pb pd ≠ 0 := normalComp_ne_zero_of_affineIndependent haff_d
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![pa, pb, pc, pd] 0]
  let f3 : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![pb - pa, pc - pa, pd - pa]
  have hli_iff : (LinearIndependent ℝ fun i : {x : Fin 4 // x ≠ 0} ↦
      (![pa, pb, pc, pd] i -ᵥ ![pa, pb, pc, pd] 0 : EuclideanSpace ℝ (Fin 3))) ↔
      LinearIndependent ℝ f3 := by
    refine linearIndependent_equiv' fin4NeZeroEquiv
      (f := f3)
      (g := fun i : {x : Fin 4 // x ≠ 0} ↦
        (![pa, pb, pc, pd] i -ᵥ ![pa, pb, pc, pd] 0 : EuclideanSpace ℝ (Fin 3))) ?_
    ext ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
    · rfl
  rw [hli_iff, Fintype.linearIndependent_iff]
  set αc := ⟪pc - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2
  set αd := ⟪pd - pa, pb - pa⟫ / ‖pb - pa‖ ^ 2
  have hc_eq : pc - pa = normalComp pa pb pc + αc • (pb - pa) := by simp [normalComp, αc]
  have hd_eq : pd - pa = normalComp pa pb pd + αd • (pb - pa) := by simp [normalComp, αd]
  constructor
  · rintro ⟨hne0, hnepi⟩ g hg
    rw [Fin.sum_univ_three] at hg
    simp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have hg_ortho : g 1 • normalComp pa pb pc + g 2 • normalComp pa pb pd +
        (g 0 + g 1 * αc + g 2 * αd) • (pb - pa) = 0 := by
      calc g 1 • normalComp pa pb pc + g 2 • normalComp pa pb pd +
            (g 0 + g 1 * αc + g 2 * αd) • (pb - pa)
          = g 0 • (pb - pa) + g 1 • (normalComp pa pb pc + αc • (pb - pa)) +
              g 2 • (normalComp pa pb pd + αd • (pb - pa)) := by module
        _ = 0 := by rw [← hc_eq, ← hd_eq]; exact hg
    have hin_ab : ⟪g 1 • normalComp pa pb pc + g 2 • normalComp pa pb pd +
        (g 0 + g 1 * αc + g 2 * αd) • (pb - pa), pb - pa⟫ = 0 := by
      rw [hg_ortho, inner_zero_left]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_normalComp_sub, inner_normalComp_sub,
      real_inner_self_eq_norm_sq] at hin_ab
    simp only [mul_zero, add_zero, zero_add] at hin_ab
    have hcoef0 : g 0 + g 1 * αc + g 2 * αd = 0 :=
      (mul_eq_zero.mp hin_ab).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hbe))
    rw [hcoef0, zero_smul, add_zero] at hg_ortho
    have hg2 : g 2 = 0 := by
      by_contra hg2_ne
      have hcol : normalComp pa pb pd = (-g 1 / g 2) • normalComp pa pb pc := by
        have h1 : g 2 • normalComp pa pb pd = (-g 1) • normalComp pa pb pc := by
          calc g 2 • normalComp pa pb pd
              = (g 1 • normalComp pa pb pc + g 2 • normalComp pa pb pd) -
                  g 1 • normalComp pa pb pc := by abel
            _ = (-g 1) • normalComp pa pb pc := by rw [hg_ortho, zero_sub, neg_smul]
        calc normalComp pa pb pd
            = (g 2)⁻¹ • (g 2 • normalComp pa pb pd) := by rw [inv_smul_smul₀ hg2_ne]
          _ = (-g 1 / g 2) • normalComp pa pb pc := by
              rw [h1, smul_smul, div_eq_inv_mul, mul_comm]
      rcases lt_trichotomy (-g 1 / g 2) 0 with hlt | heq0 | hgt
      · exact hnepi (InnerProductGeometry.angle_eq_pi_iff.mpr ⟨hnc, -g 1 / g 2, hlt, hcol⟩)
      · rw [heq0, zero_smul] at hcol
        exact hnd hcol
      · exact hne0 (InnerProductGeometry.angle_eq_zero_iff.mpr ⟨hnc, -g 1 / g 2, hgt, hcol⟩)
    have hg1 : g 1 = 0 := by
      rw [hg2, zero_smul, add_zero, smul_eq_zero] at hg_ortho
      exact hg_ortho.resolve_right hnc
    have hg0 : g 0 = 0 := by
      rw [hg1, hg2] at hcoef0
      linarith
    intro i
    fin_cases i <;> assumption
  · intro hli
    have not_smul : ∀ r : ℝ, normalComp pa pb pd ≠ r • normalComp pa pb pc := by
      intro r hr
      let g : Fin 3 → ℝ := ![r * αc - αd, -r, 1]
      have hsum : ∑ i : Fin 3, g i • f3 i = 0 := by
        rw [Fin.sum_univ_three]
        simp only [g, f3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hc_eq, hd_eq, hr]
        module
      have h2 := hli g hsum 2
      simp [g] at h2
    refine ⟨?_, ?_⟩
    · intro h0
      obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0
      exact not_smul r hr
    · intro hpi
      obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
      exact not_smul r hr

/-- The unoriented dihedral angle of a realized simplicial complex $K$ at a 2-element Finset $e$:
if $e = \{a, b\}$ lies in two distinct triangular faces $\{a, b, c\}, \{a, b, d\} \in K$, this
returns `dihedralAngle (p a) (p b) (p c) (p d)` (defaulting to `0` otherwise). -/
noncomputable def edgeDihedralAngle {V : Type*} (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (e : Finset V) : ℝ := by
  classical
  exact if h : ∃ a b c d : V, e = {a, b} ∧ a ≠ b ∧ c ≠ d ∧ c ∉ e ∧ d ∉ e ∧
      ({a, b, c} : Finset V) ∈ K ∧ ({a, b, d} : Finset V) ∈ K
    then dihedralAngle (p h.choose) (p h.choose_spec.choose)
      (p h.choose_spec.choose_spec.choose) (p h.choose_spec.choose_spec.choose_spec.choose)
    else 0

/-- Definitional expansion of `edgeDihedralAngle`. -/
theorem edgeDihedralAngle_def {V : Type*} (K : AbstractSimplicialComplex V)
    (p : V → EuclideanSpace ℝ (Fin 3)) (e : Finset V) :
    edgeDihedralAngle K p e = by
      classical
      exact if h : ∃ a b c d : V, e = {a, b} ∧ a ≠ b ∧ c ≠ d ∧ c ∉ e ∧ d ∉ e ∧
          ({a, b, c} : Finset V) ∈ K ∧ ({a, b, d} : Finset V) ∈ K
        then dihedralAngle (p h.choose) (p h.choose_spec.choose)
          (p h.choose_spec.choose_spec.choose) (p h.choose_spec.choose_spec.choose_spec.choose)
        else 0 :=
  rfl

private lemma dihedralAngle_eq_of_two_faces {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (p : V → EuclideanSpace ℝ (Fin 3))
    {a b c d a' b' c' d' : V}
    (hab : a ≠ b)
    (huniq : ∀ t ∈ K, t.card = 3 → ({a, b} : Finset V) ⊆ t →
      t = {a, b, c} ∨ t = {a, b, d})
    (heq_e : ({a, b} : Finset V) = {a', b'})
    (hab' : a' ≠ b') (hcd' : c' ≠ d')
    (hc' : c' ∉ ({a, b} : Finset V)) (hd' : d' ∉ ({a, b} : Finset V))
    (habc' : ({a', b', c'} : Finset V) ∈ K) (habd' : ({a', b', d'} : Finset V) ∈ K) :
    dihedralAngle (p a') (p b') (p c') (p d') = dihedralAngle (p a) (p b) (p c) (p d) := by
  have hpair_eq : ∀ x : V, ({a', b', x} : Finset V) = insert x ({a, b} : Finset V) := by
    intro x
    ext z
    have hz : z ∈ ({a, b} : Finset V) ↔ z ∈ ({a', b'} : Finset V) := by rw [heq_e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    tauto
  have hcard_c' : ({a', b', c'} : Finset V).card = 3 := by
    rw [hpair_eq c', Finset.card_insert_of_notMem hc', Finset.card_pair hab]
  have hcard_d' : ({a', b', d'} : Finset V).card = 3 := by
    rw [hpair_eq d', Finset.card_insert_of_notMem hd', Finset.card_pair hab]
  have hsub_c' : ({a, b} : Finset V) ⊆ {a', b', c'} := by
    rw [hpair_eq c']
    exact Finset.subset_insert _ _
  have hsub_d' : ({a, b} : Finset V) ⊆ {a', b', d'} := by
    rw [hpair_eq d']
    exact Finset.subset_insert _ _
  have mem_opp : ∀ x : V, x ∉ ({a, b} : Finset V) →
      (({a', b', x} : Finset V) = {a, b, c} ∨ ({a', b', x} : Finset V) = {a, b, d}) →
      x = c ∨ x = d := by
    intro x hx hcases
    rw [hpair_eq x] at hcases
    rcases hcases with h1 | h2
    · left
      have hx_mem : x ∈ ({a, b, c} : Finset V) := h1 ▸ Finset.mem_insert_self x _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx_mem
      tauto
    · right
      have hx_mem : x ∈ ({a, b, d} : Finset V) := h2 ▸ Finset.mem_insert_self x _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx_mem
      tauto
  have hc'_cases := mem_opp c' hc' (huniq _ habc' hcard_c' hsub_c')
  have hd'_cases := mem_opp d' hd' (huniq _ habd' hcard_d' hsub_d')
  have hedge_cases : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
    have ha' : a' ∈ ({a, b} : Finset V) := by rw [heq_e]; simp
    have hb' : b' ∈ ({a, b} : Finset V) := by rw [heq_e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab'
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab'
  have hopp_cases : (c' = c ∧ d' = d) ∨ (c' = d ∧ d' = c) := by
    rcases hc'_cases with rfl | rfl <;> rcases hd'_cases with rfl | rfl
    · exact absurd rfl hcd'
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hcd'
  rcases hedge_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hopp_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact dihedralAngle_swap_opp _ _ _ _
  · exact dihedralAngle_swap_edge _ _ _ _
  · rw [dihedralAngle_swap_edge, dihedralAngle_swap_opp]

/-- Whenever an edge $\{a, b\}$ of $K$ is contained in exactly two 3-element faces
$\{a, b, c\}$ and $\{a, b, d\}$ of $K$, `edgeDihedralAngle K p {a, b}` agrees with
`dihedralAngle (p a) (p b) (p c) (p d)` independently of vertex ordering. -/
theorem edgeDihedralAngle_eq {V : Type*} [inst1 : DecidableEq V]
    (K : AbstractSimplicialComplex V) (p : V → EuclideanSpace ℝ (Fin 3)) {a b c d : V}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∉ ({a, b} : Finset V)) (hd : d ∉ ({a, b} : Finset V))
    (habc : ({a, b, c} : Finset V) ∈ K) (habd : ({a, b, d} : Finset V) ∈ K)
    (huniq : ∀ t ∈ K, t.card = 3 → ({a, b} : Finset V) ⊆ t →
      t = {a, b, c} ∨ t = {a, b, d}) :
    edgeDihedralAngle K p {a, b} = dihedralAngle (p a) (p b) (p c) (p d) := by
  let e : Finset V := @insert V (Finset V) (@Finset.instInsert V inst1) a {b}
  change edgeDihedralAngle K p e = dihedralAngle (p a) (p b) (p c) (p d)
  have hinst : ∀ (inst2 : DecidableEq V)
      (instD : Decidable (∃ a' b' c' d' : V,
        e = @insert V (Finset V) (@Finset.instInsert V inst2) a' {b'} ∧
        a' ≠ b' ∧ c' ≠ d' ∧ c' ∉ e ∧ d' ∉ e ∧
        @insert V (Finset V) (@Finset.instInsert V inst2) a'
          (@insert V (Finset V) (@Finset.instInsert V inst2) b' {c'}) ∈ K ∧
        @insert V (Finset V) (@Finset.instInsert V inst2) a'
          (@insert V (Finset V) (@Finset.instInsert V inst2) b' {d'}) ∈ K)),
      @dite ℝ _ instD
        (fun h ↦ dihedralAngle (p h.choose) (p h.choose_spec.choose)
          (p h.choose_spec.choose_spec.choose)
          (p h.choose_spec.choose_spec.choose_spec.choose))
        (fun _ ↦ 0) = dihedralAngle (p a) (p b) (p c) (p d) := by
    intro inst2 instD
    have hpair : ∀ x y : V,
        @insert V (Finset V) (@Finset.instInsert V inst2) x {y} =
        @insert V (Finset V) (@Finset.instInsert V inst1) x {y} := by
      intro x y; ext z; simp
    have htri : ∀ x y w : V,
        @insert V (Finset V) (@Finset.instInsert V inst2) x
          (@insert V (Finset V) (@Finset.instInsert V inst2) y {w}) =
        @insert V (Finset V) (@Finset.instInsert V inst1) x
          (@insert V (Finset V) (@Finset.instInsert V inst1) y {w}) := by
      intro x y w; ext z; simp
    have hex : ∃ a' b' c' d' : V,
        e = @insert V (Finset V) (@Finset.instInsert V inst2) a' {b'} ∧
        a' ≠ b' ∧ c' ≠ d' ∧ c' ∉ e ∧ d' ∉ e ∧
        @insert V (Finset V) (@Finset.instInsert V inst2) a'
          (@insert V (Finset V) (@Finset.instInsert V inst2) b' {c'}) ∈ K ∧
        @insert V (Finset V) (@Finset.instInsert V inst2) a'
          (@insert V (Finset V) (@Finset.instInsert V inst2) b' {d'}) ∈ K := by
      refine ⟨a, b, c, d, (hpair a b).symm, hab, hcd, hc, hd, ?_, ?_⟩
      · rw [htri]; exact habc
      · rw [htri]; exact habd
    rw [dite_eq_left hex]
    obtain ⟨he1, he2, he3, he4, he5, he6, he7⟩ :=
      hex.choose_spec.choose_spec.choose_spec.choose_spec
    rw [hpair] at he1
    rw [htri] at he6 he7
    exact @dihedralAngle_eq_of_two_faces V inst1 K p a b c d
      hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.choose
      hex.choose_spec.choose_spec.choose_spec.choose
      hab huniq he1 he2 he3 he4 he5 he6 he7
  rw [edgeDihedralAngle_def]
  exact hinst (Classical.decEq V) _

end DihedralAngles

section VelocityCriterion

/-- First-order Euclidean distance rigidity: if two differentiable curves
$p, q : \mathbb{R} \to \mathbb{R}^3$ lie at constant distance $d$ on a neighborhood of $t_0$, then
their relative position is orthogonal to their relative velocity at $t_0$. -/
theorem inner_sub_deriv_eq_zero_of_dist_const
    {p q : ℝ → EuclideanSpace ℝ (Fin 3)} {vp vq : EuclideanSpace ℝ (Fin 3)}
    {t₀ d : ℝ} (hp : HasDerivAt p vp t₀) (hq : HasDerivAt q vq t₀)
    (hdist : ∀ᶠ t in nhds t₀, dist (p t) (q t) = d) :
    ⟪p t₀ - q t₀, vp - vq⟫ = 0 := by
  have hderiv : HasDerivAt (fun t ↦ ‖p t - q t‖ ^ 2) (2 * ⟪p t₀ - q t₀, vp - vq⟫) t₀ :=
    (hp.sub hq).norm_sq
  have hev : (fun t ↦ ‖p t - q t‖ ^ 2) =ᶠ[nhds t₀] fun _ ↦ d ^ 2 :=
    hdist.mono fun t ht ↦ by simp only [← dist_eq_norm, ht]
  have hconst : HasDerivAt (fun t ↦ ‖p t - q t‖ ^ 2) 0 t₀ :=
    (hasDerivAt_const t₀ (d ^ 2)).congr_of_eventuallyEq hev
  have heq := hderiv.unique hconst
  linarith

/-- Velocity criterion for non-constancy of a dihedral angle on $[0, \beta)$: if four vertex
trajectories preserve all five incident edge lengths on $[0, \beta)$, form affinely independent
triangles at $t = 0$, and satisfy $\langle p_3(0) - p_4(0), v_3 - v_4 \rangle \ne 0$, then the
dihedral angle at $(p_1(t), p_2(t))$ cannot remain constant on $[0, \beta)$. -/
theorem not_const_dihedralAngle_of_inner_vel_ne_zero {β : ℝ} (hβ : 0 < β)
    {p₁ p₂ p₃ p₄ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v₃ v₄ : EuclideanSpace ℝ (Fin 3)}
    (h12 : ∀ t ∈ Set.Ico 0 β, dist (p₁ t) (p₂ t) = dist (p₁ 0) (p₂ 0))
    (h13 : ∀ t ∈ Set.Ico 0 β, dist (p₁ t) (p₃ t) = dist (p₁ 0) (p₃ 0))
    (h23 : ∀ t ∈ Set.Ico 0 β, dist (p₂ t) (p₃ t) = dist (p₂ 0) (p₃ 0))
    (h14 : ∀ t ∈ Set.Ico 0 β, dist (p₁ t) (p₄ t) = dist (p₁ 0) (p₄ 0))
    (h24 : ∀ t ∈ Set.Ico 0 β, dist (p₂ t) (p₄ t) = dist (p₂ 0) (p₄ 0))
    (haff3 : AffineIndependent ℝ ![p₁ 0, p₂ 0, p₃ 0])
    (haff4 : AffineIndependent ℝ ![p₁ 0, p₂ 0, p₄ 0])
    (hv3 : HasDerivAt p₃ v₃ 0) (hv4 : HasDerivAt p₄ v₄ 0)
    (hvel : ⟪p₃ 0 - p₄ 0, v₃ - v₄⟫ ≠ 0) :
    ¬ ∃ θ : ℝ, ∀ t ∈ Set.Ico 0 β, dihedralAngle (p₁ t) (p₂ t) (p₃ t) (p₄ t) = θ := by
  rintro ⟨θ, hθ⟩
  have hθ0 : dihedralAngle (p₁ 0) (p₂ 0) (p₃ 0) (p₄ 0) = θ :=
    hθ 0 (Set.left_mem_Ico.mpr hβ)
  have hdist_const : ∀ t ∈ Set.Ico 0 β, dist (p₃ t) (p₄ t) = dist (p₃ 0) (p₄ 0) := by
    intro t ht
    exact ((dihedralAngle_eq_iff_dist_eq (h12 t ht) (h13 t ht) (h23 t ht) (h14 t ht) (h24 t ht)
      haff3 haff4).mp (hθ0.trans (hθ t ht).symm)).symm
  have hderiv_right : HasDerivWithinAt (fun t ↦ ‖p₃ t - p₄ t‖ ^ 2)
      (2 * ⟪p₃ 0 - p₄ 0, v₃ - v₄⟫) (Set.Ici 0) 0 :=
    ((hv3.sub hv4).norm_sq).hasDerivWithinAt
  have hev : Set.EqOn (fun t ↦ ‖p₃ t - p₄ t‖ ^ 2)
      (fun _ ↦ dist (p₃ 0) (p₄ 0) ^ 2) (Set.Ico 0 β) :=
    fun t ht ↦ by simp only [← dist_eq_norm, hdist_const t ht]
  have hnhds : Set.Ico 0 β ∈ nhdsWithin 0 (Set.Ici 0) :=
    Ico_mem_nhdsGE hβ
  have hconst_within : HasDerivWithinAt (fun t ↦ ‖p₃ t - p₄ t‖ ^ 2) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) (dist (p₃ 0) (p₄ 0) ^ 2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds hev) (by simp [dist_eq_norm])
  have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici 0) hderiv_right hconst_within
  apply hvel
  linarith

end VelocityCriterion

end FlexibleDihedralAngles
