/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Polyhedron/Basic.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.TwoDistanceBasic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import LeanPool.SteffenPolyhedron.PaperLib.Tetrahedron

/-!
# Polyhedral Realizations, Congruence, and Continuous Flexes

Foundational theory of barycentric polyhedral maps from the geometric realization `|K|` of an
abstract simplicial complex `K` into Euclidean space `ℝ^d`, characterizations of polyhedra and
embedded polyhedra, rigid-motion congruence, vertex determination of diameter, and continuous
flexes.

## Main declarations

* `AbstractSimplicialComplex.polyhedralMap`, `AbstractSimplicialComplex.polyhedralMap_vertex`,
  `AbstractSimplicialComplex.polyhedralMap_eq_sum`,
  `AbstractSimplicialComplex.continuous_polyhedralMap`,
  `AbstractSimplicialComplex.continuous_uncurry_polyhedralMap`:
  the barycentric polyhedral map `P_K(v)` and its continuity properties.
* `AbstractSimplicialComplex.simplexSet`,
  `AbstractSimplicialComplex.image_polyhedralMap_simplexSet`,
  `AbstractSimplicialComplex.image_polyhedralMap_range_faceInclusion`,
  `AbstractSimplicialComplex.injOn_polyhedralMap_simplexSet`,
  `AbstractSimplicialComplex.support_subset_of_polyhedralMap_mem_convexHull`:
  closed face sets, convex-hull images, and facewise injectivity.
* `AbstractSimplicialComplex.IsPolyhedron`,
  `AbstractSimplicialComplex.isPolyhedron_iff_eq_polyhedralMap`,
  `AbstractSimplicialComplex.isPolyhedron_polyhedralMap_iff`,
  `AbstractSimplicialComplex.IsEmbeddedPolyhedron`:
  facewise-affine nondegenerate polyhedra and injective (embedded) polyhedra.
* `Set.areCongruent_iff_exists_affineIsometryEquiv`, `Set.AreCongruent.diam_eq`,
  `AbstractSimplicialComplex.areCongruent_image_polyhedralMap_simplexSet_of_dist_eq`,
  `AbstractSimplicialComplex.range_polyhedralMap_subset_convexHull`,
  `AbstractSimplicialComplex.isBounded_range_polyhedralMap`,
  `AbstractSimplicialComplex.diam_range_polyhedralMap_eq_sup'`:
  global rigid-motion congruence, diameter invariance, and vertex determination of diameter.
* `AbstractSimplicialComplex.IsFlexOf`, `AbstractSimplicialComplex.IsFlexiblePolyhedron`,
  `AbstractSimplicialComplex.IsFlexOf.of_vertexFamily`,
  `AbstractSimplicialComplex.exists_isEmbeddedPolyhedron_fin3`:
  continuous flexes, flexible polyhedra, vertex-family constructor, and an embedded `ℝ³` witness.
-/

@[expose] public section

open TauCeti.SetLike

namespace AbstractSimplicialComplex

section BarycentricMap

variable {ι : Type*} {d : ℕ}

/-- The barycentric polyhedral map `P_K(v) : |K| → ℝ^d` extending a vertex assignment `v`
linearly in barycentric coordinates. -/
noncomputable def polyhedralMap (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) (u : K.Realization) : EuclideanSpace ℝ (Fin d) :=
  u.1.sum fun i r ↦ r • v i

/-- Definitional unfolding of `AbstractSimplicialComplex.polyhedralMap`. -/
theorem polyhedralMap_def (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) (u : K.Realization) :
    K.polyhedralMap v u = u.1.sum fun i r ↦ r • v i :=
  rfl

/-- Evaluating a barycentric polyhedral map at a vertex recovers the vertex position. -/
@[simp, grind =]
theorem polyhedralMap_vertex (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    K.polyhedralMap v (K.vertex i) = v i := by
  rw [polyhedralMap_def, K.vertex_val,
    Finsupp.sum_single_index (h := fun j r ↦ r • v j) (zero_smul ℝ (v i)), one_smul]

/-- On a finite vertex type, the barycentric polyhedral map is a finite sum over all vertices. -/
theorem polyhedralMap_eq_sum [Fintype ι] (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) (u : K.Realization) :
    K.polyhedralMap v u = ∑ i, u.1 i • v i := by
  rw [polyhedralMap_def]
  exact Finsupp.sum_fintype u.1 (fun i r ↦ r • v i) (fun _ ↦ zero_smul ℝ _)

/-- Every barycentric polyhedral map is continuous for the weak topology on `|K|`. -/
theorem continuous_polyhedralMap (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    Continuous (K.polyhedralMap v) := by
  rw [continuous_iff_faceInclusion]
  intro σ
  have hcomp : K.polyhedralMap v ∘ K.faceInclusion σ =
      fun x : StandardSimplex σ.1 ↦ ∑ i ∈ σ.1, x.1 i • v i := by
    funext x
    rw [Function.comp_apply, polyhedralMap_def, K.faceInclusion_val]
    exact Finsupp.sum_of_support_subset _ (StandardSimplex.support_subset x)
      (fun i r ↦ r • v i) (fun _ _ ↦ zero_smul ℝ _)
  rw [hcomp]
  refine continuous_finsetSum σ.1 fun i _ ↦ ?_
  have hcoe : Continuous (fun x : StandardSimplex σ.1 ↦ (x.1 : ι → ℝ)) :=
    continuous_induced_dom
  exact ((continuous_apply i).comp hcoe).smul continuous_const

/-- For a finite vertex type, the uncurried polyhedral family `(t, u) ↦ P_K(V(t))(u)` is
jointly continuous whenever each vertex trajectory `t ↦ V t i` is continuous. -/
theorem continuous_uncurry_polyhedralMap [Finite ι] {T : Type*} [TopologicalSpace T]
    (K : AbstractSimplicialComplex ι) {V : T → ι → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ i, Continuous (fun t ↦ V t i)) :
    Continuous (fun p : T × K.Realization ↦ K.polyhedralMap (V p.1) p.2) := by
  cases nonempty_fintype ι
  have heq : (fun p : T × K.Realization ↦ K.polyhedralMap (V p.1) p.2) =
      fun p : T × K.Realization ↦ ∑ i : ι, p.2.1 i • V p.1 i := by
    funext p
    exact K.polyhedralMap_eq_sum (V p.1) p.2
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hcoord : Continuous (fun p : T × K.Realization ↦ p.2.1 i) :=
    ((continuous_apply i).comp K.continuous_realization_coe).comp continuous_snd
  exact hcoord.smul ((hV i).comp continuous_fst)

end BarycentricMap

section SimplexSets

variable {ι : Type*} {d : ℕ}

/-- The closed simplex subset `Δ_σ ⊆ |K|` consisting of points supported in `σ`. -/
def simplexSet (K : AbstractSimplicialComplex ι) (σ : Finset ι) : Set K.Realization :=
  {u : K.Realization | (u.1.support : Set ι) ⊆ (σ : Set ι)}

/-- Definitional unfolding of `AbstractSimplicialComplex.simplexSet`. -/
theorem simplexSet_def (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    K.simplexSet σ = {u : K.Realization | (u.1.support : Set ι) ⊆ (σ : Set ι)} :=
  rfl

/-- Membership in `K.simplexSet σ` means support containment in `σ`. -/
@[simp, grind =]
theorem mem_simplexSet_iff (K : AbstractSimplicialComplex ι) (σ : Finset ι)
    (u : K.Realization) :
    u ∈ K.simplexSet σ ↔ (u.1.support : Set ι) ⊆ (σ : Set ι) :=
  Iff.rfl

/-- For every face `σ ∈ K`, `K.simplexSet σ` equals the image of `K.faceInclusion ⟨σ, hσ⟩`. -/
theorem simplexSet_eq_range_faceInclusion (K : AbstractSimplicialComplex ι) {σ : Finset ι}
    (hσ : σ ∈ K) :
    K.simplexSet σ = Set.range (K.faceInclusion ⟨σ, hσ⟩) := by
  classical
  ext u
  rw [mem_simplexSet_iff, Finset.coe_subset, Set.mem_range]
  constructor
  · intro hsupp
    have hx : u.1 ∈ convexHull ℝ
        (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
      rw [Finset.coe_image, mem_standardSimplex_iff]
      exact ⟨Realization.nonneg K u, Realization.sum_eq_one K u, hsupp⟩
    exact ⟨⟨u.1, hx⟩, Subtype.ext (K.faceInclusion_val ⟨σ, hσ⟩ _)⟩
  · rintro ⟨x, rfl⟩
    rw [K.faceInclusion_val]
    exact StandardSimplex.support_subset x

/-- A barycentric polyhedral map sends each closed face `K.simplexSet σ` (`σ ∈ K`) onto the
Euclidean convex hull of its vertex positions. -/
theorem image_polyhedralMap_simplexSet (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) {σ : Finset ι} (hσ : σ ∈ K) :
    K.polyhedralMap v '' K.simplexSet σ = convexHull ℝ (v '' (σ : Set ι)) := by
  classical
  let L : (ι →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := Finsupp.linearCombination ℝ v
  have hL_single : ∀ i : ι, L (Finsupp.single i (1 : ℝ)) = v i := fun i ↦ by
    simp [L, Finsupp.linearCombination_single]
  have hL_img : L '' ((fun i ↦ Finsupp.single i (1 : ℝ)) '' (σ : Set ι)) =
      v '' (σ : Set ι) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and, hL_single]
  have hL_hull :
      L '' convexHull ℝ ((fun i ↦ Finsupp.single i (1 : ℝ)) '' (σ : Set ι)) =
        convexHull ℝ (v '' (σ : Set ι)) := by
    rw [L.image_convexHull, hL_img]
  rw [← hL_hull]
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_simplexSet_iff, Finset.coe_subset] at hu
    refine ⟨u.1, ?_, ?_⟩
    · rw [mem_standardSimplex_iff]
      exact ⟨Realization.nonneg K u, Realization.sum_eq_one K u, hu⟩
    · simp [L, Finsupp.linearCombination_apply, polyhedralMap_def]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_standardSimplex_iff] at hx
    rcases hx with ⟨hnn, hsum, hsupp⟩
    have hx_space : x ∈ (standardGeometricComplex K).space := by
      rw [mem_realization_iff]
      refine ⟨σ, hσ, ?_⟩
      rw [Finset.coe_image, mem_standardSimplex_iff]
      exact ⟨hnn, hsum, hsupp⟩
    refine ⟨⟨x, hx_space⟩, ?_, ?_⟩
    · rw [mem_simplexSet_iff, Finset.coe_subset]
      exact hsupp
    · simp [L, Finsupp.linearCombination_apply, polyhedralMap_def]

/-- Corollary of `image_polyhedralMap_simplexSet` for the range of `K.faceInclusion`. -/
theorem image_polyhedralMap_range_faceInclusion (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) {σ : Finset ι} (hσ : σ ∈ K) :
    K.polyhedralMap v '' Set.range (K.faceInclusion ⟨σ, hσ⟩) =
      convexHull ℝ (v '' (σ : Set ι)) := by
  rw [← K.simplexSet_eq_range_faceInclusion hσ, K.image_polyhedralMap_simplexSet v hσ]

private lemma eq_of_polyhedralMap_eq_on_simplex {K : AbstractSimplicialComplex ι}
    {v : ι → EuclideanSpace ℝ (Fin d)} {σ : Finset ι}
    (haff : AffineIndependent ℝ (fun i : σ ↦ v i.1))
    {u : K.Realization} (hu : (u.1.support : Set ι) ⊆ (σ : Set ι))
    {w : ι →₀ ℝ} (hwsum : w.sum (fun _ r ↦ r) = 1) (hwsupp : (w.support : Set ι) ⊆ (σ : Set ι))
    (heq : K.polyhedralMap v u = w.sum fun i r ↦ r • v i) :
    u.1 = w := by
  classical
  rw [Finset.coe_subset] at hu hwsupp
  have husum : ∑ i : σ, u.1 i.1 = 1 := by
    rw [Finset.sum_coe_sort σ (fun i ↦ u.1 i)]
    exact (Finsupp.sum_of_support_subset u.1 hu _ (fun _ _ ↦ rfl)).symm.trans
      (Realization.sum_eq_one K u)
  have hwsum' : ∑ i : σ, w i.1 = 1 := by
    rw [Finset.sum_coe_sort σ (fun i ↦ w i)]
    exact (Finsupp.sum_of_support_subset w hwsupp _ (fun _ _ ↦ rfl)).symm.trans hwsum
  have hcomb :
      Finset.univ.affineCombination ℝ (fun i : σ ↦ v i.1) (fun i : σ ↦ u.1 i.1) =
        Finset.univ.affineCombination ℝ (fun i : σ ↦ v i.1) (fun i : σ ↦ w i.1) := by
    rw [Finset.univ.affineCombination_eq_linear_combination (fun i : σ ↦ v i.1)
        (fun i : σ ↦ u.1 i.1) husum,
      Finset.univ.affineCombination_eq_linear_combination (fun i : σ ↦ v i.1)
        (fun i : σ ↦ w i.1) hwsum']
    have h1 : ∑ i : σ, u.1 i.1 • v i.1 = K.polyhedralMap v u := by
      rw [Finset.sum_coe_sort σ (fun i ↦ u.1 i • v i), polyhedralMap_def]
      exact (Finsupp.sum_of_support_subset u.1 hu (fun i r ↦ r • v i)
        (fun _ _ ↦ zero_smul ℝ _)).symm
    have h2 : ∑ i : σ, w i.1 • v i.1 = w.sum fun i r ↦ r • v i := by
      rw [Finset.sum_coe_sort σ (fun i ↦ w i • v i)]
      exact (Finsupp.sum_of_support_subset w hwsupp (fun i r ↦ r • v i)
        (fun _ _ ↦ zero_smul ℝ _)).symm
    rw [h1, h2, heq]
  have hcoord : ∀ i : σ, u.1 i.1 = w i.1 := fun i ↦
    (haff.affineCombination_eq_iff_eq husum hwsum').mp hcomb i (Finset.mem_univ i)
  ext i
  by_cases hi : i ∈ σ
  · exact hcoord ⟨i, hi⟩
  · have h1 : u.1 i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hi (hu h)
    have h2 : w i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hi (hwsupp h)
    rw [h1, h2]

/-- If the vertex family `(v i)_{i ∈ σ}` is affinely independent, then `K.polyhedralMap v` is
injective on `K.simplexSet σ`. -/
theorem injOn_polyhedralMap_simplexSet (K : AbstractSimplicialComplex ι)
    {v : ι → EuclideanSpace ℝ (Fin d)} {σ : Finset ι}
    (haff : AffineIndependent ℝ (fun i : σ ↦ v i.1)) :
    Set.InjOn (K.polyhedralMap v) (K.simplexSet σ) := by
  intro u₁ hu₁ u₂ hu₂ heq
  apply Subtype.ext
  exact eq_of_polyhedralMap_eq_on_simplex haff hu₁
    (Realization.sum_eq_one K u₂) hu₂ (by rw [heq, polyhedralMap_def])

/-- On a face with affinely independent vertices, a point `u ∈ K.simplexSet σ` maps into the
convex hull of a subface `τ ⊆ σ` only if `u` is supported in `τ`. -/
theorem support_subset_of_polyhedralMap_mem_convexHull (K : AbstractSimplicialComplex ι)
    {v : ι → EuclideanSpace ℝ (Fin d)} {σ τ : Finset ι} (hτ : τ ⊆ σ)
    (haff : AffineIndependent ℝ (fun i : σ ↦ v i.1)) {u : K.Realization}
    (hu : u ∈ K.simplexSet σ)
    (hmem : K.polyhedralMap v u ∈ convexHull ℝ (v '' (τ : Set ι))) :
    (u.1.support : Set ι) ⊆ (τ : Set ι) := by
  let L : (ι →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := Finsupp.linearCombination ℝ v
  have hL_single : ∀ i : ι, L (Finsupp.single i (1 : ℝ)) = v i := fun i ↦ by
    simp [L, Finsupp.linearCombination_single]
  have hL_img : L '' ((fun i ↦ Finsupp.single i (1 : ℝ)) '' (τ : Set ι)) =
      v '' (τ : Set ι) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and, hL_single]
  rw [← hL_img, ← L.image_convexHull] at hmem
  rcases hmem with ⟨w, hw, hLw⟩
  rw [mem_standardSimplex_iff] at hw
  rcases hw with ⟨_, hwsum, hwsupp⟩
  have hwsupp_σ : (w.support : Set ι) ⊆ (σ : Set ι) :=
    Set.Subset.trans (Finset.coe_subset.mpr hwsupp) (Finset.coe_subset.mpr hτ)
  have huw : u.1 = w :=
    eq_of_polyhedralMap_eq_on_simplex haff hu hwsum hwsupp_σ (by
      rw [← hLw]
      simp [L, Finsupp.linearCombination_apply])
  rw [huw]
  exact Finset.coe_subset.mpr hwsupp

end SimplexSets

section PolyhedronDef

variable {ι : Type*} {d : ℕ}

/-- A map `f : |K| → ℝ^d` is a **polyhedron** if it is continuous, agrees on each closed face
`Δ_σ` with an affine map on `ι →₀ ℝ`, and sends the vertices of every face `σ ∈ K` to an
affinely independent family. -/
def IsPolyhedron {K : AbstractSimplicialComplex ι}
    (f : K.Realization → EuclideanSpace ℝ (Fin d)) : Prop :=
  Continuous f ∧
    ∀ σ : Face K,
      (∃ A : (ι →₀ ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ x : StandardSimplex σ.1, f (K.faceInclusion σ x) = A x.1) ∧
      AffineIndependent ℝ (fun i : σ.1 ↦ f (K.vertex i.1))

/-- Definitional unfolding of `AbstractSimplicialComplex.IsPolyhedron`. -/
theorem isPolyhedron_def {K : AbstractSimplicialComplex ι}
    (f : K.Realization → EuclideanSpace ℝ (Fin d)) :
    K.IsPolyhedron f ↔
      Continuous f ∧
        ∀ σ : Face K,
          (∃ A : (ι →₀ ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
            ∀ x : StandardSimplex σ.1, f (K.faceInclusion σ x) = A x.1) ∧
          AffineIndependent ℝ (fun i : σ.1 ↦ f (K.vertex i.1)) :=
  Iff.rfl

/-- Face-unbundled characterization of `AbstractSimplicialComplex.IsPolyhedron`. -/
theorem isPolyhedron_iff {K : AbstractSimplicialComplex ι}
    (f : K.Realization → EuclideanSpace ℝ (Fin d)) :
    K.IsPolyhedron f ↔
      Continuous f ∧
        ∀ (σ : Finset ι) (hσ : σ ∈ K),
          (∃ A : (ι →₀ ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d),
            ∀ x : StandardSimplex σ, f (K.faceInclusion ⟨σ, hσ⟩ x) = A x.1) ∧
          AffineIndependent ℝ (fun i : σ ↦ f (K.vertex i.1)) := by
  rw [isPolyhedron_def]
  exact and_congr_right fun _ ↦ ⟨fun h σ hσ ↦ h ⟨σ, hσ⟩, fun h σ ↦ h σ.1 σ.2⟩

/-- A map `f : |K| → ℝ^d` is a polyhedron if and only if its vertex images are affinely
independent on every face and `f` equals the barycentric polyhedral map of its vertices. -/
theorem isPolyhedron_iff_eq_polyhedralMap {K : AbstractSimplicialComplex ι}
    {f : K.Realization → EuclideanSpace ℝ (Fin d)} :
    K.IsPolyhedron f ↔
      (∀ σ ∈ K, AffineIndependent ℝ (fun i : σ ↦ f (K.vertex i.1))) ∧
        f = K.polyhedralMap (fun i ↦ f (K.vertex i)) := by
  classical
  constructor
  · rintro ⟨_, hfaces⟩
    refine ⟨fun σ hσ ↦ (hfaces ⟨σ, hσ⟩).2, ?_⟩
    funext u
    let σ : Face K := K.carrier u
    rcases (hfaces σ).1 with ⟨A, hA⟩
    have hvertex : ∀ i ∈ σ.1, A (Finsupp.single i (1 : ℝ)) = f (K.vertex i) := by
      intro i hi
      have hmem : Finsupp.single i (1 : ℝ) ∈
          convexHull ℝ (σ.1.image (fun w ↦ Finsupp.single w (1 : ℝ)) : Set (ι →₀ ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      let xᵢ : StandardSimplex σ.1 := ⟨Finsupp.single i 1, hmem⟩
      have hinc : K.faceInclusion σ xᵢ = K.vertex i := by
        apply Subtype.ext
        rw [K.faceInclusion_val, K.vertex_val]
      rw [← hA xᵢ, hinc]
    let xᵤ : StandardSimplex σ.1 := ⟨u.1, K.mem_convexHull_carrier u⟩
    have hincᵤ : K.faceInclusion σ xᵤ = u := Subtype.ext (K.faceInclusion_val σ xᵤ)
    have hsupp : u.1.support ⊆ σ.1 := by
      change u.1.support ⊆ (K.carrier u).1
      rw [K.carrier_val]
    have hsum1 : ∑ i ∈ σ.1, u.1 i = 1 :=
      (Finsupp.sum_of_support_subset u.1 hsupp _ (fun _ _ ↦ rfl)).symm.trans
        (Realization.sum_eq_one K u)
    have hu_comb :
        σ.1.affineCombination ℝ (fun i ↦ Finsupp.single i (1 : ℝ)) u.1 = u.1 := by
      rw [σ.1.affineCombination_eq_linear_combination _ _ hsum1]
      exact (Finsupp.sum_of_support_subset u.1 hsupp
        (fun i r ↦ r • Finsupp.single i (1 : ℝ))
        (fun _ _ ↦ zero_smul ℝ _)).symm.trans (by
          simpa [Finsupp.sum, smul_eq_mul] using u.1.sum_single)
    calc
      f u = f (K.faceInclusion σ xᵤ) := by rw [hincᵤ]
      _ = A u.1 := hA xᵤ
      _ = A (σ.1.affineCombination ℝ (fun i ↦ Finsupp.single i (1 : ℝ)) u.1) := by
        rw [hu_comb]
      _ = σ.1.affineCombination ℝ (fun i ↦ A (Finsupp.single i (1 : ℝ))) u.1 :=
        σ.1.map_affineCombination _ _ hsum1 A
      _ = ∑ i ∈ σ.1, u.1 i • A (Finsupp.single i (1 : ℝ)) :=
        σ.1.affineCombination_eq_linear_combination _ _ hsum1
      _ = ∑ i ∈ σ.1, u.1 i • f (K.vertex i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hvertex i hi]
      _ = K.polyhedralMap (fun i ↦ f (K.vertex i)) u := by
        rw [polyhedralMap_def]
        exact (Finsupp.sum_of_support_subset u.1 hsupp
          (fun i r ↦ r • f (K.vertex i)) (fun _ _ ↦ zero_smul ℝ _)).symm
  · rintro ⟨haff, hfeq⟩
    rw [hfeq]
    refine ⟨K.continuous_polyhedralMap _, fun σ ↦ ?_⟩
    refine ⟨⟨(Finsupp.linearCombination ℝ (fun i ↦ f (K.vertex i))).toAffineMap, fun x ↦ ?_⟩, ?_⟩
    · simp [polyhedralMap_def, Finsupp.linearCombination_apply]
    · simpa only [polyhedralMap_vertex] using haff σ.1 σ.2

/-- A barycentric polyhedral map `K.polyhedralMap v` is a polyhedron if and only if `v` is
affinely independent on every face of `K`. -/
theorem isPolyhedron_polyhedralMap_iff (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    K.IsPolyhedron (K.polyhedralMap v) ↔
      ∀ σ ∈ K, AffineIndependent ℝ (fun i : σ ↦ v i.1) := by
  rw [isPolyhedron_iff_eq_polyhedralMap]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · simpa only [polyhedralMap_vertex] using h.1
  · simpa only [polyhedralMap_vertex] using h
  · funext u
    simp only [polyhedralMap_vertex]

/-- An **embedded polyhedron** is a polyhedron that is injective on `|K|`. -/
def IsEmbeddedPolyhedron {K : AbstractSimplicialComplex ι}
    (f : K.Realization → EuclideanSpace ℝ (Fin d)) : Prop :=
  K.IsPolyhedron f ∧ Function.Injective f

/-- Definitional unfolding of `AbstractSimplicialComplex.IsEmbeddedPolyhedron`. -/
theorem isEmbeddedPolyhedron_def {K : AbstractSimplicialComplex ι}
    (f : K.Realization → EuclideanSpace ℝ (Fin d)) :
    K.IsEmbeddedPolyhedron f ↔ K.IsPolyhedron f ∧ Function.Injective f :=
  Iff.rfl

/-- Characterization of `AbstractSimplicialComplex.IsEmbeddedPolyhedron`. -/
@[simp, grind =]
theorem isEmbeddedPolyhedron_iff {K : AbstractSimplicialComplex ι}
    (f : K.Realization → EuclideanSpace ℝ (Fin d)) :
    K.IsEmbeddedPolyhedron f ↔ K.IsPolyhedron f ∧ Function.Injective f :=
  Iff.rfl

end PolyhedronDef

end AbstractSimplicialComplex

section CongruenceAndDiam

/-- Two subsets of `ℝ^d` are congruent if and only if a global affine isometry equivalence
maps one onto the other. -/
theorem Set.areCongruent_iff_exists_affineIsometryEquiv {d : ℕ}
    {X Y : Set (EuclideanSpace ℝ (Fin d))} :
    X.AreCongruent Y ↔
      ∃ Φ : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d), Φ '' X = Y := by
  constructor
  · intro h
    rw [Set.areCongruent_def] at h
    rcases h with ⟨e, he⟩
    by_cases hX : X.Nonempty
    · let : Nonempty X := hX.to_subtype
      have hdist : ∀ x₁ x₂ : X,
          dist (x₁ : EuclideanSpace ℝ (Fin d)) x₂ =
            dist (e x₁ : EuclideanSpace ℝ (Fin d)) (e x₂) :=
        Congruent.dist_eq he
      obtain ⟨Φ, hΦ⟩ := EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq
        (fun x : X ↦ (x : EuclideanSpace ℝ (Fin d)))
        (fun x : X ↦ (e x : EuclideanSpace ℝ (Fin d))) hdist
      refine ⟨Φ, ?_⟩
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hΦ ⟨x, hx⟩]
        exact (e ⟨x, hx⟩).2
      · intro hy
        refine ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, ?_⟩
        rw [hΦ (e.symm ⟨y, hy⟩), Equiv.apply_symm_apply]
    · rw [Set.not_nonempty_iff_eq_empty] at hX
      subst hX
      have hY : Y = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        exact (e.symm ⟨y, hy⟩).2
      subst hY
      exact ⟨AffineIsometryEquiv.refl ℝ _, Set.image_empty _⟩
  · rintro ⟨Φ, rfl⟩
    exact Set.AreCongruent.of_isometry Φ.isometry Φ.injective

/-- Congruent subsets of pseudometric spaces have equal metric diameters. -/
theorem Set.AreCongruent.diam_eq {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : Set E} {Y : Set F} (h : X.AreCongruent Y) :
    Metric.diam X = Metric.diam Y := by
  have hed : Metric.ediam X = Metric.ediam Y := by
    apply le_antisymm
    · rw [Set.areCongruent_def] at h
      rcases h with ⟨e, he⟩
      refine Metric.ediam_le fun x₁ hx₁ x₂ hx₂ ↦ ?_
      rw [he ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩]
      exact Metric.edist_le_ediam_of_mem (e ⟨x₁, hx₁⟩).2 (e ⟨x₂, hx₂⟩).2
    · have hsym := h.symm
      rw [Set.areCongruent_def] at hsym
      rcases hsym with ⟨e, he⟩
      refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
      rw [he ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩]
      exact Metric.edist_le_ediam_of_mem (e ⟨y₁, hy₁⟩).2 (e ⟨y₂, hy₂⟩).2
  rw [Metric.diam, Metric.diam, hed]

end CongruenceAndDiam

namespace AbstractSimplicialComplex

section Flexes

variable {ι : Type*} {d : ℕ}

/-- If two vertex assignments `v, w : ι → ℝ^d` have equal pairwise distances on a face `σ ∈ K`,
then their face images `P_K(v)(Δ_σ)` and `P_K(w)(Δ_σ)` are congruent subsets of `ℝ^d`. -/
theorem areCongruent_image_polyhedralMap_simplexSet_of_dist_eq
    (K : AbstractSimplicialComplex ι) {v w : ι → EuclideanSpace ℝ (Fin d)}
    {σ : Finset ι} (hσ : σ ∈ K)
    (hdist : ∀ i ∈ σ, ∀ j ∈ σ, dist (v i) (v j) = dist (w i) (w j)) :
    (K.polyhedralMap v '' K.simplexSet σ).AreCongruent
      (K.polyhedralMap w '' K.simplexSet σ) := by
  have hne : σ.Nonempty := (K.isRelLowerSet_faces hσ).1
  let : Nonempty σ := hne.to_subtype
  obtain ⟨Φ, hΦ⟩ := EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq
    (fun i : σ ↦ v i.1) (fun i : σ ↦ w i.1) (fun i j ↦ hdist i.1 i.2 j.1 j.2)
  have hΦ_img : Φ.toAffineIsometry.toAffineMap '' (v '' (σ : Set ι)) = w '' (σ : Set ι) := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (hΦ ⟨i, hi⟩).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨v i, ⟨i, hi, rfl⟩, hΦ ⟨i, hi⟩⟩
  have himg : Φ '' (K.polyhedralMap v '' K.simplexSet σ) =
      K.polyhedralMap w '' K.simplexSet σ := by
    rw [K.image_polyhedralMap_simplexSet v hσ, K.image_polyhedralMap_simplexSet w hσ]
    change Φ.toAffineIsometry.toAffineMap '' convexHull ℝ (v '' (σ : Set ι)) =
      convexHull ℝ (w '' (σ : Set ι))
    rw [Φ.toAffineIsometry.toAffineMap.image_convexHull, hΦ_img]
  rw [← himg]
  exact Set.AreCongruent.of_isometry Φ.isometry Φ.injective

/-- The image of a barycentric polyhedral map `P_K(v)` is contained in the convex hull of
the vertex positions `Set.range v`. -/
theorem range_polyhedralMap_subset_convexHull (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    Set.range (K.polyhedralMap v) ⊆ convexHull ℝ (Set.range v) := by
  rintro _ ⟨u, rfl⟩
  have hmem : K.polyhedralMap v u ∈ convexHull ℝ (v '' (u.1.support : Set ι)) := by
    rw [← K.image_polyhedralMap_simplexSet v (support_mem K u)]
    exact Set.mem_image_of_mem _ (by simp)
  exact convexHull_mono (Set.image_subset_range v _) hmem

/-- On a finite vertex type, the image of every barycentric polyhedral map is bounded. -/
theorem isBounded_range_polyhedralMap [Finite ι] (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded (Set.range (K.polyhedralMap v)) :=
  ((Set.finite_range v).isCompact_convexHull ℝ).isBounded.subset
    (K.range_polyhedralMap_subset_convexHull v)

/-- On a finite nonempty vertex type, the metric diameter of `Set.range (K.polyhedralMap v)`
equals the maximum pairwise distance between vertices `v i` and `v j`. -/
theorem diam_range_polyhedralMap_eq_sup' [Fintype ι] [Nonempty ι]
    (K : AbstractSimplicialComplex ι) (v : ι → EuclideanSpace ℝ (Fin d)) :
    Metric.diam (Set.range (K.polyhedralMap v)) =
      (Finset.univ ×ˢ Finset.univ : Finset (ι × ι)).sup' Finset.univ_nonempty
        (fun p ↦ dist (v p.1) (v p.2)) := by
  classical
  let fdist : ι × ι → ℝ := fun p ↦ dist (v p.1) (v p.2)
  let S : Finset (ι × ι) := Finset.univ ×ˢ Finset.univ
  have hSne : S.Nonempty := Finset.univ_nonempty
  have hM0 : 0 ≤ S.sup' hSne fdist := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hmem : (i₀, i₀) ∈ S :=
      Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩
    have hle : fdist (i₀, i₀) ≤ S.sup' hSne fdist := Finset.le_sup' fdist hmem
    simpa [fdist] using hle
  have hle_M : ∀ M : ℝ, (∀ i j : ι, dist (v i) (v j) ≤ M) →
      ∀ u₁ u₂ : K.Realization, dist (K.polyhedralMap v u₁) (K.polyhedralMap v u₂) ≤ M := by
    intro M hM u₁ u₂
    have hs₁ : ∑ i : ι, u₁.1 i = 1 := by
      have h := Realization.sum_eq_one K u₁
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
    have hs₂ : ∑ j : ι, u₂.1 j = 1 := by
      have h := Realization.sum_eq_one K u₂
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
    have hdiff : K.polyhedralMap v u₁ - K.polyhedralMap v u₂ =
        ∑ i : ι, ∑ j : ι, (u₁.1 i * u₂.1 j) • (v i - v j) := by
      rw [K.polyhedralMap_eq_sum, K.polyhedralMap_eq_sum]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i : ι, ∑ j : ι, (u₁.1 i * u₂.1 j) • v i = ∑ i : ι, u₁.1 i • v i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, hs₂, one_smul]
      have h2 : ∑ i : ι, ∑ j : ι, (u₁.1 i * u₂.1 j) • v j = ∑ j : ι, u₂.1 j • v j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_comm (u₁.1 _), mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, hs₁, one_smul]
      rw [h1, h2]
    rw [dist_eq_norm, hdiff]
    have hle1 : ‖∑ i : ι, ∑ j : ι, (u₁.1 i * u₂.1 j) • (v i - v j)‖ ≤
        ∑ i : ι, ‖∑ j : ι, (u₁.1 i * u₂.1 j) • (v i - v j)‖ := norm_sum_le _ _
    have hle2 : ∑ i : ι, ‖∑ j : ι, (u₁.1 i * u₂.1 j) • (v i - v j)‖ ≤
        ∑ i : ι, ∑ j : ι, ‖(u₁.1 i * u₂.1 j) • (v i - v j)‖ :=
      Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    have heq3 : ∑ i : ι, ∑ j : ι, ‖(u₁.1 i * u₂.1 j) • (v i - v j)‖ =
        ∑ i : ι, ∑ j : ι, (u₁.1 i * u₂.1 j) * dist (v i) (v j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg
        (mul_nonneg (Realization.nonneg K u₁ i) (Realization.nonneg K u₂ j)),
        dist_eq_norm]
    have hle4 : ∑ i : ι, ∑ j : ι, (u₁.1 i * u₂.1 j) * dist (v i) (v j) ≤
        ∑ i : ι, ∑ j : ι, (u₁.1 i * u₂.1 j) * M := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hM i j)
        (mul_nonneg (Realization.nonneg K u₁ i) (Realization.nonneg K u₂ j))
    have heq5 : ∑ i : ι, ∑ j : ι, (u₁.1 i * u₂.1 j) * M = M := by
      have hsum_inner : ∀ i : ι, ∑ j : ι, (u₁.1 i * u₂.1 j) * M = u₁.1 i * M := by
        intro i
        rw [← Finset.sum_mul, ← Finset.mul_sum, hs₂, mul_one]
      simp_rw [hsum_inner, ← Finset.sum_mul, hs₁, one_mul]
    exact hle1.trans (hle2.trans (heq3.trans_le (hle4.trans_eq heq5)))
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hM0 ?_
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩
    refine hle_M (S.sup' hSne fdist) (fun i j ↦ ?_) u₁ u₂
    have hmem : (i, j) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
    exact Finset.le_sup' (s := S) (f := fdist) hmem
  · refine Finset.sup'_le hSne _ fun p _ ↦ ?_
    have hp1 : v p.1 ∈ Set.range (K.polyhedralMap v) :=
      ⟨K.vertex p.1, K.polyhedralMap_vertex v p.1⟩
    have hp2 : v p.2 ∈ Set.range (K.polyhedralMap v) :=
      ⟨K.vertex p.2, K.polyhedralMap_vertex v p.2⟩
    exact Metric.dist_le_diam_of_mem (K.isBounded_range_polyhedralMap v) hp1 hp2

/-- A family `F : ℝ → |K| → ℝ^d` is a **continuous flex** of `f₀` on `(-ε, ε)` if `ε > 0`,
`F 0 = f₀`, `(t, u) ↦ F t u` is jointly continuous on `(-ε, ε) × |K|`, every `F t` is a
polyhedron, every face image `F t (Δ_σ)` is congruent to `f₀ (Δ_σ)` for `t ≠ 0`, and the global
image `F t (|K|)` is not congruent to `f₀ (|K|)` for `t ≠ 0`. -/
def IsFlexOf (K : AbstractSimplicialComplex ι)
    (f₀ : K.Realization → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (F : ℝ → K.Realization → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < ε ∧ F 0 = f₀ ∧
    Continuous (fun p : Set.Ioo (-ε) ε × K.Realization ↦ F p.1.1 p.2) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, K.IsPolyhedron (F t)) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 → ∀ σ ∈ K,
      (F t '' K.simplexSet σ).AreCongruent (f₀ '' K.simplexSet σ)) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
      ¬ (Set.range (F t)).AreCongruent (Set.range f₀))

/-- Definitional unfolding of `AbstractSimplicialComplex.IsFlexOf`. -/
theorem isFlexOf_def (K : AbstractSimplicialComplex ι)
    (f₀ : K.Realization → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (F : ℝ → K.Realization → EuclideanSpace ℝ (Fin d)) :
    K.IsFlexOf f₀ ε F ↔
      0 < ε ∧ F 0 = f₀ ∧
        Continuous (fun p : Set.Ioo (-ε) ε × K.Realization ↦ F p.1.1 p.2) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, K.IsPolyhedron (F t)) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 → ∀ σ ∈ K,
          (F t '' K.simplexSet σ).AreCongruent (f₀ '' K.simplexSet σ)) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
          ¬ (Set.range (F t)).AreCongruent (Set.range f₀)) :=
  Iff.rfl

/-- Characterization of `AbstractSimplicialComplex.IsFlexOf`. -/
theorem isFlexOf_iff (K : AbstractSimplicialComplex ι)
    (f₀ : K.Realization → EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (F : ℝ → K.Realization → EuclideanSpace ℝ (Fin d)) :
    K.IsFlexOf f₀ ε F ↔
      0 < ε ∧ F 0 = f₀ ∧
        Continuous (fun p : Set.Ioo (-ε) ε × K.Realization ↦ F p.1.1 p.2) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, K.IsPolyhedron (F t)) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 → ∀ σ ∈ K,
          (F t '' K.simplexSet σ).AreCongruent (f₀ '' K.simplexSet σ)) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
          ¬ (Set.range (F t)).AreCongruent (Set.range f₀)) :=
  Iff.rfl

/-- A polyhedron `f₀ : |K| → ℝ^d` is **flexible** if it admits a continuous flex on some open
interval `(-ε, ε)` (`ε > 0`). -/
def IsFlexiblePolyhedron {K : AbstractSimplicialComplex ι}
    (f₀ : K.Realization → EuclideanSpace ℝ (Fin d)) : Prop :=
  K.IsPolyhedron f₀ ∧
    ∃ ε : ℝ, ∃ F : ℝ → K.Realization → EuclideanSpace ℝ (Fin d), K.IsFlexOf f₀ ε F

/-- Definitional unfolding of `AbstractSimplicialComplex.IsFlexiblePolyhedron`. -/
theorem isFlexiblePolyhedron_def {K : AbstractSimplicialComplex ι}
    (f₀ : K.Realization → EuclideanSpace ℝ (Fin d)) :
    K.IsFlexiblePolyhedron f₀ ↔
      K.IsPolyhedron f₀ ∧
        ∃ ε : ℝ, ∃ F : ℝ → K.Realization → EuclideanSpace ℝ (Fin d), K.IsFlexOf f₀ ε F :=
  Iff.rfl

/-- Characterization of `AbstractSimplicialComplex.IsFlexiblePolyhedron`. -/
theorem isFlexiblePolyhedron_iff {K : AbstractSimplicialComplex ι}
    (f₀ : K.Realization → EuclideanSpace ℝ (Fin d)) :
    K.IsFlexiblePolyhedron f₀ ↔
      K.IsPolyhedron f₀ ∧
        ∃ ε : ℝ, ∃ F : ℝ → K.Realization → EuclideanSpace ℝ (Fin d), K.IsFlexOf f₀ ε F :=
  Iff.rfl

/-- Constructor for a continuous flex from a vertex trajectory `V : ℝ → ι → ℝ^d` preserving
facewise edge lengths and changing the global diameter for `t ≠ 0`. -/
theorem IsFlexOf.of_vertexFamily [Finite ι]
    (K : AbstractSimplicialComplex ι) {v₀ : ι → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    {V : ℝ → ι → EuclideanSpace ℝ (Fin d)} (hε : 0 < ε) (hV0 : V 0 = v₀)
    (hcont : ∀ i, ContinuousOn (fun t ↦ V t i) (Set.Ioo (-ε) ε))
    (haff : ∀ t ∈ Set.Ioo (-ε) ε, ∀ σ ∈ K, AffineIndependent ℝ (fun i : σ ↦ V t i.1))
    (hdist : ∀ t ∈ Set.Ioo (-ε) ε, ∀ σ ∈ K, ∀ i ∈ σ, ∀ j ∈ σ,
      dist (V t i) (V t j) = dist (v₀ i) (v₀ j))
    (hdiam : ∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
      Metric.diam (Set.range (K.polyhedralMap (V t))) ≠
        Metric.diam (Set.range (K.polyhedralMap v₀))) :
    K.IsFlexOf (K.polyhedralMap v₀) ε (fun t ↦ K.polyhedralMap (V t)) := by
  refine ⟨hε, congrArg K.polyhedralMap hV0, ?_, ?_, ?_, ?_⟩
  · exact K.continuous_uncurry_polyhedralMap (T := Set.Ioo (-ε) ε)
      (V := fun t : Set.Ioo (-ε) ε ↦ V t.1)
      fun i ↦ continuousOn_iff_continuous_domRestrict.mp (hcont i)
  · intro t ht
    exact (K.isPolyhedron_polyhedralMap_iff (V t)).mpr (haff t ht)
  · intro t ht _ σ hσ
    exact K.areCongruent_image_polyhedralMap_simplexSet_of_dist_eq hσ (hdist t ht σ hσ)
  · intro t ht ht0 hcong
    exact hdiam t ht ht0 hcong.diam_eq

end Flexes

section Witness

/-- Non-vacuity witness: there exists an embedded polyhedron in `ℝ³` on the `3`-simplex
complex `⊤` over `Fin 4`. -/
theorem exists_isEmbeddedPolyhedron_fin3 :
    ∃ (K : AbstractSimplicialComplex (Fin 4))
      (f : K.Realization → EuclideanSpace ℝ (Fin 3)),
      K.IsEmbeddedPolyhedron f := by
  let K : AbstractSimplicialComplex (Fin 4) := ⊤
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    EuclideanGeometry.orthogonalCornerTetrahedronVertices
  refine ⟨K, K.polyhedralMap v, ?_, ?_⟩
  · rw [K.isPolyhedron_polyhedralMap_iff]
    intro σ _
    exact EuclideanGeometry.affineIndependent_orthogonalCornerTetrahedronVertices.comp_embedding
      ⟨Subtype.val, Subtype.val_injective⟩
  · intro u₁ u₂ heq
    have haff : AffineIndependent ℝ (fun i : (Finset.univ : Finset (Fin 4)) ↦ v i.1) :=
      EuclideanGeometry.affineIndependent_orthogonalCornerTetrahedronVertices.comp_embedding
        ⟨Subtype.val, Subtype.val_injective⟩
    have hu₁ : u₁ ∈ K.simplexSet Finset.univ := by simp
    have hu₂ : u₂ ∈ K.simplexSet Finset.univ := by simp
    exact K.injOn_polyhedralMap_simplexSet haff hu₁ hu₂ heq

end Witness

end AbstractSimplicialComplex
