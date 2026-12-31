/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Polyhedron/Basic.lean`.
Modified for Lean Pool: module paths; only the declarations used by `SteffenPolyhedron`
are kept. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanPool.SteffenPolyhedron.PaperLib.TwoDistanceBasic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import LeanPool.SteffenPolyhedron.PaperLib.Tetrahedron

/-!
# Polyhedral Realizations, Congruence, and Continuous Flexes

Foundational theory of barycentric polyhedral maps from the geometric realization `|K|` of an
abstract simplicial complex `K` into Euclidean space `ℝ^d`, characterizations of polyhedra and
embedded polyhedra, rigid-motion congruence, vertex determination of diameter, and continuous
flexes.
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
  u.val.sum fun i r ↦ r • v i

/-- Definitional unfolding of `AbstractSimplicialComplex.polyhedralMap`. -/
theorem polyhedralMap_def (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) (u : K.Realization) :
    K.polyhedralMap v u = u.val.sum fun i r ↦ r • v i :=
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
    K.polyhedralMap v u = ∑ i, u.val i • v i := by
  rw [polyhedralMap_def]
  exact Finsupp.sum_fintype u.val (fun i r ↦ r • v i) (fun _ ↦ zero_smul ℝ _)

/-- Every barycentric polyhedral map is continuous for the weak topology on `|K|`. -/
theorem continuous_polyhedralMap (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    Continuous (K.polyhedralMap v) := by
  rw [continuous_iff_faceInclusion]
  intro σ
  have hcomp : K.polyhedralMap v ∘ K.faceInclusion σ =
      fun x : StandardSimplex σ.val ↦ ∑ i ∈ σ.val, x.val i • v i := by
    funext x
    rw [Function.comp_apply, polyhedralMap_def, K.faceInclusion_val]
    exact Finsupp.sum_of_support_subset _ (StandardSimplex.support_subset x)
      (fun i r ↦ r • v i) (fun _ _ ↦ zero_smul ℝ _)
  rw [hcomp]
  refine continuous_finsetSum σ.val fun i _ ↦ ?_
  have hcoe : Continuous (fun x : StandardSimplex σ.val ↦ (x.val : ι → ℝ)) :=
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
      fun p : T × K.Realization ↦ ∑ i : ι, p.2.val i • V p.1 i := by
    funext p
    exact K.polyhedralMap_eq_sum (V p.1) p.2
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hcoord : Continuous (fun p : T × K.Realization ↦ p.2.val i) :=
    ((continuous_apply i).comp K.continuous_realization_coe).comp continuous_snd
  exact hcoord.smul ((hV i).comp continuous_fst)

end BarycentricMap

section SimplexSets

variable {ι : Type*} {d : ℕ}

/-- The closed simplex subset `Δ_σ ⊆ |K|` consisting of points supported in `σ`. -/
def simplexSet (K : AbstractSimplicialComplex ι) (σ : Finset ι) : Set K.Realization :=
  {u : K.Realization | (u.val.support : Set ι) ⊆ (σ : Set ι)}

/-- Membership in `K.simplexSet σ` means support containment in `σ`. -/
@[simp, grind =]
theorem mem_simplexSet_iff (K : AbstractSimplicialComplex ι) (σ : Finset ι)
    (u : K.Realization) :
    u ∈ K.simplexSet σ ↔ (u.val.support : Set ι) ⊆ (σ : Set ι) :=
  Iff.rfl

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
    refine ⟨u.val, ?_, ?_⟩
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

private lemma eq_of_polyhedralMap_eq_on_simplex {K : AbstractSimplicialComplex ι}
    {v : ι → EuclideanSpace ℝ (Fin d)} {σ : Finset ι}
    (haff : AffineIndependent ℝ (fun i : σ ↦ v i.val))
    {u : K.Realization} (hu : (u.val.support : Set ι) ⊆ (σ : Set ι))
    {w : ι →₀ ℝ} (hwsum : w.sum (fun _ r ↦ r) = 1) (hwsupp : (w.support : Set ι) ⊆ (σ : Set ι))
    (heq : K.polyhedralMap v u = w.sum fun i r ↦ r • v i) :
    u.val = w := by
  classical
  rw [Finset.coe_subset] at hu hwsupp
  have husum : ∑ i : σ, u.val i.val = 1 := by
    rw [Finset.sum_coe_sort σ (fun i ↦ u.val i)]
    exact (Finsupp.sum_of_support_subset u.val hu _ (fun _ _ ↦ rfl)).symm.trans
      (Realization.sum_eq_one K u)
  have hwsum' : ∑ i : σ, w i.val = 1 := by
    rw [Finset.sum_coe_sort σ (fun i ↦ w i)]
    exact (Finsupp.sum_of_support_subset w hwsupp _ (fun _ _ ↦ rfl)).symm.trans hwsum
  have hcomb :
      Finset.univ.affineCombination ℝ (fun i : σ ↦ v i.val) (fun i : σ ↦ u.val i.val) =
        Finset.univ.affineCombination ℝ (fun i : σ ↦ v i.val) (fun i : σ ↦ w i.val) := by
    rw [Finset.univ.affineCombination_eq_linear_combination (fun i : σ ↦ v i.val)
        (fun i : σ ↦ u.val i.val) husum,
      Finset.univ.affineCombination_eq_linear_combination (fun i : σ ↦ v i.val)
        (fun i : σ ↦ w i.val) hwsum']
    have h1 : ∑ i : σ, u.val i.val • v i.val = K.polyhedralMap v u := by
      rw [Finset.sum_coe_sort σ (fun i ↦ u.val i • v i), polyhedralMap_def]
      exact (Finsupp.sum_of_support_subset u.val hu (fun i r ↦ r • v i)
        (fun _ _ ↦ zero_smul ℝ _)).symm
    have h2 : ∑ i : σ, w i.val • v i.val = w.sum fun i r ↦ r • v i := by
      rw [Finset.sum_coe_sort σ (fun i ↦ w i • v i)]
      exact (Finsupp.sum_of_support_subset w hwsupp (fun i r ↦ r • v i)
        (fun _ _ ↦ zero_smul ℝ _)).symm
    rw [h1, h2, heq]
  have hcoord : ∀ i : σ, u.val i.val = w i.val := fun i ↦
    (haff.affineCombination_eq_iff_eq husum hwsum').mp hcomb i (Finset.mem_univ i)
  ext i
  by_cases hi : i ∈ σ
  · exact hcoord ⟨i, hi⟩
  · have h1 : u.val i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hi (hu h)
    have h2 : w i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hi (hwsupp h)
    rw [h1, h2]

/-- If the vertex family `(v i)_{i ∈ σ}` is affinely independent, then `K.polyhedralMap v` is
injective on `K.simplexSet σ`. -/
theorem injOn_polyhedralMap_simplexSet (K : AbstractSimplicialComplex ι)
    {v : ι → EuclideanSpace ℝ (Fin d)} {σ : Finset ι}
    (haff : AffineIndependent ℝ (fun i : σ ↦ v i.val)) :
    Set.InjOn (K.polyhedralMap v) (K.simplexSet σ) := by
  intro u₁ hu₁ u₂ hu₂ heq
  apply Subtype.ext
  exact eq_of_polyhedralMap_eq_on_simplex haff hu₁
    (Realization.sum_eq_one K u₂) hu₂ (by rw [heq, polyhedralMap_def])

/-- On a face with affinely independent vertices, a point `u ∈ K.simplexSet σ` maps into the
convex hull of a subface `τ ⊆ σ` only if `u` is supported in `τ`. -/
theorem support_subset_of_polyhedralMap_mem_convexHull (K : AbstractSimplicialComplex ι)
    {v : ι → EuclideanSpace ℝ (Fin d)} {σ τ : Finset ι} (hτ : τ ⊆ σ)
    (haff : AffineIndependent ℝ (fun i : σ ↦ v i.val)) {u : K.Realization}
    (hu : u ∈ K.simplexSet σ)
    (hmem : K.polyhedralMap v u ∈ convexHull ℝ (v '' (τ : Set ι))) :
    (u.val.support : Set ι) ⊆ (τ : Set ι) := by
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
  have huw : u.val = w :=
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
        ∀ x : StandardSimplex σ.val, f (K.faceInclusion σ x) = A x.val) ∧
      AffineIndependent ℝ (fun i : σ.val ↦ f (K.vertex i.val))

/-- A map `f : |K| → ℝ^d` is a polyhedron if and only if its vertex images are affinely
independent on every face and `f` equals the barycentric polyhedral map of its vertices. -/
theorem isPolyhedron_iff_eq_polyhedralMap {K : AbstractSimplicialComplex ι}
    {f : K.Realization → EuclideanSpace ℝ (Fin d)} :
    K.IsPolyhedron f ↔
      (∀ σ ∈ K, AffineIndependent ℝ (fun i : σ ↦ f (K.vertex i.val))) ∧
        f = K.polyhedralMap (fun i ↦ f (K.vertex i)) := by
  classical
  constructor
  · rintro ⟨_, hfaces⟩
    refine ⟨fun σ hσ ↦ (hfaces ⟨σ, hσ⟩).2, ?_⟩
    funext u
    let σ : Face K := K.carrier u
    rcases (hfaces σ).1 with ⟨A, hA⟩
    have hvertex : ∀ i ∈ σ.val, A (Finsupp.single i (1 : ℝ)) = f (K.vertex i) := by
      intro i hi
      have hmem : Finsupp.single i (1 : ℝ) ∈
          convexHull ℝ (σ.val.image (fun w ↦ Finsupp.single w (1 : ℝ)) : Set (ι →₀ ℝ)) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      let xᵢ : StandardSimplex σ.val := ⟨Finsupp.single i 1, hmem⟩
      have hinc : K.faceInclusion σ xᵢ = K.vertex i := by
        apply Subtype.ext
        rw [K.faceInclusion_val, K.vertex_val]
      rw [← hA xᵢ, hinc]
    let xᵤ : StandardSimplex σ.val := ⟨u.val, K.mem_convexHull_carrier u⟩
    have hincᵤ : K.faceInclusion σ xᵤ = u := Subtype.ext (K.faceInclusion_val σ xᵤ)
    have hsupp : u.val.support ⊆ σ.val := by
      change u.val.support ⊆ (K.carrier u).val
      rw [K.carrier_val]
    have hsum1 : ∑ i ∈ σ.val, u.val i = 1 :=
      (Finsupp.sum_of_support_subset u.val hsupp _ (fun _ _ ↦ rfl)).symm.trans
        (Realization.sum_eq_one K u)
    have hu_comb :
        σ.val.affineCombination ℝ (fun i ↦ Finsupp.single i (1 : ℝ)) u.val = u.val := by
      rw [σ.val.affineCombination_eq_linear_combination _ _ hsum1]
      exact (Finsupp.sum_of_support_subset u.val hsupp
        (fun i r ↦ r • Finsupp.single i (1 : ℝ))
        (fun _ _ ↦ zero_smul ℝ _)).symm.trans (by
          simpa [Finsupp.sum, smul_eq_mul] using u.val.sum_single)
    calc
      f u = f (K.faceInclusion σ xᵤ) := by rw [hincᵤ]
      _ = A u.val := hA xᵤ
      _ = A (σ.val.affineCombination ℝ (fun i ↦ Finsupp.single i (1 : ℝ)) u.val) := by
        rw [hu_comb]
      _ = σ.val.affineCombination ℝ (fun i ↦ A (Finsupp.single i (1 : ℝ))) u.val :=
        σ.val.map_affineCombination _ _ hsum1 A
      _ = ∑ i ∈ σ.val, u.val i • A (Finsupp.single i (1 : ℝ)) :=
        σ.val.affineCombination_eq_linear_combination _ _ hsum1
      _ = ∑ i ∈ σ.val, u.val i • f (K.vertex i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hvertex i hi]
      _ = K.polyhedralMap (fun i ↦ f (K.vertex i)) u := by
        rw [polyhedralMap_def]
        exact (Finsupp.sum_of_support_subset u.val hsupp
          (fun i r ↦ r • f (K.vertex i)) (fun _ _ ↦ zero_smul ℝ _)).symm
  · rintro ⟨haff, hfeq⟩
    rw [hfeq]
    refine ⟨K.continuous_polyhedralMap _, fun σ ↦ ?_⟩
    refine ⟨⟨(Finsupp.linearCombination ℝ (fun i ↦ f (K.vertex i))).toAffineMap, fun x ↦ ?_⟩, ?_⟩
    · simp [polyhedralMap_def, Finsupp.linearCombination_apply]
    · simpa only [polyhedralMap_vertex] using haff σ.val σ.property

/-- A barycentric polyhedral map `K.polyhedralMap v` is a polyhedron if and only if `v` is
affinely independent on every face of `K`. -/
theorem isPolyhedron_polyhedralMap_iff (K : AbstractSimplicialComplex ι)
    (v : ι → EuclideanSpace ℝ (Fin d)) :
    K.IsPolyhedron (K.polyhedralMap v) ↔
      ∀ σ ∈ K, AffineIndependent ℝ (fun i : σ ↦ v i.val) := by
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

/-- Characterization of `AbstractSimplicialComplex.IsEmbeddedPolyhedron`. -/
@[simp, grind =]
theorem isEmbeddedPolyhedron_iff {K : AbstractSimplicialComplex ι}
    (f : K.Realization → EuclideanSpace ℝ (Fin d)) :
    K.IsEmbeddedPolyhedron f ↔ K.IsPolyhedron f ∧ Function.Injective f :=
  Iff.rfl

end PolyhedronDef

end AbstractSimplicialComplex

section CongruenceAndDiam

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
      exact Metric.edist_le_ediam_of_mem (e ⟨x₁, hx₁⟩).property (e ⟨x₂, hx₂⟩).property
    · have hsym := h.symm
      rw [Set.areCongruent_def] at hsym
      rcases hsym with ⟨e, he⟩
      refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
      rw [he ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩]
      exact Metric.edist_le_ediam_of_mem (e ⟨y₁, hy₁⟩).property (e ⟨y₂, hy₂⟩).property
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
    (fun i : σ ↦ v i.val) (fun i : σ ↦ w i.val) (fun i j ↦ hdist i.val i.property j.val j.property)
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
  have hmem : K.polyhedralMap v u ∈ convexHull ℝ (v '' (u.val.support : Set ι)) := by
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
    have hs₁ : ∑ i : ι, u₁.val i = 1 := by
      have h := Realization.sum_eq_one K u₁
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
    have hs₂ : ∑ j : ι, u₂.val j = 1 := by
      have h := Realization.sum_eq_one K u₂
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
    have hdiff : K.polyhedralMap v u₁ - K.polyhedralMap v u₂ =
        ∑ i : ι, ∑ j : ι, (u₁.val i * u₂.val j) • (v i - v j) := by
      rw [K.polyhedralMap_eq_sum, K.polyhedralMap_eq_sum]
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i : ι, ∑ j : ι, (u₁.val i * u₂.val j) • v i = ∑ i : ι, u₁.val i • v i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, hs₂, one_smul]
      have h2 : ∑ i : ι, ∑ j : ι, (u₁.val i * u₂.val j) • v j = ∑ j : ι, u₂.val j • v j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [mul_comm (u₁.val _), mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, hs₁, one_smul]
      rw [h1, h2]
    rw [dist_eq_norm, hdiff]
    have hle1 : ‖∑ i : ι, ∑ j : ι, (u₁.val i * u₂.val j) • (v i - v j)‖ ≤
        ∑ i : ι, ‖∑ j : ι, (u₁.val i * u₂.val j) • (v i - v j)‖ := norm_sum_le _ _
    have hle2 : ∑ i : ι, ‖∑ j : ι, (u₁.val i * u₂.val j) • (v i - v j)‖ ≤
        ∑ i : ι, ∑ j : ι, ‖(u₁.val i * u₂.val j) • (v i - v j)‖ :=
      Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    have heq3 : ∑ i : ι, ∑ j : ι, ‖(u₁.val i * u₂.val j) • (v i - v j)‖ =
        ∑ i : ι, ∑ j : ι, (u₁.val i * u₂.val j) * dist (v i) (v j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg
        (mul_nonneg (Realization.nonneg K u₁ i) (Realization.nonneg K u₂ j)),
        dist_eq_norm]
    have hle4 : ∑ i : ι, ∑ j : ι, (u₁.val i * u₂.val j) * dist (v i) (v j) ≤
        ∑ i : ι, ∑ j : ι, (u₁.val i * u₂.val j) * M := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hM i j)
        (mul_nonneg (Realization.nonneg K u₁ i) (Realization.nonneg K u₂ j))
    have heq5 : ∑ i : ι, ∑ j : ι, (u₁.val i * u₂.val j) * M = M := by
      have hsum_inner : ∀ i : ι, ∑ j : ι, (u₁.val i * u₂.val j) * M = u₁.val i * M := by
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
    Continuous (fun p : Set.Ioo (-ε) ε × K.Realization ↦ F p.1.val p.2) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, K.IsPolyhedron (F t)) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 → ∀ σ ∈ K,
      (F t '' K.simplexSet σ).AreCongruent (f₀ '' K.simplexSet σ)) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
      ¬ (Set.range (F t)).AreCongruent (Set.range f₀))

/-- A polyhedron `f₀ : |K| → ℝ^d` is **flexible** if it admits a continuous flex on some open
interval `(-ε, ε)` (`ε > 0`). -/
def IsFlexiblePolyhedron {K : AbstractSimplicialComplex ι}
    (f₀ : K.Realization → EuclideanSpace ℝ (Fin d)) : Prop :=
  K.IsPolyhedron f₀ ∧
    ∃ ε : ℝ, ∃ F : ℝ → K.Realization → EuclideanSpace ℝ (Fin d), K.IsFlexOf f₀ ε F

/-- Constructor for a continuous flex from a vertex trajectory `V : ℝ → ι → ℝ^d` preserving
facewise edge lengths and changing the global diameter for `t ≠ 0`. -/
theorem IsFlexOf.of_vertexFamily [Finite ι]
    (K : AbstractSimplicialComplex ι) {v₀ : ι → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    {V : ℝ → ι → EuclideanSpace ℝ (Fin d)} (hε : 0 < ε) (hV0 : V 0 = v₀)
    (hcont : ∀ i, ContinuousOn (fun t ↦ V t i) (Set.Ioo (-ε) ε))
    (haff : ∀ t ∈ Set.Ioo (-ε) ε, ∀ σ ∈ K, AffineIndependent ℝ (fun i : σ ↦ V t i.val))
    (hdist : ∀ t ∈ Set.Ioo (-ε) ε, ∀ σ ∈ K, ∀ i ∈ σ, ∀ j ∈ σ,
      dist (V t i) (V t j) = dist (v₀ i) (v₀ j))
    (hdiam : ∀ t ∈ Set.Ioo (-ε) ε, t ≠ 0 →
      Metric.diam (Set.range (K.polyhedralMap (V t))) ≠
        Metric.diam (Set.range (K.polyhedralMap v₀))) :
    K.IsFlexOf (K.polyhedralMap v₀) ε (fun t ↦ K.polyhedralMap (V t)) := by
  refine ⟨hε, congrArg K.polyhedralMap hV0, ?_, ?_, ?_, ?_⟩
  · exact K.continuous_uncurry_polyhedralMap (T := Set.Ioo (-ε) ε)
      (V := fun t : Set.Ioo (-ε) ε ↦ V t.val)
      fun i ↦ continuousOn_iff_continuous_domRestrict.mp (hcont i)
  · intro t ht
    exact (K.isPolyhedron_polyhedralMap_iff (V t)).mpr (haff t ht)
  · intro t ht _ σ hσ
    exact K.areCongruent_image_polyhedralMap_simplexSet_of_dist_eq hσ (hdist t ht σ hσ)
  · intro t ht ht0 hcong
    exact hdiam t ht ht0 hcong.diam_eq

end Flexes

end AbstractSimplicialComplex
