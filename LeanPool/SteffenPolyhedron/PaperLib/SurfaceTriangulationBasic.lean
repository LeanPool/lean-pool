/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/SurfaceTriangulation/Basic.lean`.
Modified for Lean Pool: module paths; only the declarations used by `SteffenPolyhedron`
are kept. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.Contiguity
public import LeanPool.SteffenPolyhedron.PaperLib.FaceVectorBasic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Group.End
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import LeanPool.SteffenPolyhedron.PaperLib.CliqueComplex

/-!
# Combinatorial Surface Triangulations and Vertex Links

Foundational theory of finite two-dimensional combinatorial surface triangulations (with or without
boundary) on `PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`: $1$-dimensional link
cycle/path predicates, decidability-free vertex links, interior and boundary vertices, surface
triangulations, purity and strong $2$-pseudomanifold structure, handshaking and Euler characteristic
identities, vertex lower bounds, and `SimplicialEquiv` transport.
-/

public section

/-! ### 1. One-dimensional cycle and path link predicates -/

namespace PreAbstractSimplicialComplex

section LinkPredicates

variable {ι κ : Type*}

/-- Under `[DecidableEq ι]`, `IsConnected` is equivalent to nonemptiness and `oneSkeleton`
reachability between active vertices. -/
theorem isConnected_iff_oneSkeleton_reachable [DecidableEq ι] {L : PreAbstractSimplicialComplex ι} :
    L.IsConnected ↔
      L ≠ ⊥ ∧ ∀ u ∈ L.vertices, ∀ v ∈ L.vertices, L.oneSkeleton.Reachable u v := by
  have hreach : ∀ u v : ι, Relation.ReflTransGen L.Adj u v ↔ L.oneSkeleton.Reachable u v := by
    intro u v; rw [SimpleGraph.reachable_iff_reflTransGen]; constructor
    · intro h; induction h with
      | refl => exact .refl
      | @tail b c _ hs ih =>
        by_cases heq : b = c
        · exact heq ▸ ih
        · exact ih.tail (oneSkeleton_adj.mpr ⟨heq, adj_iff.mp hs⟩)
    · intro h; induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail (adj_iff.mpr (oneSkeleton_adj.mp hs).2)
  rw [isConnected_iff, vertices_nonempty_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ hreach u v

/-- A precomplex `L` is a link cycle if it is finite, pure `1`-dimensional, nonempty, connected on
active vertices, and every active vertex has degree `2` in `L.oneSkeleton`. -/
def IsLinkCycle (L : PreAbstractSimplicialComplex ι) : Prop :=
  L.IsFinite ∧ L.IsPure 1 ∧ L ≠ ⊥ ∧
    (∀ u ∈ L.vertices, ∀ v ∈ L.vertices, L.oneSkeleton.Reachable u v) ∧
    ∀ v ∈ L.vertices, ({w : ι | L.oneSkeleton.Adj v w}).ncard = 2

@[simp, grind =]
theorem isLinkCycle_iff {L : PreAbstractSimplicialComplex ι} :
    L.IsLinkCycle ↔ L.IsFinite ∧ L.IsPure 1 ∧ L ≠ ⊥ ∧
      (∀ u ∈ L.vertices, ∀ v ∈ L.vertices, L.oneSkeleton.Reachable u v) ∧
      ∀ v ∈ L.vertices, ({w : ι | L.oneSkeleton.Adj v w}).ncard = 2 := by rfl

/-- A precomplex `L` is a link path if it is finite, pure `1`-dimensional, nonempty, connected on
active vertices, every active vertex has degree `1` or `2`, and exactly two have degree `1`. -/
def IsLinkPath (L : PreAbstractSimplicialComplex ι) : Prop :=
  L.IsFinite ∧ L.IsPure 1 ∧ L ≠ ⊥ ∧
    (∀ u ∈ L.vertices, ∀ v ∈ L.vertices, L.oneSkeleton.Reachable u v) ∧
    (∀ v ∈ L.vertices, ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1 ∨
      ({w : ι | L.oneSkeleton.Adj v w}).ncard = 2) ∧
    ({v ∈ L.vertices | ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1}).ncard = 2

namespace SimplicialEquiv

variable {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}

end SimplicialEquiv
end LinkPredicates
end PreAbstractSimplicialComplex

/-! ### 2. Vertex links and combinatorial surface triangulations -/

namespace AbstractSimplicialComplex

section VertexLink

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- The link of a vertex `v` in an abstract simplicial complex `K`, without `[DecidableEq ι]`. -/
def vertexLink (K : AbstractSimplicialComplex ι) (v : ι) : PreAbstractSimplicialComplex ι where
  faces := {ρ : Finset ι | ρ.Nonempty ∧ v ∉ ρ ∧ ∃ σ ∈ K, (σ : Set ι) = insert v (ρ : Set ι)}
  isRelLowerSet_faces := by
    classical
    rintro a ⟨ha, hva, σ, hσ, hset⟩
    refine ⟨ha, fun {b} hba hb ↦ ⟨hb, fun hvb ↦ hva (hba hvb), insert v b, ?_, by simp⟩⟩
    refine (K.isRelLowerSet_faces hσ).2 (fun x hx ↦ ?_) (Finset.insert_nonempty v b)
    rw [← Finset.mem_coe, hset]
    exact (Finset.mem_insert.mp hx).elim (fun h ↦ by rw [h]; exact Set.mem_insert v _)
      (fun hxb ↦ Set.mem_insert_of_mem v (Finset.mem_coe.mpr (hba hxb)))

theorem mem_vertexLink_iff_exists {v : ι} {ρ : Finset ι} :
    ρ ∈ K.vertexLink v ↔
      ρ.Nonempty ∧ v ∉ ρ ∧ ∃ σ ∈ K, (σ : Set ι) = insert v (ρ : Set ι) := by rfl

@[simp, grind =]
theorem mem_vertexLink_iff [DecidableEq ι] {v : ι} {ρ : Finset ι} :
    ρ ∈ K.vertexLink v ↔ ρ.Nonempty ∧ v ∉ ρ ∧ insert v ρ ∈ K := by
  rw [mem_vertexLink_iff_exists]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨σ, hσ, hset⟩ ↦ ?_,
    fun h ↦ ⟨insert v ρ, h, by simp⟩⟩
  have hcoe : (σ : Set ι) = ((insert v ρ : Finset ι) : Set ι) := by simpa using hset
  rwa [← Finset.coe_inj.mp hcoe]

theorem mem_vertices_vertexLink_iff {v w : ι} :
    w ∈ (K.vertexLink v).vertices ↔ K.oneSkeleton.Adj v w := by
  classical
  rw [PreAbstractSimplicialComplex.mem_vertices, mem_vertexLink_iff, oneSkeleton_adj]
  simp only [Finset.singleton_nonempty, Finset.mem_singleton, true_and]

theorem oneSkeleton_vertexLink_adj_iff [DecidableEq ι] {v u w : ι} :
    (K.vertexLink v).oneSkeleton.Adj u w ↔
      u ≠ w ∧ v ≠ u ∧ v ≠ w ∧ ({v, u, w} : Finset ι) ∈ K := by
  rw [PreAbstractSimplicialComplex.oneSkeleton_adj, mem_vertexLink_iff]
  simp only [Finset.insert_nonempty, Finset.mem_insert, Finset.mem_singleton, not_or, true_and]
  tauto

end VertexLink

section SurfaceTriangulation

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- A vertex `v` of `K` is an interior vertex when its vertex link is a link cycle. -/
def IsInteriorVertex (K : AbstractSimplicialComplex ι) (v : ι) : Prop :=
  (K.vertexLink v).IsLinkCycle

@[simp, grind =]
theorem isInteriorVertex_iff {v : ι} : K.IsInteriorVertex v ↔ (K.vertexLink v).IsLinkCycle := by rfl

/-- An abstract simplicial complex `K` on `ι` is a surface triangulation if `ι` is finite,
`K.oneSkeleton` is connected, and every vertex link is either a link cycle or a link path. -/
def IsSurfaceTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  Finite ι ∧ K.oneSkeleton.Connected ∧
    ∀ v : ι, (K.vertexLink v).IsLinkCycle ∨ (K.vertexLink v).IsLinkPath

@[simp, grind =]
theorem isSurfaceTriangulation_iff :
    K.IsSurfaceTriangulation ↔ Finite ι ∧ K.oneSkeleton.Connected ∧
      ∀ v : ι, (K.vertexLink v).IsLinkCycle ∨ (K.vertexLink v).IsLinkPath := by rfl

theorem oneSkeleton_connected_iff_isConnected [DecidableEq ι] :
    K.oneSkeleton.Connected ↔ Nonempty ι ∧ K.toPreAbstractSimplicialComplex.IsConnected := by
  rw [PreAbstractSimplicialComplex.isConnected_iff_oneSkeleton_reachable]
  have hv : ∀ x : ι, x ∈ K.toPreAbstractSimplicialComplex.vertices := fun x ↦
    PreAbstractSimplicialComplex.mem_vertices.mpr (K.singleton_mem x)
  refine ⟨fun h ↦ ⟨h.nonempty, PreAbstractSimplicialComplex.vertices_nonempty_iff.mp
      ⟨h.nonempty.some, hv _⟩, fun u _ w _ ↦ h.preconnected u w⟩, ?_⟩
  rintro ⟨_, -, hreach⟩; exact ⟨fun u w ↦ hreach u (hv u) w (hv w)⟩

/-- A closed surface triangulation is a surface triangulation in which every vertex is interior. -/
def IsClosedSurfaceTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsSurfaceTriangulation ∧ ∀ v : ι, K.IsInteriorVertex v

@[simp, grind =]
theorem isClosedSurfaceTriangulation_iff :
    K.IsClosedSurfaceTriangulation ↔ K.IsSurfaceTriangulation ∧ ∀ v : ι, K.IsInteriorVertex v := by
  rfl

theorem IsSurfaceTriangulation.finite_faces (h : K.IsSurfaceTriangulation) : K.faces.Finite := by
  have _ : Finite ι := h.1; exact Set.toFinite _

theorem IsSurfaceTriangulation.isConnected [DecidableEq ι] (h : K.IsSurfaceTriangulation) :
    K.toPreAbstractSimplicialComplex.IsConnected :=
  (oneSkeleton_connected_iff_isConnected.mp h.2.1).2

theorem IsClosedSurfaceTriangulation.isSurfaceTriangulation
    (h : K.IsClosedSurfaceTriangulation) : K.IsSurfaceTriangulation := h.1

/-- Every surface triangulation is pure of dimension `2`. -/
theorem IsSurfaceTriangulation.isPure_two (h : K.IsSurfaceTriangulation) :
    K.toPreAbstractSimplicialComplex.IsPure 2 := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  have hlk_pure : (K.vertexLink v).IsPure 1 := (h.2.2 v).elim (·.2.1) (·.2.1)
  by_cases hcard1 : σ.card = 1
  · obtain ⟨u, hu⟩ := PreAbstractSimplicialComplex.vertices_nonempty_iff.mpr
      ((h.2.2 v).elim (·.2.2.1) (·.2.2.1))
    obtain ⟨e, he, -, hecard⟩ := hlk_pure.exists_coface hu
    obtain ⟨-, hve, hins⟩ := mem_vertexLink_iff.mp he
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    have hσv : σ = {v} := by rw [hx] at hv; rw [hx, Finset.mem_singleton.mp hv]
    exact ⟨insert v e, hins, hσv ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v e),
      by rw [Finset.card_insert_of_notMem hve, hecard]⟩
  · have herase : σ.erase v ∈ K.vertexLink v := mem_vertexLink_iff.mpr
      ⟨Finset.card_pos.mp (by
        have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
        rw [Finset.card_erase_of_mem hv]; omega),
       Finset.notMem_erase v σ, by rwa [Finset.insert_erase hv]⟩
    obtain ⟨e, he, hsub, hecard⟩ := hlk_pure.exists_coface herase
    obtain ⟨-, hve, hins⟩ := mem_vertexLink_iff.mp he
    exact ⟨insert v e, hins, (Finset.insert_erase hv).symm ▸ Finset.insert_subset_insert v hsub,
      by rw [Finset.card_insert_of_notMem hve, hecard]⟩

/-- For any abstract simplicial complex, `K.faceCount 0 = Nat.card ι`. -/
theorem faceCount_zero_eq_natCard (K : AbstractSimplicialComplex ι) :
    K.faceCount 0 = Nat.card ι := by
  have himg : {σ : Finset ι | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 1} =
      (fun v : ι ↦ ({v} : Finset ι)) '' Set.univ := Set.ext fun σ ↦
    ⟨fun ⟨_, hc⟩ ↦ by obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc; exact ⟨v, trivial, rfl⟩,
      fun ⟨v, _, h⟩ ↦ h ▸ ⟨K.singleton_mem v, Finset.card_singleton v⟩⟩
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, himg,
    Set.ncard_image_of_injective _ Finset.singleton_injective, Set.ncard_univ]

/-- Euler-characteristic expansion of a surface triangulation: $\chi = f_0 - f_1 + f_2$. -/
theorem IsSurfaceTriangulation.eulerChar_eq (h : K.IsSurfaceTriangulation) :
    K.eulerChar = (K.faceCount 0 : ℤ) - (K.faceCount 1 : ℤ) + (K.faceCount 2 : ℤ) := by
  rw [eulerChar_eq_sum_faceCount h.finite_faces (fun σ hσ ↦ h.isPure_two.card_le hσ),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring

end SurfaceTriangulation
end AbstractSimplicialComplex
