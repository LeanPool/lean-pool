/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/AlgebraicTopology/SimplicialComplex/SurfaceTriangulation/Basic.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.Contiguity
public import LeanPool.SteffenPolyhedron.PaperLib.FaceVectorBasic
public import LeanPool.SteffenPolyhedron.PaperLib.LocallyInjective
public import LeanPool.SteffenPolyhedron.PaperLib.Pseudomanifold

/-!
# Combinatorial Surface Triangulations and Vertex Links

Foundational theory of finite two-dimensional combinatorial surface triangulations (with or without
boundary) on `PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`: $1$-dimensional link
cycle/path predicates, decidability-free vertex links, interior and boundary vertices, surface
triangulations, purity and strong $2$-pseudomanifold structure, handshaking and Euler characteristic
identities, vertex lower bounds, and `SimplicialEquiv` transport.

## Main declarations

- `PreAbstractSimplicialComplex.IsLinkCycle`, `PreAbstractSimplicialComplex.IsLinkPath`,
  `PreAbstractSimplicialComplex.not_isLinkCycle_and_isLinkPath`.
- `AbstractSimplicialComplex.vertexLink`, `AbstractSimplicialComplex.IsInteriorVertex`,
  `AbstractSimplicialComplex.IsBoundaryVertex`, `AbstractSimplicialComplex.IsSurfaceTriangulation`,
  `AbstractSimplicialComplex.IsClosedSurfaceTriangulation`,
  `AbstractSimplicialComplex.IsOncePuncturedSurfaceTriangulation`.
- `AbstractSimplicialComplex.IsSurfaceTriangulation.isPure_two`,
  `AbstractSimplicialComplex.IsSurfaceTriangulation.isWeakPseudomanifold_two`,
  `AbstractSimplicialComplex.IsSurfaceTriangulation.isPseudomanifold_two`.
- `AbstractSimplicialComplex.IsClosedSurfaceTriangulation` handshaking identity
  (`two_mul_faceCount_one_eq_three_mul_faceCount_two`),
  `AbstractSimplicialComplex.IsSurfaceTriangulation.eulerChar_eq`,
  `AbstractSimplicialComplex.IsClosedSurfaceTriangulation.six_le_natCard_of_eulerChar_le_one`.
-/

public section

/-! ### 1. One-dimensional cycle and path link predicates -/

namespace PreAbstractSimplicialComplex
section LinkPredicates

variable {ι κ : Type*}

/-- Every neighbor in `L.oneSkeleton` is an active vertex of `L`. -/
theorem mem_vertices_of_oneSkeleton_adj {L : PreAbstractSimplicialComplex ι} {u v : ι}
    (h : L.oneSkeleton.Adj u v) : v ∈ L.vertices := by
  obtain ⟨-, σ, hσ, hset⟩ := oneSkeleton_adj_iff.mp h
  exact mem_vertices_of_mem hσ
    (by rw [← Finset.mem_coe, hset]; exact Set.mem_insert_of_mem u (Set.mem_singleton v))

theorem finite_oneSkeleton_neighborSet {L : PreAbstractSimplicialComplex ι}
    (hfin : L.IsFinite) (v : ι) : ({w : ι | L.oneSkeleton.Adj v w}).Finite :=
  hfin.subset fun _ hw ↦ mem_vertices_of_oneSkeleton_adj hw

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
theorem isLinkCycle_def (L : PreAbstractSimplicialComplex ι) :
    L.IsLinkCycle ↔ L.IsFinite ∧ L.IsPure 1 ∧ L ≠ ⊥ ∧
      (∀ u ∈ L.vertices, ∀ v ∈ L.vertices, L.oneSkeleton.Reachable u v) ∧
      ∀ v ∈ L.vertices, ({w : ι | L.oneSkeleton.Adj v w}).ncard = 2 := by rfl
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
theorem isLinkPath_def (L : PreAbstractSimplicialComplex ι) :
    L.IsLinkPath ↔ L.IsFinite ∧ L.IsPure 1 ∧ L ≠ ⊥ ∧
      (∀ u ∈ L.vertices, ∀ v ∈ L.vertices, L.oneSkeleton.Reachable u v) ∧
      (∀ v ∈ L.vertices, ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1 ∨
        ({w : ι | L.oneSkeleton.Adj v w}).ncard = 2) ∧
      ({v ∈ L.vertices | ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1}).ncard = 2 := by rfl
@[simp, grind =]
theorem isLinkPath_iff {L : PreAbstractSimplicialComplex ι} :
    L.IsLinkPath ↔ L.IsFinite ∧ L.IsPure 1 ∧ L ≠ ⊥ ∧
      (∀ u ∈ L.vertices, ∀ v ∈ L.vertices, L.oneSkeleton.Reachable u v) ∧
      (∀ v ∈ L.vertices, ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1 ∨
        ({w : ι | L.oneSkeleton.Adj v w}).ncard = 2) ∧
      ({v ∈ L.vertices | ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1}).ncard = 2 := by rfl

theorem IsLinkCycle.isConnected [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
    (h : L.IsLinkCycle) : L.IsConnected :=
  isConnected_iff_oneSkeleton_reachable.mpr ⟨h.2.2.1, h.2.2.2.1⟩

theorem IsLinkPath.isConnected [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
    (h : L.IsLinkPath) : L.IsConnected :=
  isConnected_iff_oneSkeleton_reachable.mpr ⟨h.2.2.1, h.2.2.2.1⟩

theorem IsLinkCycle.encard_neighbors_eq_two {L : PreAbstractSimplicialComplex ι}
    (h : L.IsLinkCycle) {v : ι} (hv : v ∈ L.vertices) :
    ({w : ι | L.oneSkeleton.Adj v w}).encard = 2 := by
  rw [← (finite_oneSkeleton_neighborSet h.1 v).cast_ncard_eq, h.2.2.2.2 v hv]; rfl

theorem IsLinkPath.encard_neighbors_eq_one_or_two {L : PreAbstractSimplicialComplex ι}
    (h : L.IsLinkPath) {v : ι} (hv : v ∈ L.vertices) :
    ({w : ι | L.oneSkeleton.Adj v w}).encard = 1 ∨
      ({w : ι | L.oneSkeleton.Adj v w}).encard = 2 := by
  rw [← (finite_oneSkeleton_neighborSet h.1 v).cast_ncard_eq]
  rcases h.2.2.2.2.1 v hv with h1 | h2
  · exact Or.inl (by rw [h1]; rfl)
  · exact Or.inr (by rw [h2]; rfl)

/-- Every link cycle has at least three active vertices. -/
theorem IsLinkCycle.three_le_ncard_vertices {L : PreAbstractSimplicialComplex ι}
    (h : L.IsLinkCycle) : 3 ≤ L.vertices.ncard := by
  obtain ⟨v, hv⟩ := vertices_nonempty_iff.mpr h.2.2.1
  have hsub : insert v {w : ι | L.oneSkeleton.Adj v w} ⊆ L.vertices :=
    Set.insert_subset hv fun _ hw ↦ mem_vertices_of_oneSkeleton_adj hw
  have hle := Set.ncard_le_ncard hsub h.1
  rwa [Set.ncard_insert_of_notMem (L.oneSkeleton.loopless.irrefl v)
    (finite_oneSkeleton_neighborSet h.1 v), h.2.2.2.2 v hv] at hle

/-- Every link path has at least two active vertices. -/
theorem IsLinkPath.two_le_ncard_vertices {L : PreAbstractSimplicialComplex ι}
    (h : L.IsLinkPath) : 2 ≤ L.vertices.ncard := by
  have hle := Set.ncard_le_ncard (fun _ hv ↦ hv.1 :
    {v ∈ L.vertices | ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1} ⊆ L.vertices) h.1
  rwa [h.2.2.2.2.2] at hle

/-- No simplicial precomplex is simultaneously a link cycle and a link path. -/
theorem not_isLinkCycle_and_isLinkPath (L : PreAbstractSimplicialComplex ι) :
    ¬ (L.IsLinkCycle ∧ L.IsLinkPath) := fun ⟨hc, hp⟩ ↦ by
  have hemp : {v ∈ L.vertices | ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v ⟨hv, h1⟩ ↦ by have := hc.2.2.2.2 v hv; omega
  have h0 := hp.2.2.2.2.2; rw [hemp, Set.ncard_empty] at h0; omega

namespace SimplicialEquiv

variable {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}

private lemma set_eq_image_equiv {α β : Type*} (f : α ≃ β) {S : Set α} {T : Set β}
    (h : ∀ a, f a ∈ T ↔ a ∈ S) : T = f '' S :=
  Set.ext fun b ↦ ⟨fun hb ↦ ⟨f.symm b, (h _).mp (by simpa using hb), f.apply_symm_apply b⟩,
    fun ⟨a, ha, hab⟩ ↦ hab ▸ (h a).mpr ha⟩

private def finsetEquiv (f : ι ≃ κ) : Finset ι ≃ Finset κ where
  toFun s := s.map f.toEmbedding; invFun t := t.map f.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp

theorem mem_vertices_iff (e : SimplicialEquiv K L) (v : ι) : e v ∈ L.vertices ↔ v ∈ K.vertices := by
  rw [mem_vertices, mem_vertices, ← e.map_mem_iff {v}]; simp

@[simp]
theorem oneSkeleton_adj_iff (e : SimplicialEquiv K L) (u v : ι) :
    L.oneSkeleton.Adj (e u) (e v) ↔ K.oneSkeleton.Adj u v := by
  classical rw [oneSkeleton_adj, oneSkeleton_adj, ← e.image_mem_iff {u, v}]; simp

theorem oneSkeleton_reachable_iff (e : SimplicialEquiv K L) (u v : ι) :
    L.oneSkeleton.Reachable (e u) (e v) ↔ K.oneSkeleton.Reachable u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen, SimpleGraph.reachable_iff_reflTransGen]
  refine ⟨fun h ↦ ?_,
    fun h ↦ h.rec .refl fun _ hs ih ↦ ih.tail ((e.oneSkeleton_adj_iff _ _).mpr hs)⟩
  suffices ∀ x y, Relation.ReflTransGen L.oneSkeleton.Adj x y →
      Relation.ReflTransGen K.oneSkeleton.Adj (e.symm x) (e.symm y) by
    simpa using this (e u) (e v) h
  exact fun _ _ hxy ↦ hxy.rec .refl fun _ hs ih ↦
    ih.tail ((e.oneSkeleton_adj_iff _ _).mp (by simpa using hs))

private lemma vertices_eq_image (e : SimplicialEquiv K L) : L.vertices = e.toEquiv '' K.vertices :=
  set_eq_image_equiv e.toEquiv fun x ↦ e.mem_vertices_iff x

theorem isFinite_iff (e : SimplicialEquiv K L) : L.IsFinite ↔ K.IsFinite := by
  rw [isFinite_def, isFinite_def, e.vertices_eq_image,
    Set.finite_image_iff e.toEquiv.injective.injOn]

theorem isPure_iff (e : SimplicialEquiv K L) (n : ℕ) : L.IsPure n ↔ K.IsPure n := by
  classical
  have hmap : L = K.map e := SetLike.ext fun τ ↦ by
    rw [mem_map_iff]
    refine ⟨fun hτ ↦ ⟨τ.image e.symm, (e.image_mem_iff _).mp ?_, by ext y; simp⟩,
      fun ⟨σ, hσ, h⟩ ↦ h ▸ (e.image_mem_iff σ).mpr hσ⟩
    have hid : (τ.image e.symm).image e = τ := by ext y; simp
    rwa [hid]
  rw [hmap]; exact isPure_map_iff e (EquivLike.injective e)

theorem ne_bot_iff (e : SimplicialEquiv K L) : L ≠ ⊥ ↔ K ≠ ⊥ := by
  rw [← vertices_nonempty_iff, ← vertices_nonempty_iff, e.vertices_eq_image, Set.image_nonempty]

theorem ncard_oneSkeleton_neighbors_eq (e : SimplicialEquiv K L) (v : ι) :
    ({w : κ | L.oneSkeleton.Adj (e v) w}).ncard = ({w : ι | K.oneSkeleton.Adj v w}).ncard := by
  have himg : {w : κ | L.oneSkeleton.Adj (e v) w} = e.toEquiv '' {w : ι | K.oneSkeleton.Adj v w} :=
    set_eq_image_equiv e.toEquiv fun x ↦ e.oneSkeleton_adj_iff v x
  rw [himg, Set.ncard_image_of_injective _ e.toEquiv.injective]

private theorem forall_vertices_reachable_iff (e : SimplicialEquiv K L) :
    (∀ u ∈ L.vertices, ∀ v ∈ L.vertices, L.oneSkeleton.Reachable u v) ↔
      (∀ u ∈ K.vertices, ∀ v ∈ K.vertices, K.oneSkeleton.Reachable u v) :=
  ⟨fun h u hu v hv ↦ (e.oneSkeleton_reachable_iff u v).mp
      (h (e u) ((e.mem_vertices_iff u).mpr hu) (e v) ((e.mem_vertices_iff v).mpr hv)),
   fun h u hu v hv ↦ by
      simpa using (e.oneSkeleton_reachable_iff (e.symm u) (e.symm v)).mpr
        (h _ ((e.mem_vertices_iff _).mp (by simpa using hu))
          _ ((e.mem_vertices_iff _).mp (by simpa using hv)))⟩

private theorem forall_vertices_deg_iff (e : SimplicialEquiv K L) (P : ℕ → Prop) :
    (∀ v ∈ L.vertices, P ({w : κ | L.oneSkeleton.Adj v w}).ncard) ↔
      (∀ v ∈ K.vertices, P ({w : ι | K.oneSkeleton.Adj v w}).ncard) :=
  ⟨fun h v hv ↦ e.ncard_oneSkeleton_neighbors_eq v ▸ h (e v) ((e.mem_vertices_iff v).mpr hv),
   fun h y hy ↦ by
      have hd := h (e.symm y) ((e.mem_vertices_iff _).mp (by simpa using hy))
      rwa [← e.ncard_oneSkeleton_neighbors_eq (e.symm y), e.apply_symm_apply] at hd⟩

/-- A simplicial equivalence preserves and reflects `IsLinkCycle`. -/
theorem isLinkCycle_iff (e : SimplicialEquiv K L) : L.IsLinkCycle ↔ K.IsLinkCycle := by
  rw [PreAbstractSimplicialComplex.isLinkCycle_iff, PreAbstractSimplicialComplex.isLinkCycle_iff,
    e.isFinite_iff, e.isPure_iff 1, e.ne_bot_iff, e.forall_vertices_reachable_iff,
    e.forall_vertices_deg_iff (· = 2)]

/-- A simplicial equivalence preserves and reflects `IsLinkPath`. -/
theorem isLinkPath_iff (e : SimplicialEquiv K L) : L.IsLinkPath ↔ K.IsLinkPath := by
  have himg : {v ∈ L.vertices | ({w : κ | L.oneSkeleton.Adj v w}).ncard = 1} =
      e.toEquiv '' {v ∈ K.vertices | ({w : ι | K.oneSkeleton.Adj v w}).ncard = 1} :=
    set_eq_image_equiv e.toEquiv fun x ↦ by
      change e x ∈ L.vertices ∧ ({w | L.oneSkeleton.Adj (e x) w}).ncard = 1 ↔
        x ∈ K.vertices ∧ ({w | K.oneSkeleton.Adj x w}).ncard = 1
      rw [e.mem_vertices_iff, e.ncard_oneSkeleton_neighbors_eq]
  rw [PreAbstractSimplicialComplex.isLinkPath_iff, PreAbstractSimplicialComplex.isLinkPath_iff,
    e.isFinite_iff, e.isPure_iff 1, e.ne_bot_iff, e.forall_vertices_reachable_iff,
    e.forall_vertices_deg_iff (fun d ↦ d = 1 ∨ d = 2), himg,
    Set.ncard_image_of_injective _ e.toEquiv.injective]

/-- A simplicial equivalence preserves every `k`-dimensional face count. -/
theorem faceCount_eq (e : SimplicialEquiv K L) (k : ℕ) : L.faceCount k = K.faceCount k := by
  have himg : {τ : Finset κ | τ ∈ L ∧ τ.card = k + 1} =
      finsetEquiv e.toEquiv '' {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1} :=
    set_eq_image_equiv (finsetEquiv e.toEquiv) fun σ ↦ by
      change σ.map e.toEquiv.toEmbedding ∈ L ∧ (σ.map e.toEquiv.toEmbedding).card = k + 1 ↔
        σ ∈ K ∧ σ.card = k + 1
      rw [e.map_mem_iff, Finset.card_map]
  rw [faceCount_def, faceCount_def, himg,
    Set.ncard_image_of_injective _ (finsetEquiv e.toEquiv).injective]

/-- A simplicial equivalence preserves the combinatorial Euler characteristic. -/
theorem eulerChar_eq (e : SimplicialEquiv K L) : L.eulerChar = K.eulerChar := by
  let eFace : TauCeti.SetLike.Face K ≃ TauCeti.SetLike.Face L :=
    { toFun := fun σ ↦ ⟨finsetEquiv e.toEquiv σ.1, (e.map_mem_iff σ.1).mpr σ.2⟩
      invFun := fun τ ↦ ⟨(finsetEquiv e.toEquiv).symm τ.1, (e.symm.map_mem_iff τ.1).mpr τ.2⟩
      left_inv := fun σ ↦ Subtype.ext ((finsetEquiv e.toEquiv).symm_apply_apply σ.1)
      right_inv := fun τ ↦ Subtype.ext ((finsetEquiv e.toEquiv).apply_symm_apply τ.1) }
  rw [eulerChar_def, eulerChar_def, ← finsum_comp_equiv eFace]
  exact finsum_congr fun σ ↦ by simp [eFace, finsetEquiv]

theorem isBoundaryRidge_iff (e : SimplicialEquiv K L) (d : ℕ) (ρ : Finset ι) :
    L.IsBoundaryRidge d (ρ.map e.toEquiv.toEmbedding) ↔ K.IsBoundaryRidge d ρ := by
  have himg : L.incidentFacets d (ρ.map e.toEquiv.toEmbedding) =
      finsetEquiv e.toEquiv '' K.incidentFacets d ρ :=
    set_eq_image_equiv (finsetEquiv e.toEquiv) fun σ ↦ by
      change σ.map e.toEquiv.toEmbedding ∈ L.incidentFacets d (ρ.map e.toEquiv.toEmbedding) ↔ _
      simp only [mem_incidentFacets_iff, e.map_mem_iff, Finset.map_subset_map, Finset.card_map]
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isBoundaryRidge_iff, isRidge_iff, isRidge_iff, e.map_mem_iff,
    Finset.card_map, himg, (finsetEquiv e.toEquiv).injective.injOn.encard_image]

/-- A simplicial equivalence restricts to a simplicial equivalence on $d$-dimensional boundaries. -/
def pseudomanifoldBoundaryEquiv (e : SimplicialEquiv K L) (d : ℕ) :
    SimplicialEquiv (K.pseudomanifoldBoundary d) (L.pseudomanifoldBoundary d) where
  toEquiv := e.toEquiv
  map_mem_iff' τ := by
    rw [mem_pseudomanifoldBoundary_iff, mem_pseudomanifoldBoundary_iff, Finset.map_nonempty]
    refine and_congr_right fun _ ↦ ⟨fun ⟨ρ', hρ', hsub⟩ ↦ ?_, fun ⟨ρ, hρ, hsub⟩ ↦
      ⟨ρ.map e.toEquiv.toEmbedding, (e.isBoundaryRidge_iff d ρ).mpr hρ,
        Finset.map_subset_map.mpr hsub⟩⟩
    have heq := (finsetEquiv e.toEquiv).apply_symm_apply ρ'
    refine ⟨(finsetEquiv e.toEquiv).symm ρ', (e.isBoundaryRidge_iff d _).mp (by
      change L.IsBoundaryRidge d (finsetEquiv e.toEquiv ((finsetEquiv e.toEquiv).symm ρ'))
      rwa [heq]), Finset.map_subset_map.mp (heq.symm ▸ hsub)⟩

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

theorem vertexLink_def (K : AbstractSimplicialComplex ι) (v : ι) :
    (K.vertexLink v).faces =
      {ρ : Finset ι | ρ.Nonempty ∧ v ∉ ρ ∧ ∃ σ ∈ K, (σ : Set ι) = insert v (ρ : Set ι)} := by rfl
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

/-- Over `[DecidableEq ι]`, `K.vertexLink v` coincides with `PreAbstractSimplicialComplex.link`. -/
theorem vertexLink_eq_link [DecidableEq ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    K.vertexLink v = PreAbstractSimplicialComplex.link K.toPreAbstractSimplicialComplex {v} :=
  SetLike.ext fun _ ↦ by
    rw [mem_vertexLink_iff, PreAbstractSimplicialComplex.mem_link_nonempty,
      Finset.disjoint_singleton_right, Finset.union_singleton, mem_toPreAbstractSimplicialComplex]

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

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma exists_third_of_card_three [DecidableEq ι] {a b : ι} {σ : Finset ι}
    (hab : a ≠ b) (hsub : ({a, b} : Finset ι) ⊆ σ) (hcard : σ.card = 3) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ ({a, b, c} : Finset ι) = σ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab] : (σ \ {a, b}).card = 1)
  obtain ⟨hcσ, hcnot⟩ := Finset.mem_sdiff.mp (hc.symm ▸ Finset.mem_singleton_self c)
  have hca : c ≠ a := fun h ↦ hcnot (by simp [h])
  have hcb : c ≠ b := fun h ↦ hcnot (by simp [h])
  refine ⟨c, hca, hcb, Finset.eq_of_subset_of_card_le ?_
    (by rw [hcard, card_triple hab hca.symm hcb.symm])⟩
  rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
  exact ⟨hsub.1, hsub.2, hcσ⟩

/-- For an edge `{v, u}`, `oneSkeleton`-neighbors of `u` in `K.vertexLink v` have the same
`encard` as `incidentFacets 2 {v, u}`. -/
theorem encard_neighbors_vertexLink_eq_incidentFacets [DecidableEq ι] {v u : ι} (hvu : v ≠ u) :
    ({w : ι | (K.vertexLink v).oneSkeleton.Adj u w}).encard =
      (K.toPreAbstractSimplicialComplex.incidentFacets 2 {v, u}).encard := by
  have himg : K.toPreAbstractSimplicialComplex.incidentFacets 2 {v, u} =
      (fun w : ι ↦ ({v, u, w} : Finset ι)) '' {w : ι | (K.vertexLink v).oneSkeleton.Adj u w} := by
    ext σ
    rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff, mem_toPreAbstractSimplicialComplex]
    refine ⟨fun ⟨hσ, hsub, hcard⟩ ↦ ?_, fun ⟨w, hw, h⟩ ↦ h ▸ ?_⟩
    · obtain ⟨w, hwv, hwu, hσeq⟩ := exists_third_of_card_three hvu hsub hcard
      exact ⟨w, oneSkeleton_vertexLink_adj_iff.mpr ⟨hwu.symm, hvu, hwv.symm, hσeq ▸ hσ⟩, hσeq⟩
    · obtain ⟨huw, -, hvw, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hw
      exact ⟨hmem, by simp [Finset.insert_subset_iff], card_triple hvu hvw huw⟩
  have hinj : Set.InjOn (fun w : ι ↦ ({v, u, w} : Finset ι))
      {w : ι | (K.vertexLink v).oneSkeleton.Adj u w} := fun w₁ hw₁ w₂ _ heq ↦ by
    obtain ⟨huw₁, -, hvw₁, -⟩ := oneSkeleton_vertexLink_adj_iff.mp hw₁
    have hmem : w₁ ∈ ({v, u, w₂} : Finset ι) := by
      have h1 : w₁ ∈ ({v, u, w₁} : Finset ι) := by simp
      change ({v, u, w₁} : Finset ι) = {v, u, w₂} at heq; rwa [heq] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | h <;> [exact absurd rfl hvw₁; exact absurd rfl huw₁; exact h]
  rw [himg, hinj.encard_image]

theorem ncard_neighbors_vertexLink_eq_incidentFacets [DecidableEq ι] {v u : ι} (hvu : v ≠ u) :
    ({w : ι | (K.vertexLink v).oneSkeleton.Adj u w}).ncard =
      (K.toPreAbstractSimplicialComplex.incidentFacets 2 {v, u}).ncard := by
  simpa only [Set.ncard_def] using
    congrArg ENat.toNat (encard_neighbors_vertexLink_eq_incidentFacets (K := K) hvu)

/-- A simplicial equivalence restricts to a simplicial equivalence between vertex links. -/
def vertexLinkEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (v : ι) : (K.vertexLink v).SimplicialEquiv (L.vertexLink (e v)) where
  toEquiv := e.toEquiv
  map_mem_iff' ρ := by
    classical
    rw [mem_vertexLink_iff, mem_vertexLink_iff, Finset.map_nonempty]
    have hsymm : e.toEquiv.symm (e v) = v := e.toEquiv.symm_apply_apply v
    have hnot : e v ∉ ρ.map e.toEquiv.toEmbedding ↔ v ∉ ρ := by simp [hsymm]
    have hins : insert (e v) (ρ.map e.toEquiv.toEmbedding) =
        (insert v ρ).map e.toEquiv.toEmbedding := by ext y; simp
    rw [hnot, hins]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ e.map_mem_iff (insert v ρ)

end VertexLink

section SurfaceTriangulation

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- A vertex `v` of `K` is an interior vertex when its vertex link is a link cycle. -/
def IsInteriorVertex (K : AbstractSimplicialComplex ι) (v : ι) : Prop :=
  (K.vertexLink v).IsLinkCycle
theorem isInteriorVertex_def (K : AbstractSimplicialComplex ι) (v : ι) :
    K.IsInteriorVertex v ↔ (K.vertexLink v).IsLinkCycle := by rfl
@[simp, grind =]
theorem isInteriorVertex_iff {v : ι} : K.IsInteriorVertex v ↔ (K.vertexLink v).IsLinkCycle := by rfl

/-- A vertex `v` of `K` is a boundary vertex when its vertex link is a link path. -/
def IsBoundaryVertex (K : AbstractSimplicialComplex ι) (v : ι) : Prop :=
  (K.vertexLink v).IsLinkPath
theorem isBoundaryVertex_def (K : AbstractSimplicialComplex ι) (v : ι) :
    K.IsBoundaryVertex v ↔ (K.vertexLink v).IsLinkPath := by rfl
@[simp, grind =]
theorem isBoundaryVertex_iff {v : ι} : K.IsBoundaryVertex v ↔ (K.vertexLink v).IsLinkPath := by rfl

theorem IsInteriorVertex.not_isBoundaryVertex {v : ι} (h : K.IsInteriorVertex v) :
    ¬ K.IsBoundaryVertex v := fun hb ↦
  PreAbstractSimplicialComplex.not_isLinkCycle_and_isLinkPath (K.vertexLink v) ⟨h, hb⟩

theorem IsBoundaryVertex.not_isInteriorVertex {v : ι} (h : K.IsBoundaryVertex v) :
    ¬ K.IsInteriorVertex v := fun hi ↦
  PreAbstractSimplicialComplex.not_isLinkCycle_and_isLinkPath (K.vertexLink v) ⟨hi, h⟩

/-- An abstract simplicial complex `K` on `ι` is a surface triangulation if `ι` is finite,
`K.oneSkeleton` is connected, and every vertex link is either a link cycle or a link path. -/
def IsSurfaceTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  Finite ι ∧ K.oneSkeleton.Connected ∧
    ∀ v : ι, (K.vertexLink v).IsLinkCycle ∨ (K.vertexLink v).IsLinkPath
theorem isSurfaceTriangulation_def (K : AbstractSimplicialComplex ι) :
    K.IsSurfaceTriangulation ↔ Finite ι ∧ K.oneSkeleton.Connected ∧
      ∀ v : ι, (K.vertexLink v).IsLinkCycle ∨ (K.vertexLink v).IsLinkPath := by rfl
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

theorem isSurfaceTriangulation_iff_isConnected [DecidableEq ι] :
    K.IsSurfaceTriangulation ↔
      Finite ι ∧ Nonempty ι ∧ K.toPreAbstractSimplicialComplex.IsConnected ∧
        ∀ v : ι, (K.vertexLink v).IsLinkCycle ∨ (K.vertexLink v).IsLinkPath := by
  rw [isSurfaceTriangulation_iff, oneSkeleton_connected_iff_isConnected, and_assoc]

/-- A closed surface triangulation is a surface triangulation in which every vertex is interior. -/
def IsClosedSurfaceTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsSurfaceTriangulation ∧ ∀ v : ι, K.IsInteriorVertex v
theorem isClosedSurfaceTriangulation_def (K : AbstractSimplicialComplex ι) :
    K.IsClosedSurfaceTriangulation ↔ K.IsSurfaceTriangulation ∧ ∀ v : ι, K.IsInteriorVertex v := by
  rfl
@[simp, grind =]
theorem isClosedSurfaceTriangulation_iff :
    K.IsClosedSurfaceTriangulation ↔ K.IsSurfaceTriangulation ∧ ∀ v : ι, K.IsInteriorVertex v := by
  rfl

/-- A once-punctured surface triangulation is a surface triangulation whose $2$-dimensional
pseudomanifold boundary is a single link cycle. -/
def IsOncePuncturedSurfaceTriangulation (K : AbstractSimplicialComplex ι) : Prop :=
  K.IsSurfaceTriangulation ∧ (K.pseudomanifoldBoundary 2).IsLinkCycle
theorem isOncePuncturedSurfaceTriangulation_def (K : AbstractSimplicialComplex ι) :
    K.IsOncePuncturedSurfaceTriangulation ↔
      K.IsSurfaceTriangulation ∧ (K.pseudomanifoldBoundary 2).IsLinkCycle := by rfl
@[simp, grind =]
theorem isOncePuncturedSurfaceTriangulation_iff :
    K.IsOncePuncturedSurfaceTriangulation ↔
      K.IsSurfaceTriangulation ∧ (K.pseudomanifoldBoundary 2).IsLinkCycle := by rfl

theorem IsSurfaceTriangulation.finite (h : K.IsSurfaceTriangulation) : Finite ι := h.1
theorem IsSurfaceTriangulation.nonempty (h : K.IsSurfaceTriangulation) : Nonempty ι :=
  h.2.1.nonempty
theorem IsSurfaceTriangulation.finite_faces (h : K.IsSurfaceTriangulation) : K.faces.Finite := by
  have _ : Finite ι := h.1; exact Set.toFinite _
theorem IsSurfaceTriangulation.oneSkeleton_connected (h : K.IsSurfaceTriangulation) :
    K.oneSkeleton.Connected := h.2.1
theorem IsSurfaceTriangulation.isConnected [DecidableEq ι] (h : K.IsSurfaceTriangulation) :
    K.toPreAbstractSimplicialComplex.IsConnected :=
  (oneSkeleton_connected_iff_isConnected.mp h.2.1).2
theorem IsSurfaceTriangulation.vertexLink_isLinkCycle_or_isLinkPath
    (h : K.IsSurfaceTriangulation) (v : ι) :
    (K.vertexLink v).IsLinkCycle ∨ (K.vertexLink v).IsLinkPath := h.2.2 v

theorem IsClosedSurfaceTriangulation.isSurfaceTriangulation
    (h : K.IsClosedSurfaceTriangulation) : K.IsSurfaceTriangulation := h.1
theorem IsClosedSurfaceTriangulation.isInteriorVertex
    (h : K.IsClosedSurfaceTriangulation) (v : ι) : K.IsInteriorVertex v := h.2 v
theorem IsOncePuncturedSurfaceTriangulation.isSurfaceTriangulation
    (h : K.IsOncePuncturedSurfaceTriangulation) : K.IsSurfaceTriangulation := h.1
theorem IsOncePuncturedSurfaceTriangulation.pseudomanifoldBoundary_isLinkCycle
    (h : K.IsOncePuncturedSurfaceTriangulation) : (K.pseudomanifoldBoundary 2).IsLinkCycle := h.2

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

/-- Every surface triangulation is a weak $2$-pseudomanifold. -/
theorem IsSurfaceTriangulation.isWeakPseudomanifold_two (h : K.IsSurfaceTriangulation) :
    K.IsWeakPseudomanifold 2 := by
  classical
  refine isWeakPseudomanifold_iff.mpr
    (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr ⟨h.isPure_two, fun ρ hρ ↦ ?_⟩)
  obtain ⟨hρK, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  obtain ⟨v, u, hvu, rfl⟩ := Finset.card_eq_two.mp hρcard
  rw [← encard_neighbors_vertexLink_eq_incidentFacets hvu]
  have hu := mem_vertices_vertexLink_iff.mpr (oneSkeleton_adj.mpr ⟨hvu, hρK⟩)
  rcases h.2.2 v with hc | hp
  · rw [hc.encard_neighbors_eq_two hu]
  · rcases hp.encard_neighbors_eq_one_or_two hu with h1 | h2
    · exact h1.le.trans one_le_two
    · exact h2.le

/-- Every surface triangulation is a (strong) $2$-pseudomanifold. -/
theorem IsSurfaceTriangulation.isPseudomanifold_two (h : K.IsSurfaceTriangulation) :
    K.IsPseudomanifold 2 := by
  classical
  let Tri := {σ : Finset ι // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3}
  let R : Tri → Tri → Prop := fun τ₁ τ₂ ↦ PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.1 τ₂.1
  have hstep : ∀ (v u : ι) (τ₁ τ₂ : Tri), v ∈ τ₁.1 → v ∈ τ₂.1 → u ∈ τ₁.1 → u ∈ τ₂.1 → v ≠ u →
      Relation.ReflTransGen R τ₁ τ₂ := fun v u τ₁ τ₂ hv₁ hv₂ hu₁ hu₂ hvu ↦ by
    by_cases heq : τ₁ = τ₂
    · exact heq ▸ .refl
    · refine .single (PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mpr
        ⟨fun h' ↦ heq (Subtype.ext h'), ?_⟩)
      have hle2 : 2 ≤ (τ₁.1 ∩ τ₂.1).card := by
        simpa [Finset.card_pair hvu] using Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hv₁, hv₂⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hu₁, hu₂⟩)⟩)
      have hlt3 : (τ₁.1 ∩ τ₂.1).card < 3 := by
        by_contra hge
        have h1 := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_left (s₁ := τ₁.1) (s₂ := τ₂.1)) (by rw [τ₁.2.2]; omega)
        have h2 := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_right (s₁ := τ₁.1) (s₂ := τ₂.1)) (by rw [τ₂.2.2]; omega)
        exact heq (Subtype.ext (h1.symm.trans h2))
      omega
  have hsame : ∀ (v : ι) (τ₁ τ₂ : Tri), v ∈ τ₁.1 → v ∈ τ₂.1 → Relation.ReflTransGen R τ₁ τ₂ := by
    intro v τ₁ τ₂ hv₁ hv₂
    have hex : ∀ (τ : Tri), v ∈ τ.1 → ∃ u ∈ τ.1, u ≠ v ∧ u ∈ (K.vertexLink v).vertices := by
      intro τ hvτ
      obtain ⟨u, hu⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hvτ, τ.2.2]; omega : 0 < (τ.1.erase v).card)
      refine ⟨u, Finset.mem_of_mem_erase hu, Finset.ne_of_mem_erase hu,
        mem_vertices_vertexLink_iff.mpr (oneSkeleton_adj.mpr ⟨(Finset.ne_of_mem_erase hu).symm,
          (K.isRelLowerSet_faces τ.2.1).2 (Finset.insert_subset_iff.mpr
            ⟨hvτ, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hu)⟩)
            (Finset.insert_nonempty v {u})⟩)⟩
    obtain ⟨u₁, hu₁, _, hu₁_lk⟩ := hex τ₁ hv₁; obtain ⟨u₂, hu₂, hu₂v, hu₂_lk⟩ := hex τ₂ hv₂
    have hrt := (SimpleGraph.reachable_iff_reflTransGen u₁ u₂).mp
      ((h.2.2 v).elim (·.2.2.2.1 u₁ hu₁_lk u₂ hu₂_lk) (·.2.2.2.1 u₁ hu₁_lk u₂ hu₂_lk))
    suffices ∀ x, Relation.ReflTransGen (K.vertexLink v).oneSkeleton.Adj u₁ x →
        ∃ τ : Tri, v ∈ τ.1 ∧ x ∈ τ.1 ∧ Relation.ReflTransGen R τ₁ τ by
      obtain ⟨τ, hvτ, hu₂τ, hτ⟩ := this u₂ hrt
      exact hτ.trans (hstep v u₂ τ τ₂ hvτ hv₂ hu₂τ hu₂ hu₂v.symm)
    exact fun _ hx ↦ hx.rec ⟨τ₁, hv₁, hu₁, .refl⟩ fun _ hs ⟨τ, hvτ, haτ, hτ⟩ ↦ by
      obtain ⟨hab, hva, hvb, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hs
      let τ' : Tri := ⟨{v, _, _}, hmem, card_triple hva hvb hab⟩
      exact ⟨τ', by simp [τ'], by simp [τ'],
        hτ.trans (hstep v _ τ τ' hvτ (by simp [τ']) haτ (by simp [τ']) hva)⟩
  refine isPseudomanifold_iff.mpr (PreAbstractSimplicialComplex.isPseudomanifold_iff.mpr
    ⟨isWeakPseudomanifold_iff.mp h.isWeakPseudomanifold_two, fun σ₁ σ₂ ↦ ?_⟩)
  obtain ⟨u, hu⟩ := (K.isRelLowerSet_faces σ₁.2.1).1
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces σ₂.2.1).1
  have hrt := (SimpleGraph.reachable_iff_reflTransGen u v).mp (h.2.1.preconnected u v)
  induction hrt generalizing σ₂ with
  | refl => exact hsame u σ₁ σ₂ hu hv
  | @tail a b _ hs ih =>
    obtain ⟨τ, hτK, hsub, hcard⟩ := h.isPure_two.exists_coface (oneSkeleton_adj.mp hs).2
    let τm : Tri := ⟨τ, hτK, hcard⟩
    exact (ih τm (hsub (Finset.mem_insert_self a {b}))).trans
      (hsame b τm σ₂ (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hv)

/-- A surface triangulation is closed iff it is a closed weak $2$-pseudomanifold. -/
theorem isClosedSurfaceTriangulation_iff_isClosedWeakPseudomanifold :
    K.IsClosedSurfaceTriangulation ↔
      K.IsSurfaceTriangulation ∧ K.IsClosedWeakPseudomanifold 2 := by
  classical
  refine ⟨fun h ↦ ⟨h.1, isClosedWeakPseudomanifold_iff.mpr ⟨h.1.isWeakPseudomanifold_two, ?_⟩⟩,
    fun ⟨hsurf, hclosed⟩ ↦ ⟨hsurf, fun v ↦ (hsurf.2.2 v).resolve_right fun hp ↦ ?_⟩⟩
  · rw [← pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
    refine PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ ↦ ?_
    obtain ⟨hρridge, hρ1⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ
    obtain ⟨hρK, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρridge
    obtain ⟨v, u, hvu, rfl⟩ := Finset.card_eq_two.mp hρcard
    have h2 : (K.toPreAbstractSimplicialComplex.incidentFacets 2 {v, u}).encard = 2 := by
      rw [← encard_neighbors_vertexLink_eq_incidentFacets hvu]
      exact (h.2 v).encard_neighbors_eq_two
        (mem_vertices_vertexLink_iff.mpr (oneSkeleton_adj.mpr ⟨hvu, hρK⟩))
    exact absurd (hρ1.symm.trans h2) (by decide)
  · obtain ⟨u, hu, hdeg1⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hp.2.2.2.2.2]; decide)
    obtain ⟨hvu, hedge⟩ := oneSkeleton_adj.mp (mem_vertices_vertexLink_iff.mp hu)
    have hinc1 : (K.toPreAbstractSimplicialComplex.incidentFacets 2 {v, u}).encard = 1 := by
      rw [← encard_neighbors_vertexLink_eq_incidentFacets hvu,
        ← (PreAbstractSimplicialComplex.finite_oneSkeleton_neighborSet hp.1 u).cast_ncard_eq, hdeg1]
      rfl
    have hbot := (isClosedWeakPseudomanifold_iff.mp hclosed).2
    rw [← pseudomanifoldBoundary_toPreAbstractSimplicialComplex] at hbot
    exact PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot {v, u}
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr
        ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hedge, Finset.card_pair hvu⟩, hinc1⟩)

/-- A once-punctured surface triangulation is not closed. -/
theorem IsOncePuncturedSurfaceTriangulation.not_isClosedSurfaceTriangulation
    (h : K.IsOncePuncturedSurfaceTriangulation) : ¬ K.IsClosedSurfaceTriangulation := fun hc ↦
  h.2.2.2.1 (isClosedWeakPseudomanifold_iff.mp
    (isClosedSurfaceTriangulation_iff_isClosedWeakPseudomanifold.mp hc).2).2

/-- For any abstract simplicial complex, `K.faceCount 0 = Nat.card ι`. -/
theorem faceCount_zero_eq_natCard (K : AbstractSimplicialComplex ι) :
    K.faceCount 0 = Nat.card ι := by
  have himg : {σ : Finset ι | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 1} =
      (fun v : ι ↦ ({v} : Finset ι)) '' Set.univ := Set.ext fun σ ↦
    ⟨fun ⟨_, hc⟩ ↦ by obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc; exact ⟨v, trivial, rfl⟩,
      fun ⟨v, _, h⟩ ↦ h ▸ ⟨K.singleton_mem v, Finset.card_singleton v⟩⟩
  rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, himg,
    Set.ncard_image_of_injective _ Finset.singleton_injective, Set.ncard_univ]

private lemma link_card_add_one_le_natCard [Finite ι] (K : AbstractSimplicialComplex ι) (v : ι) :
    (K.vertexLink v).vertices.ncard + 1 ≤ Nat.card ι := by
  have hle := Set.ncard_le_ncard
    (Set.subset_univ (insert v (K.vertexLink v).vertices)) (Set.toFinite _)
  rwa [Set.ncard_insert_of_notMem (fun hm ↦
    K.oneSkeleton.loopless.irrefl v (mem_vertices_vertexLink_iff.mp hm)) (Set.toFinite _),
    Set.ncard_univ] at hle

/-- Every surface triangulation has at least three vertices. -/
theorem IsSurfaceTriangulation.three_le_natCard (h : K.IsSurfaceTriangulation) :
    3 ≤ Nat.card ι := by
  have _ : Finite ι := h.1; obtain ⟨v⟩ := h.2.1.nonempty
  have := (h.2.2 v).elim (fun hc ↦ le_trans (by omega) hc.three_le_ncard_vertices)
    (·.two_le_ncard_vertices)
  have := link_card_add_one_le_natCard K v; omega

/-- Every closed surface triangulation has at least four vertices. -/
theorem IsClosedSurfaceTriangulation.four_le_natCard (h : K.IsClosedSurfaceTriangulation) :
    4 ≤ Nat.card ι := by
  have _ : Finite ι := h.1.1; obtain ⟨v⟩ := h.1.2.1.nonempty
  have := (h.2 v).three_le_ncard_vertices; have := link_card_add_one_le_natCard K v; omega

/-- Edge--face handshaking identity for closed surface triangulations: $2 f_1(K) = 3 f_2(K)$. -/
theorem IsClosedSurfaceTriangulation.two_mul_faceCount_one_eq_three_mul_faceCount_two
    (h : K.IsClosedSurfaceTriangulation) : 2 * K.faceCount 1 = 3 * K.faceCount 2 := by
  classical
  have hfin : K.faces.Finite := h.1.finite_faces
  obtain ⟨hweak, hbot⟩ := isClosedWeakPseudomanifold_iff.mp
    (isClosedSurfaceTriangulation_iff_isClosedWeakPseudomanifold.mp h).2
  have hhand := PreAbstractSimplicialComplex.finsum_ncard_facetDoors_eq (d := 2) (by omega)
    (isWeakPseudomanifold_iff.mp hweak) hfin (fun _ ↦ True)
  have hlhs : (∑ᶠ σ : {σ : Finset ι // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3},
      Set.ncard (PreAbstractSimplicialComplex.facetDoors (fun _ ↦ True) 2 σ.1)) =
      3 * K.faceCount 2 := by
    have hconst : ∀ σ : {σ : Finset ι // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3},
        Set.ncard (PreAbstractSimplicialComplex.facetDoors (fun _ ↦ True) 2 σ.1) = 3 := fun σ ↦ by
      have heq : PreAbstractSimplicialComplex.facetDoors (fun _ ↦ True) 2 σ.1 =
          ↑(σ.1.powersetCard 2) := by ext ρ; simp [Finset.mem_powersetCard]
      rw [heq, Set.ncard_coe_finset, Finset.card_powersetCard, σ.2.2]; decide
    have hSfin : {σ : Finset ι | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3}.Finite :=
      hfin.subset fun _ hs ↦ hs.1
    have _ : Finite {σ : Finset ι // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3} := hSfin
    let _ := Fintype.ofFinite {σ : Finset ι // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 3}
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun σ _ ↦ hconst σ, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm, faceCount_def,
      PreAbstractSimplicialComplex.faceCount_def, Set.ncard_ofPred, Nat.card_eq_fintype_card]
  rw [← pseudomanifoldBoundary_toPreAbstractSimplicialComplex] at hbot
  have hbdry0 : {ρ : Finset ι | K.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 ρ ∧ True} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ρ ⟨hρ, _⟩ ↦
      PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot ρ hρ
  have hint : {ρ : Finset ι | K.toPreAbstractSimplicialComplex.IsInteriorRidge 2 ρ ∧ True} =
      {ρ : Finset ι | ρ ∈ K.toPreAbstractSimplicialComplex ∧ ρ.card = 2} := by
    ext ρ; simp only [Set.mem_ofPred_eq, and_true]
    rw [(isWeakPseudomanifold_iff.mp hweak).isInteriorRidge_iff_not_isBoundaryRidge,
      PreAbstractSimplicialComplex.isRidge_iff]
    exact ⟨And.left, fun h1 ↦ ⟨h1,
      PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbot ρ⟩⟩
  rw [hlhs, hbdry0, Set.ncard_empty, add_zero, hint, ← PreAbstractSimplicialComplex.faceCount_def,
    toPreAbstractSimplicialComplex_faceCount] at hhand
  exact hhand.symm

/-- Euler-characteristic expansion of a surface triangulation: $\chi = f_0 - f_1 + f_2$. -/
theorem IsSurfaceTriangulation.eulerChar_eq (h : K.IsSurfaceTriangulation) :
    K.eulerChar = (K.faceCount 0 : ℤ) - (K.faceCount 1 : ℤ) + (K.faceCount 2 : ℤ) := by
  rw [eulerChar_eq_sum_faceCount h.finite_faces (fun σ hσ ↦ h.isPure_two.card_le hσ),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring

/-- Edge count identity for closed surface triangulations: $f_1(K) = 3 f_0(K) - 3 \chi(K)$. -/
theorem IsClosedSurfaceTriangulation.faceCount_one_eq (h : K.IsClosedSurfaceTriangulation) :
    (K.faceCount 1 : ℤ) = 3 * (K.faceCount 0 : ℤ) - 3 * K.eulerChar := by
  have := h.two_mul_faceCount_one_eq_three_mul_faceCount_two; have := h.1.eulerChar_eq; omega

/-- Triangle count identity for closed surface triangulations: $f_2(K) = 2 f_0(K) - 2 \chi(K)$. -/
theorem IsClosedSurfaceTriangulation.faceCount_two_eq (h : K.IsClosedSurfaceTriangulation) :
    (K.faceCount 2 : ℤ) = 2 * (K.faceCount 0 : ℤ) - 2 * K.eulerChar := by
  have := h.two_mul_faceCount_one_eq_three_mul_faceCount_two; have := h.1.eulerChar_eq; omega

/-- Any closed surface triangulation with $\chi(K) \le 1$ has at least $6$ vertices. -/
theorem IsClosedSurfaceTriangulation.six_le_natCard_of_eulerChar_le_one
    (h : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar ≤ 1) : 6 ≤ Nat.card ι := by
  classical
  have _ : Finite ι := h.1.1; let _ := Fintype.ofFinite ι
  have h4 : 4 ≤ Nat.card ι := h.four_le_natCard
  have hf1_le : K.faceCount 1 ≤ (Nat.card ι).choose 2 := by
    rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
    have hsub : {σ : Finset ι | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = 2} ⊆
        ↑((Finset.univ : Finset ι).powersetCard 2) := fun σ hσ ↦
      Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ σ, hσ.2⟩)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at hle
  have h2choose : 2 * (Nat.card ι).choose 2 = Nat.card ι * (Nat.card ι - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (Nat.card ι)).two_dvd]
  have hf1_eq := h.faceCount_one_eq; rw [faceCount_zero_eq_natCard K] at hf1_eq
  have hcast : ((Nat.card ι * (Nat.card ι - 1) : ℕ) : ℤ) =
      (Nat.card ι : ℤ) * ((Nat.card ι : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Nat.card ι), Nat.cast_one]
  have : 2 * (3 * (Nat.card ι : ℤ) - 3) ≤ (Nat.card ι : ℤ) * ((Nat.card ι : ℤ) - 1) := by omega
  nlinarith

theorem oneSkeleton_adj_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (u v : ι) : L.oneSkeleton.Adj (e u) (e v) ↔ K.oneSkeleton.Adj u v := by
  rw [oneSkeleton_def, oneSkeleton_def]; exact e.oneSkeleton_adj_iff u v

theorem isInteriorVertex_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (v : ι) : L.IsInteriorVertex (e v) ↔ K.IsInteriorVertex v :=
  (vertexLinkEquiv e v).isLinkCycle_iff

theorem isBoundaryVertex_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (v : ι) : L.IsBoundaryVertex (e v) ↔ K.IsBoundaryVertex v :=
  (vertexLinkEquiv e v).isLinkPath_iff

theorem faceCount_eq_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (k : ℕ) : L.faceCount k = K.faceCount k := by
  rw [faceCount_def, faceCount_def]; exact e.faceCount_eq k

theorem eulerChar_eq_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.eulerChar = K.eulerChar := by
  rw [eulerChar_def, eulerChar_def]; exact e.eulerChar_eq

theorem isSurfaceTriangulation_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsSurfaceTriangulation ↔ K.IsSurfaceTriangulation := by
  have hfin : Finite κ ↔ Finite ι :=
    ⟨fun _ ↦ Finite.of_equiv κ e.toEquiv.symm, fun _ ↦ Finite.of_equiv ι e.toEquiv⟩
  have hconn : L.oneSkeleton.Connected ↔ K.oneSkeleton.Connected := by
    rw [oneSkeleton_def, oneSkeleton_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have _ : Nonempty ι := ⟨e.symm h.nonempty.some⟩
      exact ⟨fun u v ↦ (e.oneSkeleton_reachable_iff u v).mp (h.preconnected (e u) (e v))⟩
    · have _ : Nonempty κ := ⟨e h.nonempty.some⟩
      exact ⟨fun u v ↦ by
        simpa using (e.oneSkeleton_reachable_iff (e.symm u) (e.symm v)).mpr
          (h.preconnected (e.symm u) (e.symm v))⟩
  rw [isSurfaceTriangulation_iff, isSurfaceTriangulation_iff, hfin, hconn]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · have hlk := h (e v)
    rwa [(vertexLinkEquiv e v).isLinkCycle_iff, (vertexLinkEquiv e v).isLinkPath_iff] at hlk
  · have hlk := h (e.symm w)
    rw [← (vertexLinkEquiv e (e.symm w)).isLinkCycle_iff,
      ← (vertexLinkEquiv e (e.symm w)).isLinkPath_iff, e.apply_symm_apply] at hlk
    exact hlk

theorem isClosedSurfaceTriangulation_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsClosedSurfaceTriangulation ↔ K.IsClosedSurfaceTriangulation := by
  rw [isClosedSurfaceTriangulation_iff, isClosedSurfaceTriangulation_iff,
    isSurfaceTriangulation_iff_of_simplicialEquiv e]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ (vertexLinkEquiv e v).isLinkCycle_iff.mp (h (e v)),
    fun h w ↦ by
      have hlk := (vertexLinkEquiv e (e.symm w)).isLinkCycle_iff.mpr (h (e.symm w))
      rwa [e.apply_symm_apply] at hlk⟩

theorem isOncePuncturedSurfaceTriangulation_iff_of_simplicialEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    L.IsOncePuncturedSurfaceTriangulation ↔ K.IsOncePuncturedSurfaceTriangulation := by
  rw [isOncePuncturedSurfaceTriangulation_iff, isOncePuncturedSurfaceTriangulation_iff,
    isSurfaceTriangulation_iff_of_simplicialEquiv e,
    ← pseudomanifoldBoundary_toPreAbstractSimplicialComplex,
    ← pseudomanifoldBoundary_toPreAbstractSimplicialComplex,
    (e.pseudomanifoldBoundaryEquiv 2).isLinkCycle_iff]

end SurfaceTriangulation
end AbstractSimplicialComplex
