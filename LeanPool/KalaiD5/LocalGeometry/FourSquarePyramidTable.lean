/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FourSquarePyramidBases
public import LeanPool.KalaiD5.LocalGeometry.FourSquarePyramidFacets

/-!
# Four square pyramids on seven vertices: the facet table

Setting: `X` is a polytope of dimension `4` with seven vertices and exactly four facets of kind S
(five vertices and eight edges), and every facet has kind T (four vertices) or S. Write `V(F)` for
`extremePoints ℝ (F : Set E)` and `x ∼ y` for `IsEdge X x y`. The result
(`PolytopeSet.exists_fourSquarePyramid_bases`, Steps 0-2) labels the vertices
`σ = ![A, x₀, x₁, B, y₀, y₁, w]` (labels `0, …, 6`) with the two squares `C = {B, y₀, y₁, w}`,
`C' = {A, x₀, x₁, w}`, the four facets `C ⊔ {xᵢ}`, `C' ⊔ {yⱼ}`, the nonedges `w ≁ A`, `w ≁ B`,
`x₀ ≁ x₁`, `y₀ ≁ y₁` and the edges `B ∼ y₀`, `B ∼ y₁`. The public result is
`PolytopeSet.exists_fourSquarePyramidFacets_labelling`: with these labels, the vertex sets of the
facets of `X` are exactly the images of the members of `fourSquarePyramidFacets`.

* Every face has a label set: `V(G) = σ '' s` (`exists_extremePoints_eq_image`), and the label
  set determines the face (`face_eq_of_extremePoints_eq`, `PolytopeSet.eq_of_extremePoints_eq`).
* Step 3 (`isEdge_of_tetrahedron`, `mem_fourSquarePyramidFacets_of_card_eq_four`): the four
  vertices of a tetrahedron are pairwise adjacent (`isEdge_of_ncard_extremePoints_eq`, with
  `isEdge_face_iff`), so its label set avoids the four nonedges, and is `{A, B, xᵢ, yⱼ}`.
* The facets of kind S: the four facets of kind S have five vertices, so kind S by `hTS`; there are
  only four facets of kind S (`hS`), so these are all of them.
* Step 4 (`exists_facet_ne_of_edge`, `eq_of_mem_fourSquarePyramidFacets`): fix `i, j`. The edge
  `[B, yⱼ]` of the square `C` lies in exactly two `2`-faces of the `3`-polytope `Qᵢ = C ⊔ {xᵢ}`
  (`natCard_facets_ge_ridge` in `Qᵢ`): `C` and one more, `K`. The apex `xᵢ` lies in `K` (otherwise
  `V(K) ⊆ V(C)`, so `K ⊆ C` and `K = C` by rank, `Face.rank_strictMono`); this is the part of Step 0
  of the square-pyramid apex lemma (`exists_squarePyramid_base`) that is used, proved directly. `K`
  is a ridge
  of `X`, so it lies in a second facet `R ≠ Qᵢ` (`natCard_facets_ge_ridge` in `X`), with
  `B, xᵢ, yⱼ ∈ R`. On the labels, the only member of the table other than `Qᵢ` containing
  `B, xᵢ, yⱼ` is `{A, B, xᵢ, yⱼ}`.
* Step 5 (`fourSquarePyramidFacets_cases`): the table consists of the four facets of kind S and the
  four tetrahedra `{A, B, xᵢ, yⱼ}`, all of which occur.

The finite lemmas on labels are checked by `decide +kernel`. There is no
nonpyramidality hypothesis.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Finite lemmas on the labels `A, x₀, x₁, B, y₀, y₁, w = 0, …, 6` -/

/-- The label sets of the four facets of kind S of P1S1 are members of the table, with five
labels each. -/
private theorem squarePyramids_subset_fourSquarePyramidFacets :
    ∀ s ∈ ({{1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {0, 1, 2, 4, 6}, {0, 1, 2, 5, 6}} :
      Finset (Finset (Fin 7))), s ∈ fourSquarePyramidFacets ∧ s.card = 5 := by
  decide +kernel

/-- There are four label sets of facets of kind S. -/
private theorem card_squarePyramids :
    ({{1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {0, 1, 2, 4, 6}, {0, 1, 2, 5, 6}} :
      Finset (Finset (Fin 7))).card = 4 := by
  decide +kernel

/-- **Step 3** on the labels: a four-element label set containing none of the nonedges
`{w, A}`, `{w, B}`, `{x₀, x₁}`, `{y₀, y₁}` is `{A, B, xᵢ, yⱼ}`, a tetrahedron of the table. -/
private theorem mem_fourSquarePyramidFacets_of_card_eq_four : ∀ s : Finset (Fin 7), s.card = 4 →
    ¬ (6 ∈ s ∧ 0 ∈ s) → ¬ (6 ∈ s ∧ 3 ∈ s) → ¬ (1 ∈ s ∧ 2 ∈ s) → ¬ (4 ∈ s ∧ 5 ∈ s) →
    s ∈ fourSquarePyramidFacets := by
  decide +kernel

/-- **Step 4** on the labels: the only member of the table other than `{xᵢ, B, y₀, y₁, w}` that
contains `B`, `xᵢ` and `yⱼ` is `{A, B, xᵢ, yⱼ}`. -/
private theorem eq_of_mem_fourSquarePyramidFacets : ∀ a ∈ ({1, 2} : Finset (Fin 7)),
    ∀ b ∈ ({4, 5} : Finset (Fin 7)), ∀ s ∈ fourSquarePyramidFacets, 3 ∈ s → a ∈ s → b ∈ s →
      s ≠ insert a {3, 4, 5, 6} → s = {0, 3, a, b} := by
  decide +kernel

/-- **Step 5** on the labels: the table consists of the four facets of kind S of P1S1 and the
four tetrahedra `{A, B, xᵢ, yⱼ}`. -/
private theorem fourSquarePyramidFacets_cases : ∀ s ∈ fourSquarePyramidFacets,
    s ∈ ({{1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {0, 1, 2, 4, 6}, {0, 1, 2, 5, 6}} :
      Finset (Finset (Fin 7))) ∨
    ∃ a ∈ ({1, 2} : Finset (Fin 7)), ∃ b ∈ ({4, 5} : Finset (Fin 7)), s = {0, 3, a, b} := by
  decide +kernel

/-- The square pyramid `{xᵢ, B, y₀, y₁, w}` is one of the four facets of kind S of P1S1. -/
private theorem insert_mem_squarePyramids : ∀ a ∈ ({1, 2} : Finset (Fin 7)),
    insert a {3, 4, 5, 6} ∈ ({{1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {0, 1, 2, 4, 6}, {0, 1, 2, 5, 6}} :
      Finset (Finset (Fin 7))) := by
  decide +kernel

/-! ### Faces and labels -/

/-- The vertices of a face `G` of `X` are the vertices of `X` in `G`. -/
private theorem extremePoints_face_eq (G : Face X) :
    extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
  G.isFaceOf.extremePoints_eq

/-- A face of a polytope is determined by its vertex set (`PolytopeSet.eq_of_extremePoints_eq`). -/
private theorem face_eq_of_extremePoints_eq (hX : PolytopeSet X) {G H : Face X}
    (h : extremePoints ℝ (G : Set E) = extremePoints ℝ (H : Set E)) : G = H :=
  SetLike.coe_injective
    ((G.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq (H.isFaceOf.polytopeSet hX) h)

/-- If the vertices of `X` are labelled by `σ`, the vertex set of every face is the image of a
label set. -/
private theorem exists_extremePoints_eq_image {σ : Fin 7 → E}
    (hσr : range σ = extremePoints ℝ X) (G : Face X) :
    ∃ s : Finset (Fin 7), extremePoints ℝ (G : Set E) = σ '' ↑s := by
  classical
  refine ⟨Finset.univ.filter fun k ↦ σ k ∈ (G : Set E), ?_⟩
  ext z
  rw [extremePoints_face_eq]
  simp only [mem_inter_iff, Finset.coe_filter, Finset.mem_univ, true_and, mem_image,
    mem_ofPred_eq]
  constructor
  · rintro ⟨hzG, hzX⟩
    rw [← hσr] at hzX
    obtain ⟨k, rfl⟩ := hzX
    exact ⟨k, hzG, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨hk, hσr ▸ mem_range_self k⟩

/-- A labelled vertex lies in a face iff its label lies in the label set of the face. -/
private theorem mem_face_iff {σ : Fin 7 → E} (hσ : Function.Injective σ)
    (hσr : range σ = extremePoints ℝ X) {G : Face X} {s : Finset (Fin 7)}
    (hs : extremePoints ℝ (G : Set E) = σ '' ↑s) (k : Fin 7) : σ k ∈ (G : Set E) ↔ k ∈ s := by
  rw [← Finset.mem_coe, ← hσ.mem_set_image, ← hs]
  refine ⟨fun h ↦ ?_, fun h ↦ extremePoints_subset h⟩
  rw [extremePoints_face_eq]
  exact ⟨h, hσr ▸ mem_range_self k⟩

/-! ### Step 3: the vertices of a tetrahedron are pairwise adjacent -/

/-- **Step 3**: two distinct vertices of a facet `G` with four vertices (a tetrahedron, since
`f₀(G) = dim G + 1`) span an edge of `X` (`isEdge_of_ncard_extremePoints_eq`, and
`isEdge_face_iff`, F1). -/
private theorem isEdge_of_tetrahedron (hX : PolytopeSet X) {G : Face X} (hG : G.rank = 4)
    (h4 : (extremePoints ℝ (G : Set E)).ncard = 4) {x y : E}
    (hx : x ∈ extremePoints ℝ (G : Set E)) (hy : y ∈ extremePoints ℝ (G : Set E))
    (hxy : x ≠ y) : IsEdge X x y := by
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
    G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG
  exact (isEdge_face_iff G (extremePoints_subset hx) (extremePoints_subset hy)).1
    (isEdge_of_ncard_extremePoints_eq hGp (by rw [h4, h3]) hx hy hxy)

/-! ### Step 4: the second facet through a triangle of a square pyramid -/

/-- **Step 4**, the second facet through a triangle: let `Q` be a facet of `X` (of dimension `4`)
with `V(Q) = V(C) ⊔ {x}` over a face `C ≤ Q` of rank `3`, and let `[p, q]` be an edge of `X` with
`p, q ∈ V(C)`. The edge lies in exactly two `2`-faces of the `3`-polytope `Q`
(`natCard_facets_ge_ridge` in `Q`): `C` and one more, `K`. The apex `x` lies in `K`: otherwise
`V(K) ⊆ V(C)`, so `K ⊆ C` and `K = C` by rank (`Face.rank_strictMono`). `K` is a ridge of `X`, so
it lies in a second facet `R ≠ Q` (`natCard_facets_ge_ridge` in `X`), and `p, q, x ∈ R`. -/
private theorem exists_facet_ne_of_edge (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {Q C : Face X} (hQ : Q.rank = 4) (hC : C.rank = 3)
    (hCQ : C ≤ Q) {x p q : E} (hxC : x ∉ (C : Set E))
    (hQV : extremePoints ℝ (Q : Set E) = insert x (extremePoints ℝ (C : Set E)))
    (hp : p ∈ extremePoints ℝ (C : Set E)) (hq : q ∈ extremePoints ℝ (C : Set E))
    (hpq : IsEdge X p q) :
    ∃ R : Face X, R.rank = 4 ∧ R ≠ Q ∧ p ∈ (R : Set E) ∧ q ∈ (R : Set E) ∧ x ∈ (R : Set E) := by
  have hQp : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hX
  have hQ3 : finrank ℝ (vectorSpan ℝ (Q : Set E)) = 1 + 2 :=
    Q.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hQ
  have hpC : p ∈ (C : Set E) := extremePoints_subset hp
  have hqC : q ∈ (C : Set E) := extremePoints_subset hq
  -- the edge `[p, q]` and the polygon `C` as faces of `Q`
  obtain ⟨hpq', hseg⟩ := isEdge_iff_isFaceOf_segment.1
    ((isEdge_face_iff Q (hCQ hpC) (hCQ hqC)).2 hpq)
  let e : Face (Q : Set E) := ⟨segment ℝ p q, hseg⟩
  have he : e.rank = 1 + 1 := (Face.rank_eq_two_iff_of_coe_eq_segment e rfl).2 hpq'
  let CQ : Face (Q : Set E) := ⟨C, C.isFaceOf.of_subset Q.isFaceOf hCQ⟩
  have hCQ3 : CQ.rank = 1 + 2 := hC
  have heC : e ≤ CQ := C.isFaceOf.convex.segment_subset hpC hqC
  obtain ⟨⟨K, heK, hK⟩, hKC, -⟩ := (Nat.card_eq_two_iff' (⟨CQ, heC, hCQ3⟩ :
    {F : Face (Q : Set E) // e ≤ F ∧ F.rank = 1 + 2})).1 (hQp.natCard_facets_ge_ridge hQ3 e he)
  have hKC' : K ≠ CQ := fun h ↦ hKC (Subtype.ext h)
  -- the apex `x` lies in `K`
  have hxK : x ∈ (K : Set E) := by
    by_contra hxK
    have hsub : extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (C : Set E) := by
      intro z hz
      rw [extremePoints_face_eq K, hQV] at hz
      rcases hz.2 with rfl | hzC
      · exact absurd hz.1 hxK
      · exact hzC
    have hKle : K ≤ CQ := by
      change (K : Set E) ⊆ C
      have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hQp
      rw [← hKp.convexHull_extremePoints]
      exact convexHull_min (hsub.trans extremePoints_subset) C.isFaceOf.convex
    have := Face.rank_strictMono hQp (lt_of_le_of_ne hKle hKC')
    omega
  -- `K` is a ridge of `X` below `Q`; the second facet `R` through it
  have hK' : (Q.ofFace K).rank = 2 + 1 := hK
  have hKQ : Q.ofFace K ≤ Q := fun _ h ↦ K.isFaceOf.isExtreme.subset h
  obtain ⟨⟨R, hKR, hR⟩, hRQ, -⟩ := (Nat.card_eq_two_iff' (⟨Q, hKQ, hQ⟩ :
    {F : Face X // Q.ofFace K ≤ F ∧ F.rank = 2 + 2})).1
    (hX.natCard_facets_ge_ridge (k := 2) h4 (Q.ofFace K) hK')
  exact ⟨R, hR, fun h ↦ hRQ (Subtype.ext h), hKR (heK (left_mem_segment ℝ p q)),
    hKR (heK (right_mem_segment ℝ p q)), hKR hxK⟩

/-! ### The facet table -/

variable [FiniteDimensional ℝ E]

/-- **Four square pyramids on seven vertices: the facet table** (Steps 3-5 of the proof). Let `X`
be a polytope of dimension `4` with seven vertices, exactly
four facets of kind S (five vertices, eight edges) and every facet of kind T (four vertices) or S.
Then the vertices can be labelled `σ = ![A, x₀, x₁, B, y₀, y₁, w]` so that `C₁` with
`V(C₁) = {B, y₀, y₁, w}` and `C₂` with `V(C₂) = {A, x₀, x₁, w}` are squares of `X` (faces of rank
`3`), and the vertex sets of the facets of `X` are exactly the images under `σ` of the members of
`fourSquarePyramidFacets`: the four square pyramids `{B, y₀, y₁, w, xᵢ}`, `{A, x₀, x₁, w, yⱼ}` and
the four tetrahedra `{A, B, xᵢ, yⱼ}`.

There is no nonpyramidality hypothesis. -/
theorem exists_fourSquarePyramidFacets_labelling (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (hS : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 8} = 4)
    (hTS : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 8)) :
    ∃ σ : Fin 7 → E, Function.Injective σ ∧ Set.range σ = extremePoints ℝ X ∧
      (∃ C₁ C₂ : Face X, C₁.rank = 3 ∧ C₂.rank = 3 ∧
        extremePoints ℝ (C₁ : Set E) = σ '' ↑({3, 4, 5, 6} : Finset (Fin 7)) ∧
        extremePoints ℝ (C₂ : Set E) = σ '' ↑({0, 1, 2, 6} : Finset (Fin 7))) ∧
      ∀ S : Set E, (∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = S) ↔
        ∃ s ∈ fourSquarePyramidFacets, S = σ '' ↑s := by
  obtain ⟨σ, hσ, hσr, ⟨C₁, C₂, hC₁, hC₂, hC₁V, hC₂V⟩, hQ, n60, n63, n12, n45, e34, e35⟩ :=
    exists_fourSquarePyramid_bases hX h4 h7 hS hTS
  refine ⟨σ, hσ, hσr, ⟨C₁, C₂, hC₁, hC₂, hC₁V, hC₂V⟩, ?_⟩
  have hcard : ∀ s : Finset (Fin 7), (σ '' ↑s).ncard = s.card := fun s ↦ by
    rw [ncard_image_of_injective _ hσ, ncard_coe_finset]
  have himg : Function.Injective fun s : Finset (Fin 7) ↦ σ '' ↑s :=
    (Set.image_injective.2 hσ).comp Finset.coe_injective
  -- the facets of kind S are the four facets of P1S1
  set 𝒮 : Set (Face X) := {G | G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
    Nat.card {K : Face (G : Set E) // K.rank = 2} = 8}
  have h𝒮 : 𝒮.ncard = 4 := by rw [← Nat.card_coe_set_eq]; exact hS
  have h𝒮fin : 𝒮.Finite := by
    have := hX.finite_face
    exact toFinite _
  have hU : (fun s : Finset (Fin 7) ↦ σ '' ↑s) ''
      ↑({{1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {0, 1, 2, 4, 6}, {0, 1, 2, 5, 6}} :
        Finset (Finset (Fin 7))) =
      (fun G : Face X ↦ extremePoints ℝ (G : Set E)) '' 𝒮 := by
    have hinj : InjOn (fun G : Face X ↦ extremePoints ℝ (G : Set E)) 𝒮 :=
      fun G _ H _ h ↦ face_eq_of_extremePoints_eq hX h
    refine eq_of_subset_of_ncard_le ?_ ?_ (h𝒮fin.image _)
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨G, hG, hGV⟩ := hQ s hs
      have h5 : (extremePoints ℝ (G : Set E)).ncard = 5 := by
        rw [hGV, hcard]; exact (squarePyramids_subset_fourSquarePyramidFacets s hs).2
      exact ⟨G, ⟨hG, h5, ((hTS G hG).resolve_left (by omega)).2⟩, hGV⟩
    · rw [hinj.ncard_image, h𝒮, ncard_image_of_injective _ himg, ncard_coe_finset,
        card_squarePyramids]
  -- Step 3 and the facets of kind S: the label set of every facet is a member of the table
  have hfacet : ∀ G : Face X, G.rank = 4 → ∀ s : Finset (Fin 7),
      extremePoints ℝ (G : Set E) = σ '' ↑s → s ∈ fourSquarePyramidFacets := by
    intro G hG s hs
    rcases hTS G hG with hT | ⟨h5, h8⟩
    · have hT' : s.card = 4 := by rw [hs, hcard] at hT; exact hT
      have edge : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → IsEdge X (σ u) (σ v) := fun u hu v hv huv ↦
        isEdge_of_tetrahedron hX hG hT (by rw [hs]; exact mem_image_of_mem σ hu)
          (by rw [hs]; exact mem_image_of_mem σ hv) (hσ.ne huv)
      exact mem_fourSquarePyramidFacets_of_card_eq_four s hT'
        (fun h ↦ n60 (edge 6 h.1 0 h.2 (by decide)))
        (fun h ↦ n63 (edge 6 h.1 3 h.2 (by decide)))
        (fun h ↦ n12 (edge 1 h.1 2 h.2 (by decide)))
        (fun h ↦ n45 (edge 4 h.1 5 h.2 (by decide)))
    · obtain ⟨s', hs', hs'G⟩ : extremePoints ℝ (G : Set E) ∈
          (fun s : Finset (Fin 7) ↦ σ '' ↑s) ''
            ↑({{1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, {0, 1, 2, 4, 6}, {0, 1, 2, 5, 6}} :
              Finset (Finset (Fin 7))) := by
        rw [hU]; exact mem_image_of_mem _ ⟨hG, h5, h8⟩
      rw [himg (hs'G.trans hs)] at hs'
      exact (squarePyramids_subset_fourSquarePyramidFacets s hs').1
  -- Step 4: each tetrahedron `{A, B, xᵢ, yⱼ}` occurs
  have htet : ∀ a ∈ ({1, 2} : Finset (Fin 7)), ∀ b ∈ ({4, 5} : Finset (Fin 7)),
      ∃ R : Face X, R.rank = 4 ∧ extremePoints ℝ (R : Set E) = σ '' ↑({0, 3, a, b} :
        Finset (Fin 7)) := by
    intro a ha b hb
    obtain ⟨Q, hQ4, hQV⟩ := hQ _ (insert_mem_squarePyramids a ha)
    have hC₁p : PolytopeSet (C₁ : Set E) := C₁.isFaceOf.polytopeSet hX
    have hQV' : extremePoints ℝ (Q : Set E) = insert (σ a) (extremePoints ℝ (C₁ : Set E)) := by
      rw [hQV, hC₁V, Finset.coe_insert, image_insert_eq]
    have hC₁Q : C₁ ≤ Q := by
      change (C₁ : Set E) ⊆ Q
      rw [← hC₁p.convexHull_extremePoints]
      refine convexHull_min (fun z hz ↦ ?_) Q.isFaceOf.convex
      have hzQ : z ∈ extremePoints ℝ (Q : Set E) := by rw [hQV']; exact mem_insert_of_mem _ hz
      exact extremePoints_subset hzQ
    have haC : σ a ∉ (C₁ : Set E) := by
      rw [mem_face_iff hσ hσr hC₁V]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl <;> decide
    have h3C : σ 3 ∈ extremePoints ℝ (C₁ : Set E) := by
      rw [hC₁V]; exact mem_image_of_mem σ (by decide)
    have hbC : σ b ∈ extremePoints ℝ (C₁ : Set E) := by
      rw [hC₁V]
      refine mem_image_of_mem σ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> decide
    have e3b : IsEdge X (σ 3) (σ b) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      exacts [e34, e35]
    obtain ⟨R, hR4, hRQ, h3R, hbR, haR⟩ :=
      exists_facet_ne_of_edge hX h4 hQ4 hC₁ hC₁Q haC hQV' h3C hbC e3b
    obtain ⟨t, ht⟩ := exists_extremePoints_eq_image hσr R
    refine ⟨R, hR4, ?_⟩
    rw [ht, eq_of_mem_fourSquarePyramidFacets a ha b hb t (hfacet R hR4 t ht)
      ((mem_face_iff hσ hσr ht 3).1 h3R) ((mem_face_iff hσ hσr ht a).1 haR)
      ((mem_face_iff hσ hσr ht b).1 hbR) fun h ↦ hRQ (face_eq_of_extremePoints_eq hX ?_)]
    rw [ht, hQV, h]
  -- Step 5: the table
  intro S
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨s, hs⟩ := exists_extremePoints_eq_image hσr G
    exact ⟨s, hfacet G hG s hs, hs⟩
  · rintro ⟨s, hs, rfl⟩
    rcases fourSquarePyramidFacets_cases s hs with hS4 | ⟨a, ha, b, hb, rfl⟩
    · exact hQ s hS4
    · exact htet a ha b hb

end PolytopeSet

end KalaiD5
