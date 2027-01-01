/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Prism mates and exclusivity in a four-polytope with at most nine vertices

Write `Pr = simplexModel 2 ×ˢ simplexModel 1` and `f₀ C` for `(extremePoints ℝ (C : Set E)).ncard`
(shorthand of this text only).
* Prism helpers (Step 2): `CombEquiv.exists_prism_labelling_triangles` adds to the
  labelling of `CombEquiv.exists_prism_labelling` the triangle clause (a `2`-face with three
  vertices is a level `ι '' {a | a.2 = m}`), from `isEdge_of_ncard_extremePoints_eq` and a
  finite fact. `CombEquiv.prism_ncard_inter_triangle_square`: a triangle and a square of a prism
  share two vertices. `CombEquiv.prism_eq_of_isEdge_triangle`: a vertex off a triangle has one
  neighbour on it.
* `PolytopeSet.exists_square_eq_inter_of_prism` (a): two prisms `R ≠ K` of a four-polytope `X` with
  at most nine vertices meet in a square of `R` that is not capped. Step 1: `|V(R) ∩ V(K)| ≥ 3`,
  so `R ∩ K` is a `2`-face. Step 2: it is not a triangle: the apex of a capped square of `R`
  (`isEdge_of_diff_eq_singleton`) lies in `K` and has two neighbours on the triangle,
  against the helper. Step 3: `K` is the only facet other than `R` through the square
  (`natCard_facets_ge_ridge`), so the square is not capped.
* `PolytopeSet.natCard_prisms_add_natCard_capped_le` (b): `K ↦ R ∩ K` injects the other prisms into
  the three squares of `R` that are not capped. `PolytopeSet.eq_of_prism_of_capped`: if all three
  squares are capped, `R` is the only prism.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Finite facts about the labels of a prism -/

section Finite


/-- Three pairwise adjacent labels of the prism lie on one level. -/
private theorem prism_level_of_card_three : ∀ S : Finset (Fin 3 × Fin 2), S.card = 3 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)) →
    ∃ m : Fin 2, ∀ a, a ∈ S ↔ a.2 = m := by
  decide

/-- A label off a level has at most one neighbour on it. -/
private theorem prism_neighbour_unique : ∀ x y y' : Fin 3 × Fin 2, x.2 ≠ y.2 → y.2 = y'.2 →
    ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)) →
    ((x.1 = y'.1 ∧ x.2 ≠ y'.2) ∨ (x.1 ≠ y'.1 ∧ x.2 = y'.2)) → y = y' := by
  intro x y y' hxy hlevel hy hy'
  have hxy' : x.2 ≠ y'.2 := fun h ↦ hxy (h.trans hlevel.symm)
  have hfirst : x.1 = y.1 := hy.elim And.left fun h ↦ (hxy h.2).elim
  have hfirst' : x.1 = y'.1 := hy'.elim And.left fun h ↦ (hxy' h.2).elim
  exact Prod.ext (hfirst.symm.trans hfirst') hlevel

/-- A level meets the labels of a square in two labels. -/
private theorem prism_level_inter_square : ∀ (m : Fin 2) (i i' : Fin 3), i ≠ i' →
    {a : Fin 3 × Fin 2 | a.2 = m} ∩ {a | a.1 = i ∨ a.1 = i'} = {(i, m), (i', m)} := by
  intro m i i' _
  ext a
  simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.ext_iff]
  tauto

end Finite

/-! ### The helpers for a prism -/

section Prism

variable {K : Set E}

private theorem mem_extremePoints_face {P : Set E} {C : Face P} {w : E} :
    w ∈ extremePoints ℝ (C : Set E) ↔ w ∈ (C : Set E) ∧ w ∈ extremePoints ℝ P := by
  have := C.isFaceOf.extremePoints_eq
  change w ∈ extremePoints ℝ C.carrier ↔ _
  rw [this]
  rfl

/-- Part (b) with the triangle clause: besides the four clauses of
`CombEquiv.exists_prism_labelling`, a face of rank `3` with three vertices has the vertices
`ι '' {a | a.2 = m}` of a level (a base of the prism) for some `m`. Its three vertices span edges of
the polygon (`isEdge_of_ncard_extremePoints_eq`), hence of `K` (`isEdge_face_iff`), and three
pairwise adjacent labels lie on one level. -/
theorem CombEquiv.exists_prism_labelling_triangles (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) :
    ∃ ι : Fin 3 × Fin 2 → E, Function.Injective ι ∧ Set.range ι = extremePoints ℝ K ∧
      (∀ a b, IsEdge K (ι a) (ι b) ↔ (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)) ∧
      (∀ C : Face K, C.rank = 3 →
        ((extremePoints ℝ (C : Set E)).ncard = 4 ↔ ∃ i i' : Fin 3, i ≠ i' ∧
          extremePoints ℝ (C : Set E) = ι '' {a | a.1 = i ∨ a.1 = i'})) ∧
      ∀ C : Face K, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 3 →
        ∃ m : Fin 2, extremePoints ℝ (C : Set E) = ι '' {a | a.2 = m} := by
  obtain ⟨ι, hinj, hrange, hadj, hsq⟩ := CombEquiv.exists_prism_labelling hK hP
  refine ⟨ι, hinj, hrange, hadj, hsq, fun C hC hC3 ↦ ?_⟩
  have hCP : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hK
  have h2 : finrank ℝ (vectorSpan ℝ (C : Set E)) = 2 :=
    C.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hC
  have hsub : extremePoints ℝ (C : Set E) ⊆ Set.range ι := by
    rw [hrange]
    exact fun v hv ↦ (mem_extremePoints_face.1 hv).2
  have himg : ι '' (ι ⁻¹' extremePoints ℝ (C : Set E)) = extremePoints ℝ (C : Set E) :=
    Set.image_preimage_eq_of_subset hsub
  set S : Set (Fin 3 × Fin 2) := ι ⁻¹' extremePoints ℝ (C : Set E) with hS
  have hScard : S.ncard = 3 := by
    have := Set.ncard_image_of_injective S hinj
    rw [himg, hC3] at this
    exact this.symm
  have hSfin : S.Finite := Set.toFinite S
  have hadjS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2) := by
    intro a ha b hb hab
    rw [← hadj, ← isEdge_face_iff C (extremePoints_subset ha) (extremePoints_subset hb)]
    exact hCP.isEdge_of_ncard_extremePoints_eq (by omega) ha hb fun h ↦ hab (hinj h)
  obtain ⟨m, hm⟩ := prism_level_of_card_three hSfin.toFinset
    (by rw [← Set.ncard_eq_toFinset_card S hSfin]; exact hScard)
    (by simpa using hadjS)
  refine ⟨m, ?_⟩
  exact himg.symm.trans (congrArg (ι '' ·) (Set.ext fun a ↦ by simpa using hm a))

/-- A triangle (a `2`-face with three vertices) and a square (a `2`-face with four vertices) of a
prism share exactly two vertices: a level meets `ι ({i, i'} × {0, 1})` in `ι (i, m)`, `ι (i',
m)`. -/
theorem CombEquiv.prism_ncard_inter_triangle_square (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) {T Q : Face K} (hT : T.rank = 3)
    (hT3 : (extremePoints ℝ (T : Set E)).ncard = 3) (hQ : Q.rank = 3)
    (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) :
    (extremePoints ℝ (T : Set E) ∩ extremePoints ℝ (Q : Set E)).ncard = 2 := by
  obtain ⟨ι, hinj, -, -, hsq, htri⟩ := CombEquiv.exists_prism_labelling_triangles hK hP
  obtain ⟨m, hm⟩ := htri T hT hT3
  obtain ⟨i, i', hii, hQe⟩ := (hsq Q hQ).1 hQ4
  rw [hm, hQe, ← Set.image_inter hinj, prism_level_inter_square m i i' hii,
    Set.image_pair, Set.ncard_pair]
  intro h
  exact hii (Prod.ext_iff.1 (hinj h)).1

/-- **the vertex off a triangle**: a vertex `a` of a prism `K` off a
triangle `T` (a `2`-face with three vertices) has at most one neighbour among the vertices of `T`:
`ι (i, 1 - m)` is adjacent to `ι (i', m)` only for `i' = i`. -/
theorem CombEquiv.prism_eq_of_isEdge_triangle (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) {T : Face K} (hT : T.rank = 3)
    (hT3 : (extremePoints ℝ (T : Set E)).ncard = 3) {a b b' : E} (ha : a ∈ extremePoints ℝ K)
    (haT : a ∉ (T : Set E)) (hb : b ∈ extremePoints ℝ (T : Set E))
    (hb' : b' ∈ extremePoints ℝ (T : Set E)) (hab : IsEdge K a b) (hab' : IsEdge K a b') :
    b = b' := by
  obtain ⟨ι, -, hrange, hadj, -, htri⟩ := CombEquiv.exists_prism_labelling_triangles hK hP
  obtain ⟨m, hm⟩ := htri T hT hT3
  obtain ⟨x, rfl⟩ := hrange.symm.subset ha
  rw [hm] at hb hb'
  obtain ⟨y, hy, rfl⟩ := hb
  obtain ⟨y', hy', rfl⟩ := hb'
  have hy2 : y.2 = m := hy
  have hy'2 : y'.2 = m := hy'
  have hx : x.2 ≠ m := fun h ↦ haT (extremePoints_subset (by rw [hm]; exact ⟨x, h, rfl⟩))
  rw [hadj] at hab hab'
  rw [prism_neighbour_unique x y y' (by rw [hy2]; exact hx) (by rw [hy2, hy'2]) hab hab']

end Prism

/-! ### Two prisms in a four-polytope with at most nine vertices -/

section Mates

variable {X : Set E}

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-- A face `L ≤ R` of `X` is a face of `R`, with the same underlying set and rank. -/
private theorem exists_face_coe_eq (R L : Face X) (h : L ≤ R) :
    ∃ L' : Face (R : Set E), (L' : Set E) = L ∧ L'.rank = L.rank := by
  obtain ⟨L', hL'⟩ := Face.exists_ofFace_eq R L (SetLike.coe_subset_coe.2 h)
  have h' : (L' : Set E) = L := by rw [← hL']; rfl
  exact ⟨L', h', Face.rank_eq_of_coe_eq h'⟩

/-- The faces of a face `R` of `P` with a property `q` are the faces of `P` inside `R` with
`q` (the cnt in faces lemma (c), for a general property). -/
private theorem natCard_ofFace {P : Set E} (R : Face P) (q : Face P → Prop) :
    Nat.card {K : Face (R : Set E) // q (R.ofFace K)} =
      Nat.card {K : Face P // (K : Set E) ⊆ R ∧ q K} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun K ↦ ⟨R.ofFace K.val, K.val.isFaceOf.isExtreme.subset, K.property⟩) ⟨?_, ?_⟩)
  · exact fun K L h ↦ Subtype.ext (Face.ofFace_injective R (congrArg Subtype.val h))
  · rintro ⟨K, hK, hq⟩
    obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq R K hK
    exact ⟨⟨K', by rw [hK']; exact hq⟩, Subtype.ext hK'⟩

/-- A prism `R` of `X` has exactly three squares (the `2`-faces of `X` in `R` with four
vertices). -/
private theorem natCard_squares_eq_three (hX : PolytopeSet X) {R : Face X}
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1)) :
    Nat.card {Q : Face X // Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R} = 3 := by
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have e1 : Nat.card {Q : Face X // Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R} =
      Nat.card {K : Face X // (K : Set E) ⊆ R ∧
        (K.rank = 3 ∧ (extremePoints ℝ (K : Set E)).ncard = 4)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun K ↦
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨SetLike.coe_subset_coe.2 h3, h1, h2⟩,
        fun ⟨h3, h1, h2⟩ ↦ ⟨h1, h2, SetLike.coe_subset_coe.1 h3⟩⟩)
  rw [e1, ← natCard_ofFace R fun K ↦ K.rank = 3 ∧ (extremePoints ℝ (K : Set E)).ncard = 4]
  exact (CombEquiv.prism_faces hRpoly hRP).2.2.2.2.2.1

/-- A face of rank at most `2` has at most two vertices. -/
private theorem ncard_extremePoints_le_two (hX : PolytopeSet X) (L : Face X) (h : L.rank ≤ 2) :
    (extremePoints ℝ (L : Set E)).ncard ≤ 2 := by
  have : L.rank = 0 ∨ L.rank = 1 ∨ L.rank = 2 := by omega
  rcases this with h0 | h1 | h2
  · rw [(Face.rank_eq_zero_iff L).1 h0]
    simp
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hX L).1 h1
    rw [hv, extremePoints_singleton]
    simp
  · obtain ⟨v, -, w, -, -, hvw⟩ := (Face.rank_eq_two_iff hX L).1 h2
    rw [hvw, extremePoints_segment]
    exact (ncard_insert_le _ _).trans (by simp)

/-- A face `G` of rank `4` with `5` vertices over a face `B ≤ G` of rank `3` with `4` vertices has
exactly one vertex `p` outside `B`, and `p` is adjacent to every vertex of `B`
(the apex edges lemma (b) in the `3`-polytope `G`). -/
private theorem exists_apex (hX : PolytopeSet X) {G B : Face X}
    (hGk : (extremePoints ℝ (G : Set E)).ncard = 5)
    (hBk : (extremePoints ℝ (B : Set E)).ncard = 4) (hBG : B ≤ G) :
    ∃ p, extremePoints ℝ (G : Set E) \ (B : Set E) = {p} ∧
      ∀ b ∈ extremePoints ℝ (B : Set E), IsEdge X p b := by
  have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hBG' : (B : Set E) ⊆ G := SetLike.coe_subset_coe.2 hBG
  let B' : Face (G : Set E) := ⟨B, B.isFaceOf.of_subset G.isFaceOf hBG'⟩
  have hsub : extremePoints ℝ (B : Set E) ⊆ extremePoints ℝ (G : Set E) := fun v hv ↦
    mem_extremePoints_face.2 ⟨hBG' (mem_extremePoints_face.1 hv).1, (mem_extremePoints_face.1 hv).2⟩
  have hdiff : extremePoints ℝ (G : Set E) \ (B : Set E) =
      extremePoints ℝ (G : Set E) \ extremePoints ℝ (B : Set E) := by
    ext v
    refine ⟨fun h ↦ ⟨h.1, fun hv ↦ h.2 (mem_extremePoints_face.1 hv).1⟩,
      fun h ↦ ⟨h.1, fun hv ↦ h.2 (mem_extremePoints_face.2 ⟨hv, ?_⟩)⟩⟩
    exact (mem_extremePoints_face.1 h.1).2
  have hone : (extremePoints ℝ (G : Set E) \ (B : Set E)).ncard = 1 := by
    rw [hdiff, ncard_sdiff hsub (hGP.extremePoints_finite.subset hsub), hGk, hBk]
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hone
  have hpG : p ∈ (G : Set E) := by
    have : p ∈ extremePoints ℝ (G : Set E) \ (B : Set E) := by rw [hp]; rfl
    exact extremePoints_subset this.1
  refine ⟨p, hp, fun b hb ↦ ?_⟩
  exact (isEdge_face_iff G hpG (hBG' (extremePoints_subset hb))).1
    (PolytopeSet.isEdge_of_diff_eq_singleton hGP B' hp hb)

/-- Three facets of a four-polytope through a `2`-face `L` are two: if `K ≠ R` and `G ≠ R`
contain `L`, then `G = K` (`natCard_facets_ge_ridge`). -/
private theorem eq_of_facets (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {L R K G : Face X} (hL : L.rank = 3) (hLR : L ≤ R) (hLK : L ≤ K) (hLG : L ≤ G)
    (hR : R.rank = 4) (hK : K.rank = 4) (hG : G.rank = 4) (hKR : K ≠ R) (hGR : G ≠ R) :
    G = K := by
  have hcard := hX.natCard_facets_ge_ridge (k := 2) (by omega) L (by omega)
  obtain ⟨x, y, hxy, hset⟩ := Nat.card_eq_two_iff.1 hcard
  have hmem : ∀ z : {F : Face X // L ≤ F ∧ F.rank = 2 + 2}, z = x ∨ z = y := fun z ↦ by
    have hz : z ∈ ({x, y} : Set _) := by rw [hset]; trivial
    simpa using hz
  let r : {F : Face X // L ≤ F ∧ F.rank = 2 + 2} := ⟨R, hLR, by omega⟩
  let k : {F : Face X // L ≤ F ∧ F.rank = 2 + 2} := ⟨K, hLK, by omega⟩
  let g : {F : Face X // L ≤ F ∧ F.rank = 2 + 2} := ⟨G, hLG, by omega⟩
  have hkr : k ≠ r := fun h ↦ hKR (congrArg Subtype.val h)
  have hgr : g ≠ r := fun h ↦ hGR (congrArg Subtype.val h)
  have hgk : g = k := by
    rcases hmem g with h1 | h1 <;> rcases hmem r with h2 | h2 <;> rcases hmem k with h3 | h3 <;>
      simp_all
  exact congrArg Subtype.val hgk

/-- Step 1 of the prism mate capacity lemma: two distinct prisms `R ≠ K` among the facets of a
four-polytope with at most nine vertices meet in a `2`-face `L = R ∩ K` of `X` with three or four
vertices, `V(L) = V(R) ∩ V(K)`. -/
private theorem exists_twoFace_inter (hX : PolytopeSet X) (h9 : (extremePoints ℝ X).ncard ≤ 9)
    {R K : Face X} (hR : R.rank = 4) (hK : K.rank = 4)
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hKP : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)) (hKR : K ≠ R) :
    ∃ L : Face X, (L : Set E) = (R : Set E) ∩ K ∧ L.rank = 3 ∧
      extremePoints ℝ (L : Set E) = extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (K : Set E) ∧
      ((extremePoints ℝ (L : Set E)).ncard = 3 ∨ (extremePoints ℝ (L : Set E)).ncard = 4) := by
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hKpoly : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  have hR6 := (CombEquiv.prism_faces hRpoly hRP).2.1
  have hK6 := (CombEquiv.prism_faces hKpoly hKP).2.1
  let L : Face X := ⟨(R : Set E) ∩ K, R.isFaceOf.inter K.isFaceOf⟩
  have hLR : L ≤ R := SetLike.coe_subset_coe.1 inter_subset_left
  have hLK : L ≤ K := SetLike.coe_subset_coe.1 inter_subset_right
  have hLV : extremePoints ℝ (L : Set E) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (K : Set E) := by
    ext w
    rw [mem_extremePoints_face (C := L), Set.mem_inter_iff, mem_extremePoints_face (C := R),
      mem_extremePoints_face (C := K)]
    exact ⟨fun ⟨h, hx⟩ ↦ ⟨⟨h.1, hx⟩, ⟨h.2, hx⟩⟩, fun ⟨⟨h1, hx⟩, ⟨h2, _⟩⟩ ↦ ⟨⟨h1, h2⟩, hx⟩⟩
  have hVfin := hX.extremePoints_finite
  have hRsub : extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ X := fun w hw ↦
    (mem_extremePoints_face.1 hw).2
  have hKsub : extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ X := fun w hw ↦
    (mem_extremePoints_face.1 hw).2
  have hsum := ncard_union_add_ncard_inter (extremePoints ℝ (R : Set E))
    (extremePoints ℝ (K : Set E)) (hVfin.subset hRsub) (hVfin.subset hKsub)
  have hunion := (ncard_le_ncard (union_subset hRsub hKsub) hVfin).trans h9
  have h3 : 3 ≤ (extremePoints ℝ (L : Set E)).ncard := by
    rw [hLV]
    omega
  have hLne : L ≠ R := fun h ↦ hKR (eq_of_le_of_rank_eq hX
    (SetLike.coe_subset_coe.1 fun w hw ↦ ((congrArg (fun F : Face X ↦ (F : Set E)) h).symm ▸ hw :
      w ∈ (L : Set E)).2) (by rw [hR, hK])).symm
  have hlt := Face.rank_strictMono hX (lt_of_le_of_ne hLR hLne)
  have hL3 : L.rank = 3 := by
    by_contra hne
    have := ncard_extremePoints_le_two hX L (by omega)
    omega
  refine ⟨L, rfl, hL3, hLV, ?_⟩
  obtain ⟨L', hL'eq, hL'rk⟩ := exists_face_coe_eq R L hLR
  have := (CombEquiv.prism_faces hRpoly hRP).2.2.2.2.1 L' (by rw [hL'rk]; exact hL3)
  rwa [hL'eq] at this

/-- **Part (a)**: let `X` be a four-polytope with at most nine vertices, `R` a
prism facet of `X` with at least one capped square (a square `Q ≤ R` with a facet `G ≠ R` through
it with five vertices). Every prism facet `K ≠ R` of `X` meets `R` in a square `Q` of `R` that is
not capped.

Step 1: `R ∩ K` is a `2`-face. Step 2: it is not a triangle: otherwise `V(X) = V(R) ∪ V(K)`, the
apex `a` of a capped square `Q₀` of `R` lies in `K` and is adjacent to the two vertices of
`R ∩ K` on `Q₀`, against `CombEquiv.prism_eq_of_isEdge_triangle`. Step 3: `K` is the only facet
other than `R` through the square, so it is not capped. -/
theorem PolytopeSet.exists_square_eq_inter_of_prism {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9) {R : Face X}
    (hR : R.rank = 4) (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hj : ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R ∧
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5)
    {K : Face X} (hK : K.rank = 4) (hKP : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hKR : K ≠ R) :
    ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧
      (Q : Set E) = (R : Set E) ∩ K ∧
      ¬ ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5 := by
  have hRpoly : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hKpoly : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hX
  obtain ⟨L, hLeq, hL3, hLV, hLf⟩ := exists_twoFace_inter hX h9 hR hK hRP hKP hKR
  have hLR : L ≤ R := SetLike.coe_subset_coe.1 (by rw [hLeq]; exact inter_subset_left)
  have hLK : L ≤ K := SetLike.coe_subset_coe.1 (by rw [hLeq]; exact inter_subset_right)
  -- Step 2: `R ∩ K` is not a triangle
  have hnot3 : (extremePoints ℝ (L : Set E)).ncard ≠ 3 := by
    intro hL3'
    obtain ⟨Q, hQ3, hQ4, hQR, G, hG, hQG, hGR, hG5⟩ := hj
    have hR6 := (CombEquiv.prism_faces hRpoly hRP).2.1
    have hK6 := (CombEquiv.prism_faces hKpoly hKP).2.1
    have hVfin := hX.extremePoints_finite
    have hRsub : extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ X := fun w hw ↦
      (mem_extremePoints_face.1 hw).2
    have hKsub : extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ X := fun w hw ↦
      (mem_extremePoints_face.1 hw).2
    have hsum := ncard_union_add_ncard_inter (extremePoints ℝ (R : Set E))
      (extremePoints ℝ (K : Set E)) (hVfin.subset hRsub) (hVfin.subset hKsub)
    rw [← hLV, hL3', hR6, hK6] at hsum
    have hVeq : extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (K : Set E) = extremePoints ℝ X :=
      eq_of_subset_of_ncard_le (union_subset hRsub hKsub) (by omega) hVfin
    -- the apex of the capped square `Q` lies in `K`
    have hGQ : (G : Set E) ∩ R = Q :=
      Face.coe_inter_eq_of_rank_eq_add_one hX hQG hQR (by omega) (by omega) hGR
    obtain ⟨a, haeq, hedge⟩ := exists_apex hX hG5 hQ4 hQG
    have ha : a ∈ extremePoints ℝ (G : Set E) \ (Q : Set E) := by rw [haeq]; rfl
    obtain ⟨haG, haXv⟩ := mem_extremePoints_face.1 ha.1
    have haR : a ∉ (R : Set E) := fun h ↦ ha.2 (by rw [← hGQ]; exact ⟨haG, h⟩)
    have haKV : a ∈ extremePoints ℝ (K : Set E) := by
      have : a ∈ extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (K : Set E) := by
        rwa [hVeq]
      rcases this with h | h
      · exact absurd (mem_extremePoints_face.1 h).1 haR
      · exact h
    have haK : a ∈ (K : Set E) := (mem_extremePoints_face.1 haKV).1
    -- the triangle `L` and the square `Q` of `R` share two vertices `b ≠ b'`
    obtain ⟨T, hTeq, hTrk⟩ := exists_face_coe_eq R L hLR
    obtain ⟨Q', hQ'eq, hQ'rk⟩ := exists_face_coe_eq R Q hQR
    have hint := CombEquiv.prism_ncard_inter_triangle_square hRpoly hRP (T := T) (Q := Q')
      (by rw [hTrk]; exact hL3) (by rw [hTeq]; exact hL3') (by rw [hQ'rk]; exact hQ3)
      (by rw [hQ'eq]; exact hQ4)
    rw [hTeq, hQ'eq] at hint
    obtain ⟨b, b', hbb', hset⟩ := ncard_eq_two.1 hint
    have hb : b ∈ extremePoints ℝ (L : Set E) ∩ extremePoints ℝ (Q : Set E) := by
      rw [hset]; simp
    have hb' : b' ∈ extremePoints ℝ (L : Set E) ∩ extremePoints ℝ (Q : Set E) := by
      rw [hset]; simp
    -- they are neighbours of `a` in `K`, which has the triangle `L` as a base
    obtain ⟨T2, hT2eq, hT2rk⟩ := exists_face_coe_eq K L hLK
    have hedgeK : ∀ c ∈ extremePoints ℝ (L : Set E) ∩ extremePoints ℝ (Q : Set E),
        IsEdge (K : Set E) a c := fun c hc ↦
      (isEdge_face_iff K haK (SetLike.coe_subset_coe.2 hLK (extremePoints_subset hc.1))).2
        (hedge c hc.2)
    refine hbb' (CombEquiv.prism_eq_of_isEdge_triangle hKpoly hKP (T := T2)
      (by rw [hT2rk]; exact hL3) (by rw [hT2eq]; exact hL3') haKV ?_ ?_ ?_ (hedgeK b hb)
      (hedgeK b' hb'))
    · rw [hT2eq]
      exact fun h ↦ haR (SetLike.coe_subset_coe.2 hLR h)
    · rw [hT2eq]; exact hb.1
    · rw [hT2eq]; exact hb'.1
  have hL4 : (extremePoints ℝ (L : Set E)).ncard = 4 := by omega
  refine ⟨L, hL3, hL4, hLeq, ?_⟩
  -- Step 3: the only other facet through `L` is `K`, a prism
  rintro ⟨G, hG, hLG, hGR, hG5⟩
  have hGK := eq_of_facets hX h4 hL3 hLR hLK hLG hR hK hG hKR hGR
  have hK6 := (CombEquiv.prism_faces (K.isFaceOf.polytopeSet hX) hKP).2.1
  subst hGK
  have hK6' : (extremePoints ℝ (G : Set E)).ncard = 6 := hK6
  omega

/-- **Part (b)**: under the hypotheses of (a), `X` has at most `4 - j` prisms,
`j` the number of capped squares of `R`: the other prisms inject, by `K ↦ R ∩ K`, into the three
squares of `R` that are not capped. -/
theorem PolytopeSet.natCard_prisms_add_natCard_capped_le {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9) {R : Face X}
    (hR : R.rank = 4) (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hj : ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R ∧
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5) :
    Nat.card {K : Face X // K.rank = 4 ∧ CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} +
      Nat.card {Q : Face X // Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R ∧
        ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5} ≤
      4 := by
  have := hX.finite_face
  set A : Set (Face X) :=
    {K | K.rank = 4 ∧ CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} with hA
  set C : Set (Face X) := {Q | Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R ∧
    ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5} with hC
  set S : Set (Face X) :=
    {Q | Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R} with hS
  have hAcard : Nat.card {K : Face X // K.rank = 4 ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} = A.ncard := Nat.card_coe_set_eq A
  have hCcard : Nat.card {Q : Face X // Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧
      Q ≤ R ∧ ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧
        (extremePoints ℝ (G : Set E)).ncard = 5} = C.ncard := Nat.card_coe_set_eq C
  have hScard : S.ncard = 3 := (Nat.card_coe_set_eq S).symm.trans (natCard_squares_eq_three hX hRP)
  rw [hAcard, hCcard]
  have hRA : R ∈ A := ⟨hR, hRP⟩
  have hCS : C ⊆ S := fun Q hQ ↦ ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩
  -- the other prisms inject into the squares of `R` that are not capped
  let f : Face X → Face X := fun K ↦ ⟨(R : Set E) ∩ K, R.isFaceOf.inter K.isFaceOf⟩
  have hf : ∀ K ∈ A \ {R}, f K ∈ S \ C ∧ (f K).rank = 3 ∧ f K ≤ R ∧ f K ≤ K := fun K hK ↦ by
    obtain ⟨Q, hQ3, hQ4, hQeq, hQnc⟩ := PolytopeSet.exists_square_eq_inter_of_prism hX h4 h9 hR hRP
      hj hK.1.1 hK.1.2 hK.2
    have hQf : Q = f K := SetLike.coe_injective hQeq
    have hfR : f K ≤ R := SetLike.coe_subset_coe.1 inter_subset_left
    rw [← hQf] at hfR ⊢
    refine ⟨⟨⟨hQ3, hQ4, hfR⟩, fun h ↦ hQnc ?_⟩, hQ3, hfR, ?_⟩
    · obtain ⟨-, -, -, G, hG⟩ := h
      exact ⟨G, hG⟩
    · exact SetLike.coe_subset_coe.1 (by rw [hQeq]; exact inter_subset_right)
  have hinj : Set.InjOn f (A \ {R}) := fun K hK K' hK' h ↦ by
    obtain ⟨-, hrk, hKR, hKK⟩ := hf K hK
    obtain ⟨-, -, -, hKK'⟩ := hf K' hK'
    have hKK'' : f K ≤ K' := by rw [h]; exact hKK'
    exact (eq_of_facets hX h4 hrk hKR hKK hKK'' hR hK.1.1 hK'.1.1 hK.2 hK'.2).symm
  have hle : (A \ {R}).ncard ≤ (S \ C).ncard :=
    ncard_le_ncard_of_injOn f (fun K hK ↦ (hf K hK).1) hinj (Set.toFinite _)
  rw [ncard_sdiff_singleton_of_mem hRA, ncard_sdiff hCS (Set.toFinite _), hScard]
    at hle
  have hCle : C.ncard ≤ 3 := hScard ▸ ncard_le_ncard hCS (Set.toFinite _)
  have hApos : 0 < A.ncard := ncard_pos (Set.toFinite _) |>.2 ⟨R, hRA⟩
  omega

/-- **Part (b)**, the exclusivity: if every square of a prism facet `R` of a
four-polytope `X` with at most nine vertices is capped, then `R` is the only prism facet of `X`.
`R` has a square, hence a capped one, and a second prism `K` would meet `R` in a square that is not
capped (`PolytopeSet.exists_square_eq_inter_of_prism`). -/
theorem PolytopeSet.eq_of_prism_of_capped {X : Set E} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h9 : (extremePoints ℝ X).ncard ≤ 9) {R : Face X}
    (hR : R.rank = 4) (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hpack : ∀ Q : Face X, Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R →
      ∃ G : Face X, G.rank = 4 ∧ Q ≤ G ∧ G ≠ R ∧ (extremePoints ℝ (G : Set E)).ncard = 5)
    {K : Face X} (hK : K.rank = 4) (hKP : CombEquiv (K : Set E) (simplexModel 2 ×ˢ
      simplexModel 1)) :
    K = R := by
  by_contra hKR
  obtain ⟨Q, hQ3, hQ4, hQR⟩ : ∃ Q : Face X, Q.rank = 3 ∧
      (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R := by
    have h := natCard_squares_eq_three hX hRP
    obtain ⟨⟨Q, hQ⟩, -⟩ := Nat.card_pos_iff.1 (by omega : 0 < Nat.card
      {Q : Face X // Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R})
    exact ⟨Q, hQ⟩
  obtain ⟨Q', hQ'3, hQ'4, hQ'eq, hQ'nc⟩ := PolytopeSet.exists_square_eq_inter_of_prism hX h4 h9 hR
    hRP ⟨Q, hQ3, hQ4, hQR, hpack Q hQ3 hQ4 hQR⟩ hK hKP hKR
  exact hQ'nc (hpack Q' hQ'3 hQ'4
    (SetLike.coe_subset_coe.1 (by rw [hQ'eq]; exact inter_subset_left)))

end Mates

end KalaiD5
