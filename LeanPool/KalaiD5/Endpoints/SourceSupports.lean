/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceGeometry

/-!
# Signed supports of the targets of a source, and triangular source-square links

Notation: `A = simplexModel 3 ×ˢ simplexModel 1`, `f₀ K = (extremePoints ℝ (K : Set E)).ncard`. `X`
is a full-dimensional five-polytope centred at `0` with `f₀ X = 18`, and `F` a facet of type `A` (a
*source*) with omitted pair `W = {w, -w}` (`CentralAt.exists_omittedPair_of_source`). A prism
ridge `P_i` is a ridge `R ≤ F` with
six vertices, its target `G_i` a facet `G ≠ F` with `R ≤ G`, the sign `σ_i` is read off `W ∩ G`,
and the signed
support `D_i` is `D(R, G) = {y ∈ V(F) | y ∉ R ∧ -y ∈ G}`.

* `PolytopeSet.exists_square_eq_inter_of_typeA` (source labels (a)): two distinct prism
  ridges of `F` meet in a square and their vertices cover `V(F)`. General; no `f₀ X = 18`.
* `SelectsK4` (source signs (c)).
* `CentralAt.mem_extremePoints_ridgeNeighbour`, `CentralAt.ncard_extremePoints_ridgeNeighbour`
  (source supports (a)): `V(G) = V(R) ⊔ -D(R, G) ⊔ (W ∩ G)`.
* `CentralAt.ncard_extremePoints_inter_ridgeNeighbours`,
  `CentralAt.ncard_extremePoints_inter_neg_ridgeNeighbours` (source supports (b)).
* `CentralAt.facetMult_inter_eq_three_iff`, `CentralAt.facetMult_inter_eq_three_trans`
  (source signs (a)).
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- The vertices of a face of `X` are the vertices of `X` that it contains. -/
private theorem mem_extremePoints_iff (K : Face X) {x : E} :
    x ∈ extremePoints ℝ (K : Set E) ↔ x ∈ (K : Set E) ∧ x ∈ extremePoints ℝ X :=
  Set.ext_iff.1 K.isFaceOf.extremePoints_eq x

/-- Faces of a face `F` of `X` with a property `q` are counted as faces of `X` (`Face.ofFace`). -/
private theorem natCard_ofFace (F : Face X) {p : Face X → Prop} {q : Face (F : Set E) → Prop}
    (hpq : ∀ K, q K ↔ p (F.ofFace K)) (hp : ∀ K, p K → (K : Set E) ⊆ F) :
    Nat.card {K : Face (F : Set E) // q K} = Nat.card {K : Face X // p K} := by
  refine Nat.card_congr (Equiv.ofBijective (fun K ↦ ⟨F.ofFace K.1, (hpq K.1).1 K.2⟩)
    ⟨fun K L h ↦ Subtype.ext (Face.ofFace_injective F (congrArg Subtype.val h)), fun K ↦ ?_⟩)
  obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq F K.1 (hp K.1 K.2)
  exact ⟨⟨K', (hpq K').2 (hK' ▸ K.2)⟩, Subtype.ext hK'⟩

/-- A full-dimensional set in a five-dimensional space has a five-dimensional span. -/
private theorem finrank_vectorSpan (hfull : FullDim X) (h5 : finrank ℝ E = 5) :
    finrank ℝ (vectorSpan ℝ X) = 5 := by
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]

/-- A facet of a full-dimensional five-polytope is proper. -/
private theorem coe_ne_of_rank (hfull : FullDim X) (h5 : finrank ℝ E = 5) {G : Face X}
    (hG : G.rank = 5) : (G : Set E) ≠ X :=
  G.coe_ne_of_rank_eq_finrank (hG.trans (finrank_vectorSpan hfull h5).symm)
    (by rw [finrank_vectorSpan hfull h5]; omega)

/-- The vertices of a set centred at `0` are closed under negation. -/
private theorem neg_mem_extremePoints (hc : CentralAt 0 X) {x : E}
    (hx : x ∈ extremePoints ℝ X) : -x ∈ extremePoints ℝ X := by
  rw [← hc.neg_extremePoints]
  simpa using hx

/-- The pair `{w, -w}` of vertices consists of vertices. -/
private theorem mem_pair_extremePoints (hc : CentralAt 0 X) {w x : E}
    (hw : w ∈ extremePoints ℝ X) (hx : x ∈ ({w, -w} : Set E)) : x ∈ extremePoints ℝ X := by
  rcases hx with rfl | rfl
  exacts [hw, neg_mem_extremePoints hc hw]

omit [Module ℝ E] in
/-- A member `x` of the pair `{w, -w}` omitted by `F` satisfies `x ∉ F` and `-x ∉ F`. -/
private theorem pair_notMem {F : Set E} {w x : E} (hwF : w ∉ F) (hwF' : -w ∉ F)
    (hx : x ∈ ({w, -w} : Set E)) : x ∉ F ∧ -x ∉ F := by
  rcases hx with rfl | rfl
  exacts [⟨hwF, hwF'⟩, ⟨hwF', by rwa [neg_neg]⟩]

/-- Two points of `{w, -w}` in a proper face of a set centred at `0` are equal. -/
private theorem eq_of_mem_pair_inter (hc : CentralAt 0 X) {K : Set E} (hK : IsFaceOf K X)
    (hKX : K ≠ X) {w a b : E} (ha : a ∈ ({w, -w} : Set E) ∩ K) (hb : b ∈ ({w, -w} : Set E) ∩ K) :
    a = b := by
  obtain ⟨ha | ha, haK⟩ := ha <;> obtain ⟨hb | hb, hbK⟩ := hb <;> subst ha hb
  · rfl
  · exact (hKX (hc.eq_of_mem_of_neg_mem hK haK hbK)).elim
  · exact (hKX (hc.eq_of_mem_of_neg_mem hK hbK haK)).elim
  · rfl

/-- A proper face of a set centred at `0` contains at most one point of `{w, -w}`. -/
private theorem ncard_pair_inter_le_one (hc : CentralAt 0 X) {K : Set E} (hK : IsFaceOf K X)
    (hKX : K ≠ X) (w : E) : (({w, -w} : Set E) ∩ K).ncard ≤ 1 :=
  (ncard_le_one ((toFinite _).inter_of_left _)).2 fun _ ha _ hb ↦
    eq_of_mem_pair_inter hc hK hKX ha hb

/-- With `f₀ X = 18`, every vertex of `X` lies in the source `F`, in `-F`, or in its omitted pair
`{w, -w}` (nine pair source (a)). -/
private theorem mem_or_neg_mem_or_mem_pair (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {w : E}
    (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E)) {x : E}
    (hx : x ∈ extremePoints ℝ X) :
    x ∈ (F : Set E) ∨ -x ∈ (F : Set E) ∨ x ∈ ({w, -w} : Set E) := by
  obtain ⟨-, w₀, -, -, -, hall⟩ := CentralAt.exists_omittedPair_of_source hX hc h18 hA
  rcases hall x hx with h | h | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  all_goals rcases hall w hw with h | h | rfl | rfl
  all_goals first | exact absurd h hwF | exact absurd h hwF' | simp

/-- A signed support `D(R, G) = {y ∈ V(F) | y ∉ R ∧ -y ∈ G}` of a ridge `R ≤ F` with six vertices,
in a facet `F` with eight, has at most two elements. -/
private theorem ncard_signedSupport_le_two (hX : PolytopeSet X) {F R : Face X} (hRF : R ≤ F)
    (h8 : (extremePoints ℝ (F : Set E)).ncard = 8) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (G : Set E) :
    {y ∈ extremePoints ℝ (F : Set E) | y ∉ (R : Set E) ∧ -y ∈ G}.ncard ≤ 2 := by
  have hfin := (F.isFaceOf.polytopeSet hX).extremePoints_finite
  have hRsub : extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ (F : Set E) := fun x hx ↦
    (mem_extremePoints_iff F).2 (((mem_extremePoints_iff R).1 hx).imp_left (hRF ·))
  calc _ ≤ (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R : Set E)).ncard :=
        ncard_le_ncard (s := {y ∈ extremePoints ℝ (F : Set E) | y ∉ (R : Set E) ∧ -y ∈ G})
          (fun y hy ↦ ⟨hy.1, fun h ↦ hy.2.1 (extremePoints_subset h)⟩) hfin.sdiff
    _ = 2 := by rw [ncard_sdiff hRsub (hfin.subset hRsub), h8, hR6]

/-! ### Source labels (a) -/

/-- **Source labels (a)**: two distinct ridges `R ≠ R'` with six vertices of a facet `F` of
type `A` meet in a square `C`, and `V(R) ∪ V(R') = V(F)`. This is a counting injection `φ`
read from `R`: each of the three squares of `R` (type A ridges (c)) lies in
exactly one other ridge of `F` with six vertices, meeting `R` in that square
(nine pair source (b)); this map is injective, and `F` has exactly three ridges with six
vertices other than `R` (type A ridges (a)), so it reaches `R'`. No `f₀ X = 18` is used. -/
theorem PolytopeSet.exists_square_eq_inter_of_typeA (hX : PolytopeSet X) {F R R' : Face X}
    (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hR : R.rank = 4) (hR' : R'.rank = 4) (hRF : R ≤ F) (hR'F : R' ≤ F)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hR'6 : (extremePoints ℝ (R' : Set E)).ncard = 6) (hRR' : R ≠ R') :
    ∃ C : Face X, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      (C : Set E) = (R : Set E) ∩ R' ∧
      extremePoints ℝ (F : Set E) = extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (R' : Set E) := by
  have hrid := CombEquiv.typeA_ridges (F.isFaceOf.polytopeSet hX) hA
  -- the ridges of `F` with six vertices, and the squares of `R`
  set Q : Set (Face X) := {P | P.rank = 4 ∧ (extremePoints ℝ (P : Set E)).ncard = 6 ∧ P ≤ F}
  set S : Set (Face X) := {C | C ≤ R ∧ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}
  have hQ : Q.ncard = 4 := by
    rw [← Nat.card_coe_set_eq, ← hrid.2.1]
    exact (natCard_ofFace F (fun K ↦ ⟨fun h ↦ ⟨h.1, h.2, K.isFaceOf.isExtreme.subset⟩,
      fun h ↦ ⟨h.1, h.2.1⟩⟩) fun K h ↦ h.2.2).symm
  have hS : S.ncard = 3 := by
    obtain ⟨R₀, hR₀⟩ := Face.exists_ofFace_eq F R hRF
    subst hR₀
    rw [← Nat.card_coe_set_eq, ← hrid.2.2.2 R₀ hR hR6]
    exact (natCard_ofFace F (fun _ ↦ Iff.rfl) fun K h ↦ h.1.trans hRF).symm
  -- `φ`, read from `R`: a square `C ≤ R` goes to the other ridge of `F` through `C`
  have hφ : ∀ C ∈ S, ∃ P, P ∈ Q ∧ P ≠ R ∧ (R : Set E) ∩ P = C ∧
      extremePoints ℝ (F : Set E) = extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (P : Set E) := by
    rintro C ⟨hCR, hC, hC4⟩
    obtain ⟨P, P', hPP', hP, hP', hCP, hCP', hPF, hP'F, hP6, hP'6, hPP'C, hVF, huniq⟩ :=
      hX.exists_prismRidges_of_square hF hA hC hC4 (hCR.trans hRF)
    rcases huniq R hR hCR hRF with rfl | rfl
    · exact ⟨P', ⟨hP', hP'6, hP'F⟩, hPP'.symm, hPP'C, hVF⟩
    · exact ⟨P, ⟨hP, hP6, hPF⟩, hPP', by rw [inter_comm, hPP'C], by rw [hVF, union_comm]⟩
  have : Nonempty (Face X) := ⟨F⟩
  choose! g hgQ hgR hgC hgV using hφ
  have hinj : InjOn g S := fun C hC C' hC' h ↦
    SetLike.coe_injective (by rw [← hgC C hC, ← hgC C' hC', h])
  have hQfin : Q.Finite := finite_of_ncard_ne_zero (by omega)
  have hRQ : R ∈ Q := ⟨hR, hR6, hRF⟩
  have himg : g '' S = Q \ {R} := by
    refine eq_of_subset_of_ncard_le ?_ ?_ hQfin.sdiff
    · rintro _ ⟨C, hC, rfl⟩
      exact ⟨hgQ C hC, hgR C hC⟩
    · rw [ncard_sdiff_singleton_of_mem hRQ, hinj.ncard_image, hQ, hS]
  obtain ⟨C, hC, rfl⟩ : R' ∈ g '' S := himg ▸ ⟨⟨hR', hR'6, hR'F⟩, hRR'.symm⟩
  exact ⟨C, hC.2.1, hC.2.2, (hgC C hC).symm, hgV C hC⟩

/-! ### Source signs (c) -/

/-- **Source signs (c)**: the facet `F` *selects a `K₄`* if every square of `F` (a face of
rank `3` with four vertices contained in `F`) has a triangular link, that is, lies in exactly three
facets (`facetMult`, source squares (c)). -/
def SelectsK4 (F : Face X) : Prop :=
  ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 → C ≤ F →
    facetMult X (C : Set E) = 3

namespace CentralAt

/-! ### Source supports (a) -/

/-- **Source supports (a)**: the vertices of the target `G` of the source `F` across a ridge
`R ≤ F` are the vertices of `R`, the antipodes of the signed support
`D(R, G) = {y ∈ V(F) | y ∉ R ∧ -y ∈ G}`, and the points of the omitted pair `{w, -w}` in `G`. -/
theorem mem_extremePoints_ridgeNeighbour [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {w : E}
    (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    {R G : Face X} (hR : R.rank = 4) (hRF : R ≤ F) (hG : G.rank = 5) (hRG : R ≤ G)
    (hGF : G ≠ F) {x : E} :
    x ∈ extremePoints ℝ (G : Set E) ↔ x ∈ extremePoints ℝ (R : Set E) ∨
      -x ∈ {y ∈ extremePoints ℝ (F : Set E) | y ∉ (R : Set E) ∧ -y ∈ (G : Set E)} ∨
      (x ∈ ({w, -w} : Set E) ∧ x ∈ (G : Set E)) := by
  have hFG : (F : Set E) ∩ G = R :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hRF hRG (by omega) (by omega) hGF.symm
  have hGX := coe_ne_of_rank hfull h5 hG
  rw [mem_extremePoints_iff G, mem_extremePoints_iff R]
  constructor
  · rintro ⟨hxG, hxX⟩
    rcases mem_or_neg_mem_or_mem_pair hX hc h18 hA hw hwF hwF' hxX with h | h | h
    · exact Or.inl ⟨by rw [← hFG]; exact ⟨h, hxG⟩, hxX⟩
    · refine Or.inr (Or.inl ⟨(mem_extremePoints_iff F).2 ⟨h, neg_mem_extremePoints hc hxX⟩,
        fun h' ↦ hGX (hc.eq_of_mem_of_neg_mem G.isFaceOf hxG (hRG h')), by rwa [neg_neg]⟩)
    · exact Or.inr (Or.inr ⟨h, hxG⟩)
  · rintro (h | ⟨hx, -, hx'⟩ | ⟨hx, hxG⟩)
    · exact ⟨hRG h.1, h.2⟩
    · refine ⟨by rwa [neg_neg] at hx', ?_⟩
      simpa using neg_mem_extremePoints hc ((mem_extremePoints_iff F).1 hx).2
    · exact ⟨hxG, mem_pair_extremePoints hc hw hx⟩

/-- **Source supports (a)**, count: `f₀ G = f₀ R + |D(R, G)| + |{w, -w} ∩ G|`, and the target
`G` contains at most one of `w, -w`. -/
theorem ncard_extremePoints_ridgeNeighbour [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {w : E}
    (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    {R G : Face X} (hR : R.rank = 4) (hRF : R ≤ F) (hG : G.rank = 5) (hRG : R ≤ G)
    (hGF : G ≠ F) :
    (extremePoints ℝ (G : Set E)).ncard = (extremePoints ℝ (R : Set E)).ncard +
        {y ∈ extremePoints ℝ (F : Set E) | y ∉ (R : Set E) ∧ -y ∈ (G : Set E)}.ncard +
        (({w, -w} : Set E) ∩ G).ncard ∧
      (({w, -w} : Set E) ∩ G).ncard ≤ 1 := by
  set D := {y ∈ extremePoints ℝ (F : Set E) | y ∉ (R : Set E) ∧ -y ∈ (G : Set E)}
  have hV : extremePoints ℝ (G : Set E) =
      extremePoints ℝ (R : Set E) ∪ (-D ∪ (({w, -w} : Set E) ∩ G)) := Set.ext fun x ↦
    mem_extremePoints_ridgeNeighbour hX hfull hc h5 h18 hF hA hw hwF hwF' hR hRF hG hRG hGF
  have hFX := coe_ne_of_rank hfull h5 hF
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have hDfin : D.Finite := (hfin F).subset (sep_subset _ _)
  have hWfin : (({w, -w} : Set E) ∩ G).Finite := (toFinite _).inter_of_left _
  have hd₁ : Disjoint (extremePoints ℝ (R : Set E)) (-D ∪ (({w, -w} : Set E) ∩ G)) := by
    refine disjoint_left.2 fun x hxR hx ↦ ?_
    have hxF : x ∈ (F : Set E) := hRF (extremePoints_subset hxR)
    rcases hx with hx | hx
    · exact hFX (hc.eq_of_mem_of_neg_mem F.isFaceOf hxF (extremePoints_subset hx.1))
    · exact (pair_notMem hwF hwF' hx.1).1 hxF
  have hd₂ : Disjoint (-D) (({w, -w} : Set E) ∩ G) :=
    disjoint_left.2 fun x hx hx' ↦ (pair_notMem hwF hwF' hx'.1).2 (extremePoints_subset hx.1)
  rw [hV, ncard_union_eq hd₁ (hfin R) (hDfin.neg.union hWfin), ncard_union_eq hd₂ hDfin.neg hWfin,
    ncard_neg, ← add_assoc]
  exact ⟨rfl, ncard_pair_inter_le_one hc G.isFaceOf (coe_ne_of_rank hfull h5 hG) w⟩

/-! ### Source supports (b) -/

/-- **Source supports (b)**, first formula: for distinct ridges `R ≠ R'` of the source `F`
with six vertices and their targets `G, G'`, `f₀ (G ∩ G') = 4 + |{w, -w} ∩ G ∩ G'|`; the vertices
of `G ∩ G'` are those of the square `R ∩ R'` and the common points of the omitted pair. -/
theorem ncard_extremePoints_inter_ridgeNeighbours [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {w : E}
    (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    {R G R' G' : Face X} (hR : R.rank = 4) (hR' : R'.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hR'6 : (extremePoints ℝ (R' : Set E)).ncard = 6) (hRR' : R ≠ R') (hRF : R ≤ F)
    (hR'F : R' ≤ F) (hG : G.rank = 5) (hG' : G'.rank = 5) (hRG : R ≤ G) (hR'G' : R' ≤ G')
    (hGF : G ≠ F) (hG'F : G' ≠ F) :
    (extremePoints ℝ ((G : Set E) ∩ G')).ncard = 4 + (({w, -w} : Set E) ∩ G ∩ G').ncard := by
  obtain ⟨C, -, hC4, hC, hVF⟩ :=
    hX.exists_square_eq_inter_of_typeA hF hA hR hR' hRF hR'F hR6 hR'6 hRR'
  have hFG := Face.coe_inter_eq_of_rank_eq_add_one hX hRF hRG (by omega) (by omega) hGF.symm
  have hFG' := Face.coe_inter_eq_of_rank_eq_add_one hX hR'F hR'G' (by omega) (by omega) hG'F.symm
  have hGX := coe_ne_of_rank hfull h5 hG
  have hG'X := coe_ne_of_rank hfull h5 hG'
  have hV : extremePoints ℝ ((G : Set E) ∩ G') =
      extremePoints ℝ (C : Set E) ∪ (({w, -w} : Set E) ∩ G ∩ G') := by
    have hI : IsFaceOf ((G : Set E) ∩ G') X := G.isFaceOf.inter G'.isFaceOf
    ext x
    rw [hI.extremePoints_eq, mem_union, mem_extremePoints_iff C, hC]
    constructor
    · rintro ⟨⟨hxG, hxG'⟩, hxX⟩
      rcases mem_or_neg_mem_or_mem_pair hX hc h18 hA hw hwF hwF' hxX with h | h | h
      · refine Or.inl ⟨⟨?_, ?_⟩, hxX⟩
        · rw [← hFG]; exact ⟨h, hxG⟩
        · rw [← hFG']; exact ⟨h, hxG'⟩
      · have hx : -x ∈ extremePoints ℝ (F : Set E) :=
          (mem_extremePoints_iff F).2 ⟨h, neg_mem_extremePoints hc hxX⟩
        rw [hVF] at hx
        rcases hx with hx | hx
        · exact (hGX (hc.eq_of_mem_of_neg_mem G.isFaceOf hxG (hRG (extremePoints_subset hx)))).elim
        · exact (hG'X (hc.eq_of_mem_of_neg_mem G'.isFaceOf hxG'
            (hR'G' (extremePoints_subset hx)))).elim
      · exact Or.inr ⟨⟨h, hxG⟩, hxG'⟩
    · rintro (⟨⟨hxR, hxR'⟩, hxX⟩ | ⟨⟨hx, hxG⟩, hxG'⟩)
      · exact ⟨⟨hRG hxR, hR'G' hxR'⟩, hxX⟩
      · exact ⟨⟨hxG, hxG'⟩, mem_pair_extremePoints hc hw hx⟩
  have hd : Disjoint (extremePoints ℝ (C : Set E)) (({w, -w} : Set E) ∩ G ∩ G') := by
    refine disjoint_left.2 fun x hxC hx ↦ (pair_notMem hwF hwF' hx.1.1).1 (hRF ?_)
    have : x ∈ (C : Set E) := extremePoints_subset hxC
    rw [hC] at this
    exact this.1
  rw [hV, ncard_union_eq hd (C.isFaceOf.polytopeSet hX).extremePoints_finite
    (((toFinite _).inter_of_left _).inter_of_left _), hC4]

/-- **Source supports (b)**, second formula: for distinct ridges `R ≠ R'` of the source `F`
with six vertices and their targets `G, G'`,
`f₀ (G ∩ -G') = |D(R, G)| + |D(R', G')| + |{w, -w} ∩ G ∩ -G'| ≤ 5`. The hypotheses `G ≠ F`,
`G' ≠ F` are kept for uniformity with the first formula but not used. -/
theorem ncard_extremePoints_inter_neg_ridgeNeighbours [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {w : E}
    (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    {R G R' G' : Face X} (hR : R.rank = 4) (hR' : R'.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hR'6 : (extremePoints ℝ (R' : Set E)).ncard = 6) (hRR' : R ≠ R') (hRF : R ≤ F)
    (hR'F : R' ≤ F) (hG : G.rank = 5) (hG' : G'.rank = 5) (hRG : R ≤ G) (hR'G' : R' ≤ G')
    (_hGF : G ≠ F) (_hG'F : G' ≠ F) :
    (extremePoints ℝ ((G : Set E) ∩ -(G' : Set E))).ncard =
        {y ∈ extremePoints ℝ (F : Set E) | y ∉ (R : Set E) ∧ -y ∈ (G : Set E)}.ncard +
        {y ∈ extremePoints ℝ (F : Set E) | y ∉ (R' : Set E) ∧ -y ∈ (G' : Set E)}.ncard +
        (({w, -w} : Set E) ∩ G ∩ -(G' : Set E)).ncard ∧
      (extremePoints ℝ ((G : Set E) ∩ -(G' : Set E))).ncard ≤ 5 := by
  obtain ⟨-, -, -, -, hVF⟩ :=
    hX.exists_square_eq_inter_of_typeA hF hA hR hR' hRF hR'F hR6 hR'6 hRR'
  have h8 := (exists_omittedPair_of_source hX hc h18 hA).1
  set D := {y ∈ extremePoints ℝ (F : Set E) | y ∉ (R : Set E) ∧ -y ∈ (G : Set E)}
  set D' := {y ∈ extremePoints ℝ (F : Set E) | y ∉ (R' : Set E) ∧ -y ∈ (G' : Set E)}
  set T := ({w, -w} : Set E) ∩ G ∩ -(G' : Set E)
  have hFX := coe_ne_of_rank hfull h5 hF
  have hGX := coe_ne_of_rank hfull h5 hG
  have hG'X := coe_ne_of_rank hfull h5 hG'
  have hV : extremePoints ℝ ((G : Set E) ∩ -(G' : Set E)) = -D ∪ (D' ∪ T) := by
    have hI : IsFaceOf ((G : Set E) ∩ -(G' : Set E)) X :=
      G.isFaceOf.inter (hc.isFaceOf_neg G'.isFaceOf)
    ext x
    rw [hI.extremePoints_eq]
    constructor
    · rintro ⟨⟨hxG, hxG'⟩, hxX⟩
      have hxG' : -x ∈ (G' : Set E) := hxG'
      rcases mem_or_neg_mem_or_mem_pair hX hc h18 hA hw hwF hwF' hxX with h | h | h
      · exact Or.inr (Or.inl ⟨(mem_extremePoints_iff F).2 ⟨h, hxX⟩,
          fun h' ↦ hG'X (hc.eq_of_mem_of_neg_mem G'.isFaceOf (hR'G' h') hxG'), hxG'⟩)
      · exact Or.inl ⟨(mem_extremePoints_iff F).2 ⟨h, neg_mem_extremePoints hc hxX⟩,
          fun h' ↦ hGX (hc.eq_of_mem_of_neg_mem G.isFaceOf hxG (hRG h')), by rwa [neg_neg]⟩
      · exact Or.inr (Or.inr ⟨⟨h, hxG⟩, hxG'⟩)
    · rintro (⟨hx, hxR, hxG⟩ | ⟨hx, hxR', hxG'⟩ | ⟨⟨hx, hxG⟩, hxG'⟩)
      · have hxV := hx
        rw [hVF] at hxV
        refine ⟨⟨by rwa [neg_neg] at hxG, mem_neg.2 ?_⟩, ?_⟩
        · rcases hxV with h | h
          exacts [absurd (extremePoints_subset h) hxR, hR'G' (extremePoints_subset h)]
        · simpa using neg_mem_extremePoints hc ((mem_extremePoints_iff F).1 hx).2
      · have hxV := hx
        rw [hVF] at hxV
        refine ⟨⟨?_, hxG'⟩, ((mem_extremePoints_iff F).1 hx).2⟩
        rcases hxV with h | h
        exacts [hRG (extremePoints_subset h), absurd (extremePoints_subset h) hxR']
      · exact ⟨⟨hxG, hxG'⟩, mem_pair_extremePoints hc hw hx⟩
  have hfin := (F.isFaceOf.polytopeSet hX).extremePoints_finite
  have hDfin : D.Finite := hfin.subset (sep_subset _ _)
  have hD'fin : D'.Finite := hfin.subset (sep_subset _ _)
  have hTfin : T.Finite := ((toFinite _).inter_of_left _).inter_of_left _
  have hd₁ : Disjoint (-D) (D' ∪ T) := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    have hxF : -x ∈ (F : Set E) := extremePoints_subset hx.1
    rcases hx' with hx' | hx'
    · exact hFX (hc.eq_of_mem_of_neg_mem F.isFaceOf (extremePoints_subset hx'.1) hxF)
    · exact (pair_notMem hwF hwF' hx'.1.1).2 hxF
  have hd₂ : Disjoint D' T :=
    disjoint_left.2 fun x hx hx' ↦ (pair_notMem hwF hwF' hx'.1.1).1 (extremePoints_subset hx.1)
  have hcard : (extremePoints ℝ ((G : Set E) ∩ -(G' : Set E))).ncard = D.ncard + D'.ncard +
    T.ncard := by
    rw [hV, ncard_union_eq hd₁ hDfin.neg (hD'fin.union hTfin), ncard_union_eq hd₂ hD'fin hTfin,
      ncard_neg, ← add_assoc]
  refine ⟨hcard, ?_⟩
  have h₁ : D.ncard ≤ 2 := ncard_signedSupport_le_two hX hRF h8 hR6 (G : Set E)
  have h₂ : D'.ncard ≤ 2 := ncard_signedSupport_le_two hX hR'F h8 hR'6 (G' : Set E)
  have h₃ : T.ncard ≤ 1 :=
    (ncard_le_ncard inter_subset_left ((toFinite _).inter_of_left _)).trans
      (ncard_pair_inter_le_one hc G.isFaceOf hGX w)
  omega

/-! ### Source signs (a) -/

/-- **Source signs (a)**: for distinct ridges `R ≠ R'` of the source `F` with six vertices and
their targets `G, G'`, the square `R ∩ R'` has a triangular link (lies in exactly three facets) iff
`G` and `G'` contain a common point of the omitted pair `{w, -w}`, i.e. iff the two signs are equal
and nonzero. By the triangle test, `q = 3` iff `G ∩ G' ≠ R ∩ R'`. -/
theorem facetMult_inter_eq_three_iff [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {w : E}
    (hw : w ∈ extremePoints ℝ X) (hwF : w ∉ (F : Set E)) (hwF' : -w ∉ (F : Set E))
    {R G R' G' : Face X} (hR : R.rank = 4) (hR' : R'.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hR'6 : (extremePoints ℝ (R' : Set E)).ncard = 6) (hRR' : R ≠ R') (hRF : R ≤ F)
    (hR'F : R' ≤ F) (hG : G.rank = 5) (hG' : G'.rank = 5) (hRG : R ≤ G) (hR'G' : R' ≤ G')
    (hGF : G ≠ F) (hG'F : G' ≠ F) :
    facetMult X ((R : Set E) ∩ R') = 3 ↔ (({w, -w} : Set E) ∩ G ∩ G').Nonempty := by
  obtain ⟨C, hC, hC4, hCRR, -⟩ :=
    hX.exists_square_eq_inter_of_typeA hF hA hR hR' hRF hR'F hR6 hR'6 hRR'
  have hCR : C ≤ R := fun x hx ↦ (show x ∈ (R : Set E) ∩ R' from hCRR ▸ hx).1
  have hCR' : C ≤ R' := fun x hx ↦ (show x ∈ (R : Set E) ∩ R' from hCRR ▸ hx).2
  rw [← hCRR, facetMult_coe, hX.triangle_test (finrank_vectorSpan hfull h5)
    (by omega : C.rank + 2 = 5) hF (hCR.trans hRF) (by omega) (by omega) hRR' hCR hCR' hRF hR'F hG
    hG' hRG hR'G' hGF hG'F]
  have h4 := ncard_extremePoints_inter_ridgeNeighbours hX hfull hc h5 h18 hF hA hw hwF hwF' hR
    hR' hR6 hR'6 hRR' hRF hR'F hG hG' hRG hR'G' hGF hG'F
  constructor
  · intro hne
    by_contra hW
    rw [not_nonempty_iff_eq_empty] at hW
    rw [hW, ncard_empty] at h4
    have hI : IsFaceOf ((G : Set E) ∩ G') X := G.isFaceOf.inter G'.isFaceOf
    have hsub : extremePoints ℝ (C : Set E) ⊆ extremePoints ℝ ((G : Set E) ∩ G') := by
      rw [hI.extremePoints_eq]
      intro x hx
      obtain ⟨hxC, hxX⟩ := (mem_extremePoints_iff C).1 hx
      exact ⟨⟨hRG (hCR hxC), hR'G' (hCR' hxC)⟩, hxX⟩
    exact hne ((hI.polytopeSet hX).eq_of_extremePoints_eq (C.isFaceOf.polytopeSet hX)
      (eq_of_subset_of_ncard_le hsub (by omega) (hI.polytopeSet hX).extremePoints_finite).symm)
  · rintro ⟨x, ⟨hx, hxG⟩, hxG'⟩ h
    have hxC : x ∈ (C : Set E) := h ▸ ⟨hxG, hxG'⟩
    exact (pair_notMem hwF hwF' hx).1 (hRF (hCR hxC))

/-- **Source signs (a)**, transitivity: for pairwise distinct ridges `R₁, R₂, R₃` of the
source `F` with six vertices, if the squares `R₁ ∩ R₂` and `R₂ ∩ R₃` have triangular links, so has
`R₁ ∩ R₃`. The omitted pair and the targets are obtained inside: the target of `R₂` contains at
most one of `w, -w`, which then lies in all three targets. -/
theorem facetMult_inter_eq_three_trans [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {R₁ R₂ R₃ : Face X}
    (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (hR₃ : R₃.rank = 4) (hR₁F : R₁ ≤ F) (hR₂F : R₂ ≤ F)
    (hR₃F : R₃ ≤ F) (hR₁6 : (extremePoints ℝ (R₁ : Set E)).ncard = 6)
    (hR₂6 : (extremePoints ℝ (R₂ : Set E)).ncard = 6)
    (hR₃6 : (extremePoints ℝ (R₃ : Set E)).ncard = 6) (h₁₂ : R₁ ≠ R₂) (h₂₃ : R₂ ≠ R₃)
    (h₁₃ : R₁ ≠ R₃) (hq₁₂ : facetMult X ((R₁ : Set E) ∩ R₂) = 3)
    (hq₂₃ : facetMult X ((R₂ : Set E) ∩ R₃) = 3) : facetMult X ((R₁ : Set E) ∩ R₃) = 3 := by
  obtain ⟨-, w, hw, hwF, hwF', -⟩ := exists_omittedPair_of_source hX hc h18 hA
  have hnb : ∀ R : Face X, R.rank = 4 → R ≤ F → ∃ G : Face X, G.rank = 5 ∧ R ≤ G ∧ G ≠ F := by
    intro R hR hRF
    obtain ⟨G, ⟨hG, hRG, hGF⟩, -⟩ :=
      existsUnique_ridge_neighbour hX hfull (by omega) (F := F) (R := R) (by omega) (by omega) hRF
    exact ⟨G, by omega, hRG, hGF⟩
  obtain ⟨G₁, hG₁, hR₁G₁, hG₁F⟩ := hnb R₁ hR₁ hR₁F
  obtain ⟨G₂, hG₂, hR₂G₂, hG₂F⟩ := hnb R₂ hR₂ hR₂F
  obtain ⟨G₃, hG₃, hR₃G₃, hG₃F⟩ := hnb R₃ hR₃ hR₃F
  rw [facetMult_inter_eq_three_iff hX hfull hc h5 h18 hF hA hw hwF hwF' hR₁ hR₂ hR₁6 hR₂6 h₁₂ hR₁F
    hR₂F hG₁ hG₂ hR₁G₁ hR₂G₂ hG₁F hG₂F] at hq₁₂
  rw [facetMult_inter_eq_three_iff hX hfull hc h5 h18 hF hA hw hwF hwF' hR₂ hR₃ hR₂6 hR₃6 h₂₃ hR₂F
    hR₃F hG₂ hG₃ hR₂G₂ hR₃G₃ hG₂F hG₃F] at hq₂₃
  rw [facetMult_inter_eq_three_iff hX hfull hc h5 h18 hF hA hw hwF hwF' hR₁ hR₃ hR₁6 hR₃6 h₁₃ hR₁F
    hR₃F hG₁ hG₃ hR₁G₁ hR₃G₃ hG₁F hG₃F]
  obtain ⟨x, ⟨hx, hx₁⟩, hx₂⟩ := hq₁₂
  obtain ⟨y, ⟨hy, hy₂⟩, hy₃⟩ := hq₂₃
  obtain rfl : x = y :=
    eq_of_mem_pair_inter hc G₂.isFaceOf (coe_ne_of_rank hfull h5 hG₂) ⟨hx, hx₂⟩ ⟨hy, hy₂⟩
  exact ⟨x, ⟨hx, hx₁⟩, hy₃⟩

end CentralAt

end KalaiD5
