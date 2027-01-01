/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Geometry.ApexEdges
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Geometry.Stacking.Counts
public import LeanPool.KalaiD5.Geometry.Stacking.UnstackFacets
public import LeanPool.KalaiD5.LocalGeometry.SmallFacets
public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder
public import LeanPool.KalaiD5.LocalGeometry.TwoExteriorCounts
public import LeanPool.KalaiD5.LocalGeometry.TypeESignature

/-!
# The polar of a unit facet: a stacking on type `E`

`PolytopeSet.exists_isStacking_typeE_of_signature_two_three_seven_four`: a polytope `H` of dimension
`4` in any real vector space with `(v, u, z, e) = (2, 3, 7, 4)` is obtained by stacking a vertex `w`
on a facet of a polytope of type `E = pyr² (Δ₁ × Δ₁)`; `g = 0` is not assumed. Step 1: `Δ₂ = 1`
gives a square `2`-face `S`. Step 2 (`census`, `exists_apex`): the facets `K₁ ≠ K₂` through `S`
are square pyramids with apices `x`, `y`, the other seven are tetrahedra, and the seventh vertex
`w` lies outside `K₁ ∪ K₂`. Steps 4-5 (`isEdge_of_parity`): `[x, y]` is an edge. Step 3:
the count of remote facets (`two-exterior` part (f)) for `K₁` gives `deg w = 4`. Steps 6-7:
`isStacking_of_simple_vertex`, and
the stacked-on polytope has six vertices and six facets, so type `E` (`combEquiv_typeE_iff`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Set E}

namespace PolytopeSet

/-! ### Helpers -/

/-- The vertices of a face `G` of `H` are the vertices of `H` in `G`. -/
private theorem mem_extremePoints_face {G : Face H} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ H :=
  Iff.of_eq (congrArg (w ∈ ·) G.isFaceOf.extremePoints_eq)

/-- For a face `A` of a polytope `P`, `V(P)` splits into `V(A)` and the vertices outside `A`. -/
private theorem ncard_extremePoints_sdiff {P : Set E} (hP : PolytopeSet P) (A : Face P) :
    (extremePoints ℝ P \ (A : Set E)).ncard + (extremePoints ℝ (A : Set E)).ncard =
      (extremePoints ℝ P).ncard := by
  have h : extremePoints ℝ (A : Set E) = extremePoints ℝ P ∩ A :=
    A.isFaceOf.extremePoints_eq.trans (inter_comm _ _)
  rw [h, add_comm]
  exact ncard_inter_add_ncard_sdiff_eq_ncard _ _ hP.extremePoints_finite

/-- If a face `K` misses two vertices of `H`, they are any two distinct vertices outside `K`. -/
private theorem sdiff_eq_pair (hH : PolytopeSet H) {K : Face H}
    (hK : (extremePoints ℝ (K : Set E)).ncard + 2 = (extremePoints ℝ H).ncard) {a b : E}
    (ha : a ∈ extremePoints ℝ H \ (K : Set E)) (hb : b ∈ extremePoints ℝ H \ (K : Set E))
    (hab : a ≠ b) : extremePoints ℝ H \ (K : Set E) = {a, b} := by
  refine (eq_of_subset_of_ncard_le (insert_subset ha (singleton_subset_iff.2 hb)) ?_
    (hH.extremePoints_finite.subset sdiff_subset)).symm
  have := ncard_extremePoints_sdiff hH K
  rw [ncard_pair hab]
  omega

/-- A face `T` of rank `4` whose vertices lie in a face `K` of rank `4` is `K`: `T = conv V(T)`.
Used for the disjoint-facets count in the cost-three bound. -/
theorem eq_of_extremePoints_subset (hH : PolytopeSet H) {T K : Face H} (hT : T.rank = 4)
    (hK : K.rank = 4) (h : extremePoints ℝ (T : Set E) ⊆ (K : Set E)) : T = K := by
  have hTP : PolytopeSet (T : Set E) := T.isFaceOf.polytopeSet hH
  have hle : T ≤ K := SetLike.coe_subset_coe.1
    (hTP.convexHull_extremePoints ▸ convexHull_min h K.isFaceOf.convex)
  exact hle.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hH hlt; omega

/-- Nonnegative integers summing to `2`, two of them positive: those two are `1`, the rest `0`. -/
private theorem sum_eq_two {α : Type*} [Fintype α] {f : α → ℤ}
    (hf : ∀ c, 0 ≤ f c) (hs : ∑ c, f c = 2) {a b : α} (hab : a ≠ b) (ha : 1 ≤ f a)
    (hb : 1 ≤ f b) : f a = 1 ∧ f b = 1 ∧ ∀ c, c = a ∨ c = b ∨ f c = 0 := by
  classical
  have key : ∀ s : Finset α, ∑ c ∈ s, f c ≤ 2 := fun s ↦
    hs ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun c _ _ ↦ hf c
  have h2 : f a + f b ≤ 2 := Finset.sum_pair (f := f) hab ▸ key {a, b}
  refine ⟨by omega, by omega, fun c ↦ or_iff_not_imp_left.2 fun hca ↦
    or_iff_not_imp_left.2 fun hcb ↦ ?_⟩
  have h3 := key {c, a, b}
  rw [Finset.sum_insert (by simp [hca, hcb]), Finset.sum_pair hab] at h3
  linarith [hf c]

/-! ### Steps 2, 4, 5: the census, the apices and the edge `[x, y]` -/

/-- **Step 2, the census**: if `∑_R (f₀(R) - 4) = 2` over the faces `R` of rank `4`, and `K₁ ≠ K₂`
are faces of rank `4` above a face `S` of rank `3` with four vertices, then `f₀(K₁) = f₀(K₂) = 5`
and `f₀(R) = 4` for the other `R`: `f₀(R) ≥ 4`, and `f₀(K) ≥ 5` if `S ≤ K` (no tetrahedral `K`). -/
private theorem census (hH : PolytopeSet H)
    (hsum : ∑ᶠ R : {R : Face H // R.rank = 4},
      (((extremePoints ℝ ((R : Face H) : Set E)).ncard : ℤ) - 4) = 2)
    {S K₁ K₂ : Face H} (hS : S.rank = 3) (hS4 : (extremePoints ℝ (S : Set E)).ncard = 4)
    (hK₁ : K₁.rank = 4) (hK₂ : K₂.rank = 4) (hne : K₁ ≠ K₂) (hSK₁ : S ≤ K₁) (hSK₂ : S ≤ K₂) :
    (extremePoints ℝ (K₁ : Set E)).ncard = 5 ∧ (extremePoints ℝ (K₂ : Set E)).ncard = 5 ∧
      ∀ R : Face H, R.rank = 4 → R = K₁ ∨ R = K₂ ∨ (extremePoints ℝ (R : Set E)).ncard = 4 := by
  classical
  have := hH.finite_face
  have := Fintype.ofFinite {R : Face H // R.rank = 4}
  have hge : ∀ R : Face H, R.rank = 4 → 4 ≤ (extremePoints ℝ (R : Set E)).ncard := fun R hR ↦ by
    have hRP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hH
    have h := hRP.finrank_vectorSpan_add_one_le_ncard (R.nonempty_of_rank_eq_add_one hR)
    rwa [R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR] at h
  have hge5 : ∀ K : Face H, K.rank = 4 → S ≤ K →
      1 ≤ ((extremePoints ℝ (K : Set E)).ncard : ℤ) - 4 := fun K hK hSK ↦ by
    by_contra h
    have hn : (extremePoints ℝ (K : Set E)).ncard = finrank ℝ (vectorSpan ℝ (K : Set E)) + 1 := by
      have := hge K hK; rw [K.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK]; omega
    have h3 : (extremePoints ℝ (S : Set E)).ncard = 3 :=
      ((K.isFaceOf.polytopeSet hH).ncard_extremePoints_face_eq_rank hn
        ⟨S, S.isFaceOf.of_subset K.isFaceOf (SetLike.coe_subset_coe.2 hSK)⟩).trans hS
    omega
  rw [finsum_eq_sum_of_fintype] at hsum
  obtain ⟨h1, h2, h0⟩ := sum_eq_two (f := fun R : {R : Face H // R.rank = 4} ↦
      ((extremePoints ℝ ((R : Face H) : Set E)).ncard : ℤ) - 4)
    (fun R ↦ by have := hge R.val R.property; omega) hsum (a := ⟨K₁, hK₁⟩) (b := ⟨K₂, hK₂⟩)
    (fun h ↦ hne (congrArg Subtype.val h)) (hge5 K₁ hK₁ hSK₁) (hge5 K₂ hK₂ hSK₂)
  refine ⟨by simp only at h1; omega, by simp only at h2; omega, fun R hR ↦ ?_⟩
  rcases h0 ⟨R, hR⟩ with h | h | h
  exacts [Or.inl (congrArg Subtype.val h), Or.inr (Or.inl (congrArg Subtype.val h)),
    Or.inr (Or.inr (by simp only at h; omega))]

/-- **Step 2, the apex**: a face `G` with five vertices over a face `B ≤ G` with four vertices has
exactly one vertex `p` outside `B`, adjacent to all of `V(B)` (the apex-edges lemma in `G`). -/
private theorem exists_apex (hH : PolytopeSet H) {G B : Face H}
    (hG5 : (extremePoints ℝ (G : Set E)).ncard = 5)
    (hB4 : (extremePoints ℝ (B : Set E)).ncard = 4) (hBG : B ≤ G) :
    ∃ p, (p ∈ (G : Set E) ∧ p ∈ extremePoints ℝ H ∧ p ∉ (B : Set E)) ∧
      extremePoints ℝ (G : Set E) \ (B : Set E) = {p} ∧
      ∀ b ∈ extremePoints ℝ (B : Set E), IsEdge H p b := by
  have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hH
  have hBG' : (B : Set E) ⊆ G := SetLike.coe_subset_coe.2 hBG
  let B' : Face (G : Set E) := ⟨B, B.isFaceOf.of_subset G.isFaceOf hBG'⟩
  have h : (extremePoints ℝ (G : Set E) \ (B : Set E)).ncard +
      (extremePoints ℝ (B : Set E)).ncard = (extremePoints ℝ (G : Set E)).ncard :=
    ncard_extremePoints_sdiff hGP B'
  obtain ⟨p, hp⟩ := ncard_eq_one.1 (show (extremePoints ℝ (G : Set E) \ (B : Set E)).ncard = 1 by
    omega)
  have hpG : p ∈ extremePoints ℝ (G : Set E) \ (B : Set E) := by rw [hp]; rfl
  exact ⟨p, ⟨(mem_extremePoints_face.1 hpG.1).1, (mem_extremePoints_face.1 hpG.1).2, hpG.2⟩, hp,
    fun b hb ↦ (isEdge_face_iff G (extremePoints_subset hpG.1) (hBG' (extremePoints_subset hb))).1
      (isEdge_of_diff_eq_singleton hGP B' hp hb)⟩

/-- **Steps 4-5**: let `H` have nine faces of rank `4`: `K₁ ≠ K₂` with five vertices and the others
with four, and let `V(H) \ K₁ = {y, w}`, `V(H) \ K₂ = {x, w}`, `x ≠ y`. Then `[x, y]` is an edge: a
tetrahedron `T ∌ w` contains `y` (else `T = K₁`) and `x`, and `[x, y]` is an edge of the simplex
`T`; if all seven tetrahedra contain `w`, the parity `even_natCard_tetrahedra_add_apices` fails. -/
private theorem isEdge_of_parity (hH : PolytopeSet H) (h4 : finrank ℝ (vectorSpan ℝ H) = 4)
    (hf3 : Nat.card {G : Face H // G.rank = 4} = 9) {K₁ K₂ : Face H} (hK₁ : K₁.rank = 4)
    (hK₂ : K₂.rank = 4) (hne : K₁ ≠ K₂) (h5₁ : (extremePoints ℝ (K₁ : Set E)).ncard = 5)
    (h5₂ : (extremePoints ℝ (K₂ : Set E)).ncard = 5)
    (hT : ∀ R : Face H, R.rank = 4 → R = K₁ ∨ R = K₂ ∨ (extremePoints ℝ (R : Set E)).ncard = 4)
    {x y w : E} (hxy : x ≠ y) (hwV : w ∈ extremePoints ℝ H) (hwK₁ : w ∉ (K₁ : Set E))
    (hwK₂ : w ∉ (K₂ : Set E)) (hext₁ : extremePoints ℝ H \ (K₁ : Set E) = {y, w})
    (hext₂ : extremePoints ℝ H \ (K₂ : Set E) = {x, w}) : IsEdge H x y := by
  have := hH.finite_face
  by_contra hxy'
  -- Step 4: every tetrahedron contains `w`
  have hmem : ∀ T : Face H, T.rank = 4 → (extremePoints ℝ (T : Set E)).ncard = 4 →
      w ∈ (T : Set E) := by
    intro T hT4 h4T
    by_contra hwT
    have hsub : ∀ {K : Face H} {a : E}, K.rank = 4 → (extremePoints ℝ (K : Set E)).ncard = 5 →
        extremePoints ℝ H \ (K : Set E) = {a, w} → a ∈ extremePoints ℝ (T : Set E) := by
      intro K a hK hK5 hext
      by_contra haT
      refine absurd (eq_of_extremePoints_subset hH hT4 hK fun v hv ↦ ?_) fun h ↦ by
        rw [h] at h4T
        omega
      obtain ⟨hvT, hvV⟩ := mem_extremePoints_face.1 hv
      by_contra hvK
      rcases (hext ▸ ⟨hvV, hvK⟩ : v ∈ ({a, w} : Set E)) with rfl | rfl
      exacts [haT hv, hwT hvT]
    have hxT := hsub hK₂ h5₂ hext₂
    have hyT := hsub hK₁ h5₁ hext₁
    have hn : (extremePoints ℝ (T : Set E)).ncard = finrank ℝ (vectorSpan ℝ (T : Set E)) + 1 := by
      rw [h4T, T.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hT4]
    exact hxy' ((isEdge_face_iff T (extremePoints_subset hxT) (extremePoints_subset hyT)).1
      ((T.isFaceOf.polytopeSet hH).isEdge_of_ncard_extremePoints_eq hn hxT hyT hxy))
  -- Step 5: the parity at `w`; the facets are `K₁`, `K₂` and seven tetrahedra through `w`
  have hpar := hH.even_natCard_tetrahedra_add_apices h4 (fun G hG ↦ by
    rcases hT G hG with rfl | rfl | h <;> omega) hwV
  have hB : Nat.card {G : Face H // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} = 0 :=
    Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨G, hG, hG5, _, hwG, _⟩ ↦ by
      rcases hT G hG with rfl | rfl | h
      exacts [hwK₁ hwG, hwK₂ hwG, by omega]⟩)
  have hall : {G : Face H | G.rank = 4} = insert K₁ (insert K₂ {G : Face H |
      G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4 ∧ w ∈ (G : Set E)}) := by
    ext G
    refine ⟨fun hG ↦ ?_, ?_⟩
    · rcases hT G hG with rfl | rfl | h
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨hG, h, hmem G hG h⟩)]
    · rintro (rfl | rfl | ⟨hG, -⟩)
      exacts [hK₁, hK₂, hG]
  have hc := congrArg ncard hall
  rw [ncard_insert_of_notMem (by rintro (h | ⟨-, h, -⟩); exacts [hne h, by omega]),
    ncard_insert_of_notMem (by rintro ⟨-, h, -⟩; omega)] at hc
  rw [hB, add_zero, Nat.even_iff] at hpar
  simp only [← Nat.card_coe_set_eq, Set.coe_ofPred] at hc hpar
  omega

/-- **(a)** (Steps 1-7): a polytope `H` of dimension `4` with `v = 2`, `u = 3`, `z = 7` and
`e = 4` (the signature of the polar of `E₂`) is obtained by stacking a vertex `w` on a facet `G` of
a polytope `Y` of type `E = pyr² (Δ₁ × Δ₁)`; `g = 0` is not assumed. Here `w` is the vertex outside
the two square pyramids over the square `2`-face, a simple vertex in tetrahedra only. -/
theorem exists_isStacking_typeE_of_signature_two_three_seven_four (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4) (hv : vertexSurplus H = 2) (hu : charge H = 3)
    (hz : flagDefect H = 7) (he : facetSurplus H = 4) :
    ∃ (Y G : Set E) (w : E), IsStacking H Y G w ∧
      CombEquiv Y (pyrModel 2 (simplexModel 1 ×ˢ simplexModel 1)) := by
  have hn : (extremePoints ℝ H).ncard = 7 := by rw [vertexSurplus] at hv; omega
  have hf1 : Nat.card {K : Face H // K.rank = 2} = 17 := by rw [charge] at hu; omega
  have hf3 : Nat.card {K : Face H // K.rank = 4} = 9 := by rw [facetSurplus] at he; omega
  -- Step 1: `Δ₂ = 3v - 3e + z = 1 = s + λ`, so there is a square `2`-face `S`
  have hs := hH.twoFaceExcess_eq_squareCount_add_polygonExcess
  rw [hH.twoFaceExcess_eq_of_finrank_eq_four h4, hv, he, hz, squareCount] at hs
  have hl := hH.polygonExcess_eq_zero_or_two_le
  obtain ⟨⟨S, hS, hS4⟩⟩ := (Nat.card_pos_iff.1 (show 0 < Nat.card {C : Face H //
    C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} by omega)).1
  -- Step 2: the facets `K₁ ≠ K₂` through `S`, with `K₁ ∩ K₂ = S`, and their apices `x`, `y`
  obtain ⟨⟨K₁, hSK₁, hK₁⟩, ⟨K₂, hSK₂, hK₂⟩, hne, -⟩ :=
    Nat.card_eq_two_iff.1 (natCard_facets_ge_ridge hH (k := 2) h4 S hS)
  replace hne : K₁ ≠ K₂ := fun h ↦ hne (Subtype.ext h)
  obtain ⟨h5₁, h5₂, hT⟩ := census hH (by
      rw [hH.finsum_ncard_extremePoints_ridges h4, hv, he, hu, hz]; norm_num)
    hS hS4 hK₁ hK₂ hne hSK₁ hSK₂
  have hI := Face.coe_inter_eq_of_rank_eq_add_one hH hSK₁ hSK₂ (by rw [hK₁, hS])
    (by rw [hK₂, hS]) hne
  obtain ⟨x, ⟨hxK₁, hxV, hxS⟩, hx, -⟩ := exists_apex hH h5₁ hS4 hSK₁
  obtain ⟨y, ⟨hyK₂, hyV, hyS'⟩, hy, hyS⟩ := exists_apex hH h5₂ hS4 hSK₂
  have hyK₁ : y ∉ (K₁ : Set E) := fun h ↦ hyS' (hI.le ⟨h, hyK₂⟩)
  have hxK₂ : x ∉ (K₂ : Set E) := fun h ↦ hxS (hI.le ⟨hxK₁, h⟩)
  -- the seventh vertex `w`, outside `K₁ ∪ K₂`
  have h2₁ := ncard_extremePoints_sdiff hH K₁
  obtain ⟨w, ⟨hwV, hwK₁⟩, hwy⟩ := exists_ne_of_one_lt_ncard
    (show 1 < (extremePoints ℝ H \ (K₁ : Set E)).ncard by omega) y
  have hext₁ := sdiff_eq_pair hH (by omega) ⟨hyV, hyK₁⟩ ⟨hwV, hwK₁⟩ hwy.symm
  have hwK₂ : w ∉ (K₂ : Set E) := fun h ↦ hwy (hy ▸ ⟨mem_extremePoints_face.2 ⟨h, hwV⟩,
    fun hwS ↦ hwK₁ (hI.ge hwS).1⟩ : w ∈ ({y} : Set E))
  have hext₂ := sdiff_eq_pair hH (by omega) ⟨hxV, hxK₂⟩ ⟨hwV, hwK₂⟩
    fun h : x = w ↦ hwK₁ (h ▸ hxK₁)
  -- Steps 4-5: `[x, y]` is an edge, so `y` is adjacent to every vertex of `K₁`
  have hxy' := isEdge_of_parity hH h4 hf3 hK₁ hK₂ hne h5₁ h5₂ hT
    (fun h : x = y ↦ hyK₁ (h ▸ hxK₁)) hwV hwK₁ hwK₂ hext₁ hext₂
  have hyK : ∀ a ∈ extremePoints ℝ (K₁ : Set E), IsEdge H y a := fun a ha ↦ by
    by_cases haS : a ∈ (S : Set E)
    · exact hyS a (mem_extremePoints_face.2 ⟨haS, (mem_extremePoints_face.1 ha).2⟩)
    · obtain rfl : a = x := (hx ▸ ⟨ha, haS⟩ : a ∈ ({x} : Set E))
      exact hxy'.symm
  -- Step 3: `deg w = 4`, by the remote-facet count (part (f)) for `K₁`, with `f₁(K₁) = 8`
  have hK₁P : PolytopeSet (K₁ : Set E) := K₁.isFaceOf.polytopeSet hH
  have h3₁ := K₁.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hK₁
  have hf1K₁ : Nat.card {L : Face (K₁ : Set E) // L.rank = 2} = 8 := by
    refine (five_vertex_counts hK₁P h3₁ h5₁).1.elim (·.1) fun h ↦ ?_
    have h3 : (extremePoints ℝ (S : Set E)).ncard = 3 :=
      hK₁P.ncard_extremePoints_twoFace_eq_three_of_nine h3₁ h5₁ h.1
        (C := ⟨S, S.isFaceOf.of_subset K₁.isFaceOf (SetLike.coe_subset_coe.2 hSK₁)⟩) hS
    omega
  have hdeg : Nat.card {G : Face H // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ H) := by
    have hcount := natCard_edges_two_exterior hH h4 hK₁ hwy.symm hext₁
    rw [hf1, hf1K₁, h5₁] at hcount
    set U := {a ∈ extremePoints ℝ (K₁ : Set E) | IsEdge H y a ∧ IsEdge H w a}
    have hN : {u | IsEdge H w u} = insert y U := by
      refine Subset.antisymm (fun u hu ↦ ?_)
        (insert_subset (isEdge_of_two_exterior hH h4 hK₁ hwy.symm hext₁).symm fun a ha ↦ ha.2.2)
      have huV := IsEdge.mem_extremePoints_right hu
      by_cases huK : u ∈ (K₁ : Set E)
      · have hu' := mem_extremePoints_face.2 ⟨huK, huV⟩
        exact Or.inr ⟨hu', hyK u hu', hu⟩
      · rcases (hext₁ ▸ ⟨huV, huK⟩ : u ∈ ({y, w} : Set E)) with rfl | rfl
        exacts [mem_insert _ _, absurd rfl (isEdge_iff_isFaceOf_segment.1 hu).1]
    have hUfin : U.Finite := hK₁P.extremePoints_finite.subset (sep_subset _ _)
    rw [h4, hH.natCard_edges_mem_eq_ncard_isEdge hwV, hN,
      ncard_insert_of_notMem (s := U) (fun h ↦ hyK₁ (extremePoints_subset h.1)) hUfin]
    omega
  -- Step 6: unstacking `w`, as every facet at `w` has four vertices, so it is a simplex
  have hst := isStacking_of_simple_vertex hH (by rw [hn, h4]; omega) hwV hdeg fun G hG hwG ↦ by
    rw [h4] at hG
    have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hH
    obtain ⟨s, -, hs⟩ := hGP.exists_affineSimplex_of_ncard_extremePoints_eq (by
      rcases hT G hG with rfl | rfl | hG4
      exacts [absurd hwG hwK₁, absurd hwG hwK₂,
        by rw [hG4, G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG]])
    exact ⟨_, s, hs.symm⟩
  -- Step 7: `Y` has dimension `4`, six vertices and `9 - 4 + 1 = 6` facets
  refine ⟨_, _, w, hst, ?_⟩
  have h4Y : finrank ℝ (vectorSpan ℝ (convexHull ℝ (extremePoints ℝ H \ {w}))) = 4 :=
    hst.finrank_vectorSpan_eq ▸ h4
  have hnY := hst.ncard_extremePoints (by omega)
  have hfY := hst.natCard_rank_eq 4
  rw [h4Y] at hfY
  norm_num [Nat.choose] at hfY
  exact (hst.polytopeSet.combEquiv_typeE_iff h4Y).2
    ⟨by rw [vertexSurplus]; omega, by rw [facetSurplus]; omega⟩

end PolytopeSet

end KalaiD5
