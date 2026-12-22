/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.Endpoints.PacketRows
public import LeanPool.KalaiD5.LocalGeometry.PrismPacketSignature

/-!
# Exact low-charge carrier blocks

Parts (a)-(d) of the low-charge block.

Notation: `mk = Quotient.mk _`, `A = simplexModel 3 ×ˢ simplexModel 1`,
`Pr = simplexModel 2 ×ˢ simplexModel 1` and `f₀ K = (extremePoints ℝ (K : Set E)).ncard`. `X` is a
full-dimensional five-polytope centred at `0` with `f₀ X = 18`, `F` is a facet of type `A` (a
source) that selects a `K₄` (`SelectsK4`), and `(v, u, z, e, g)` is the signature
(`vertexSurplus`, `charge`, `flagDefect`, `facetSurplus`, `toricG2`), lifted to nodes by
`pairLift` (`pairCharge` for the charge). The star `S(π)` is `CentralAt.star π`.

* (a) `CentralAt.signature_of_target_of_selectsK4`: a target `G ≠ F` through a ridge `R ≤ F` with
  six vertices carries a full prism packet: `R` has type `Pr`
  (`PolytopeSet.combEquiv_prism_of_le_typeA`), each square of `R` lies in a ridge of `G` other than
  `R` with five vertices (`CentralAt.exists_qpMate_of_selectsK4`), and `f₀ G ≤ 9`. If
  `u(G) ≤ 3`, the signature of `G` is `(2, 1, 0, 1, 0)` or `C₈ = (3, 3, 6, 4, 0)`
  (`PolytopeSet.signature_of_prismPacket`).
* (b) `CentralAt.mem_star_of_selectsK4`: if `H, H'` share a ridge `R` with at least five vertices
  and `mk H ∈ S(mk F)`, then `mk H' ∈ S(mk F)`. Up to negation `H` is `F` or a target `G`; then `R`
  contains a square `Q ≤ F`: if `H = F`, `R` has six vertices (`CombEquiv.typeA_ridges`); if
  `H = G`, `R` is the prism of the packet or one of its mates
  (`PolytopeSet.eq_or_exists_square_le_of_prismPacket`). The facets through `Q` are `F` and
  the targets of the two ridges of `F` through `Q` (`PolytopeSet.exists_prismRidges_of_square`,
  `PolytopeSet.exists_qpRidge_of_natCard_facets_eq_three`), whose nodes lie in `S(mk F)`
  (`CentralAt.isPrismAdjacent_mk_iff`).
* (c) `CentralAt.low_charge_block_sums`: the source has signature `(3, 0, 0, 1, 0)`
  (`CombEquiv.signature_typeA`), its four prism neighbours have the signatures of (a), and with `h`
  the number of prism neighbours with `v = 3` the block sums are `(11 + h, 4 + 2h, 6h, 5 + 3h, 0)`.
* (d) `CentralAt.low_charge_block_totals`: at `V < 6` and `t = 5A` the stars of the members of `𝒜`
  are pairwise disjoint five-element sets (`CentralAt.disjoint_star_of_polygonDefect_lt_six`,
  `CentralAt.ncard_star`) that cover all nodes; the nodes that are not source pairs are exactly the
  prism neighbours of the members (`CentralAt.not_isPrismAdjacent_of_selectsK4`), and summing (c)
  over the stars gives `(11A + h, 4A + 2h, 6h, 5A + 3h, 0)`.

The congruences `∑ e ≡ t (mod 3)` and `S ≡ 0 (mod 2)` of (d) are not stated (`omega` at the use
site).

Route notes. In (b) every such `R` contains a square of `F`, and all three facets through that
square have their nodes in `S(mk F)`; so `H' ≠ H` and `H' ≠ -H` need not be shown. In (d) the stars
cover all nodes because their union has `5A = t` elements, counted directly as a finite sum over the
disjoint stars.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- The antipode `-G` of a face of `X`, for `X` centred at `0`. -/
private def negFace (hc : CentralAt 0 X) (G : Face X) : Face X :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

/-- The antipode of a facet. -/
private def negRk (hc : CentralAt 0 X) (G : {G : Face X // G.rank = 5}) :
    {G : Face X // G.rank = 5} :=
  ⟨negFace hc G.1, (Face.rank_eq_of_coe_eq_neg rfl).trans G.2⟩

private theorem mk_negRk (hc : CentralAt 0 X) (G : {G : Face X // G.rank = 5}) :
    Quotient.mk (antipodalSetoid X 5) (negRk hc G) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

/-- Two facets of one antipodal pair are equal or antipodal. -/
private theorem coe_eq_or_eq_neg {G H : {G : Face X // G.rank = 5}}
    (h : Quotient.mk (antipodalSetoid X 5) G = Quotient.mk _ H) :
    (G.1 : Set E) = H.1 ∨ (G.1 : Set E) = -(H.1 : Set E) :=
  Quotient.exact h.symm

/-- A finite sum of a constant over a set. -/
private theorem finsum_mem_const_eq {α : Type*} {s : Set α} (hs : s.Finite) (c : ℤ) :
    ∑ᶠ _ ∈ s, c = (s.ncard : ℤ) * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, ncard_eq_toFinset_card s hs,
    nsmul_eq_mul]

/-- A finite sum of a function that is `b` on the members of `s` with `p` and `a` on the others. -/
private theorem finsum_mem_eq_of_two_values {α : Type*} {s : Set α} (hs : s.Finite)
    (p : α → Prop) {f : α → ℤ} {a b : ℤ} (ha : ∀ x ∈ s, ¬ p x → f x = a)
    (hb : ∀ x ∈ s, p x → f x = b) :
    ∑ᶠ x ∈ s, f x = a * (s.ncard : ℤ) + (b - a) * ((s ∩ {x | p x}).ncard : ℤ) := by
  rw [← finsum_mem_inter_add_sdiff {x | p x} hs,
    finsum_mem_congr rfl (fun x (hx : x ∈ s ∩ {x | p x}) ↦ hb x hx.1 hx.2),
    finsum_mem_congr rfl (fun x (hx : x ∈ s \ {x | p x}) ↦ ha x hx.1 hx.2),
    finsum_mem_const_eq (hs.inter_of_left _),
    finsum_mem_const_eq (hs.subset sdiff_subset)]
  have h := ncard_inter_add_ncard_sdiff_eq_ncard s {x | p x} hs
  have h' : ((s ∩ {x | p x}).ncard : ℤ) + ((s \ {x | p x}).ncard : ℤ) = s.ncard := by
    exact_mod_cast h
  linear_combination a * h'

/-- A ridge `P ≤ F` with six vertices of a source `F` contains a square `Q ≤ F`
(`CombEquiv.typeA_ridges` (c)). -/
private theorem exists_square_le_of_ncard_eq_six (hX : PolytopeSet X) {F P : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hP : P.rank = 4)
    (hPF : P ≤ F) (hP6 : (extremePoints ℝ (P : Set E)).ncard = 6) :
    ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ F ∧ Q ≤ P := by
  obtain ⟨P₀, rfl⟩ := Face.exists_ofFace_eq F P hPF
  have h3 := (CombEquiv.typeA_ridges (F.isFaceOf.polytopeSet hX) hA).2.2.2 P₀ hP hP6
  obtain ⟨⟨⟨C₀, hC₀P, hC₀, hC₀4⟩⟩, -⟩ := Nat.card_pos_iff.1 (by rw [h3]; norm_num)
  exact ⟨F.ofFace C₀, hC₀, hC₀4, C₀.isFaceOf.isExtreme.subset, hC₀P⟩

/-- The target `G` of a ridge `R ≤ F` with six vertices of a source `F` that selects a `K₄`: the
hypotheses of `PolytopeSet.signature_of_prismPacket` for `(G : Set E)`, with `R` as a face of
`G`. -/
private theorem prismPacket_of_target [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hK4 : SelectsK4 F) {R G : Face X} (hR : R.rank = 4) (hRF : R ≤ F)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) (hG : G.rank = 5) (hRG : R ≤ G)
    (hGF : G ≠ F) :
    ∃ R' : Face (G : Set E), G.ofFace R' = R ∧ PolytopeSet (G : Set E) ∧
      finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 ∧ (extremePoints ℝ (G : Set E)).ncard ≤ 9 ∧
      R'.rank = 4 ∧ CombEquiv (R' : Set E) (simplexModel 2 ×ˢ simplexModel 1) ∧
      ∀ Q : Face (G : Set E), Q.rank = 3 → (extremePoints ℝ (Q : Set E)).ncard = 4 → Q ≤ R' →
        ∃ K : Face (G : Set E), K.rank = 4 ∧ Q ≤ K ∧ K ≠ R' ∧
          (extremePoints ℝ (K : Set E)).ncard = 5 := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hGX : (G : Set E) ≠ X := G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega)
  have h9 : (extremePoints ℝ (G : Set E)).ncard ≤ 9 := by
    have h := CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf hX hc G.isFaceOf hGX
    have he : (extremePoints ℝ (G : Set E)).ncard = (extremePoints ℝ G.carrier).ncard := rfl
    omega
  have hRP := hX.combEquiv_prism_of_le_typeA hA hR hRF hR6
  obtain ⟨R', rfl⟩ := Face.exists_ofFace_eq G R hRG
  refine ⟨R', rfl, G.isFaceOf.polytopeSet hX, G.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hG,
    h9, hR, hRP, fun Q hQ hQ4 hQR ↦ ?_⟩
  obtain ⟨Y, hY, hQY, hYG, hYR, hY5⟩ := CentralAt.exists_qpMate_of_selectsK4 hX hfull hc h5 h18
    hF hA hK4 hR hRF hG hRG hGF (C := G.ofFace Q) hQ hQ4 fun x hx ↦ hQR hx
  obtain ⟨Y', rfl⟩ := Face.exists_ofFace_eq G Y hYG
  exact ⟨Y', hY, fun x hx ↦ hQY hx, fun h ↦ hYR (by rw [h]), hY5⟩

/-! ### (a): target signatures -/

/-- **Low-charge block (a)**: let `F` be a source that selects a `K₄`, `R ≤ F` a ridge with
six vertices and `G ≠ F` a facet through `R` with charge at most `3`. Then the signature
`(v, u, z, e, g)` of `G` is `(2, 1, 0, 1, 0)` (seven vertices, type `L`) or `C₈ = (3, 3, 6, 4, 0)`
(eight vertices). -/
theorem CentralAt.signature_of_target_of_selectsK4 [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    {R G : Face X} (hR : R.rank = 4) (hRF : R ≤ F) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hG : G.rank = 5) (hRG : R ≤ G) (hGF : G ≠ F) (hu : charge (G : Set E) ≤ 3) :
    (vertexSurplus (G : Set E) = 2 ∧ charge (G : Set E) = 1 ∧ flagDefect (G : Set E) = 0 ∧
        facetSurplus (G : Set E) = 1 ∧ toricG2 (G : Set E) = 0) ∨
      (vertexSurplus (G : Set E) = 3 ∧ charge (G : Set E) = 3 ∧ flagDefect (G : Set E) = 6 ∧
        facetSurplus (G : Set E) = 4 ∧ toricG2 (G : Set E) = 0) := by
  obtain ⟨R', -, hGP, h4, h9, hR', hRP, hpack⟩ :=
    prismPacket_of_target hX hfull hc h5 h18 hF hA hK4 hR hRF hR6 hG hRG hGF
  exact hGP.signature_of_prismPacket h4 h9 hu hR' hRP hpack

/-! ### (b): a closed block -/

/-- Let `F` be a source that selects a `K₄` and `Q ≤ F` a square. The node of every facet through
`Q` lies in the star of `mk F`: the facets through `Q` are `F` and the targets of the two ridges of
`F` through `Q`. -/
private theorem CentralAt.mk_mem_star_of_square_le (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    {Q H : Face X} (hQ : Q.rank = 3) (hQ4 : (extremePoints ℝ (Q : Set E)).ncard = 4) (hQF : Q ≤ F)
    (hH : H.rank = 5) (hQH : Q ≤ H) :
    Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ ∈
      star (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) := by
  obtain ⟨P, P', hPP', hP, hP', hQP, hQP', hPF, hP'F, h6, h6', -, -, -⟩ :=
    hX.exists_prismRidges_of_square hF hA hQ hQ4 hQF
  obtain ⟨G, ⟨hG, hPG, hGF⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega) (F := F)
    (R := P) (by omega) (by omega) hPF
  obtain ⟨G', ⟨hG', hP'G', hG'F⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega) (F := F)
    (R := P') (by omega) (by omega) hP'F
  replace hG : G.rank = 5 := by omega
  replace hG' : G'.rank = 5 := by omega
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  obtain ⟨-, -, -, -, hall, -⟩ := hX.exists_qpRidge_of_natCard_facets_eq_three hd
    (by omega : Q.rank + 2 = 5) hF hQF (by omega : P.rank + 1 = 5) (by omega : P'.rank + 1 = 5)
    hPP' hQP hQP' hPF hP'F hG hG' hPG hP'G' hGF hG'F
    ((facetMult_coe Q).symm.trans (hK4 Q hQ hQ4 hQF))
  rcases hall H hH hQH with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ((isPrismAdjacent_mk_iff hX hfull hc h5 hF _).2
      ⟨P, ⟨H, hH⟩, hP, hPF, h6, hPG, hGF, rfl⟩)
  · exact Or.inr ((isPrismAdjacent_mk_iff hX hfull hc h5 hF _).2
      ⟨P', ⟨H, hH⟩, hP', hP'F, h6', hP'G', hG'F, rfl⟩)

/-- Let `F` be a source that selects a `K₄` and `H` be `F` or a target of `F`, under charge at most
`3` everywhere. A ridge `R ≤ H` with at least five vertices contains a square `Q ≤ F`: if `H = F`,
`R` has six vertices; if `H` is a target, `R` is the prism of its packet or one of its mates. -/
private theorem CentralAt.exists_square_le_of_le [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hK4 : SelectsK4 F) (hu : ∀ G : Face X, G.rank = 5 → charge (G : Set E) ≤ 3) {H R : Face X}
    (hHF : H = F ∨ ∃ P : Face X, P.rank = 4 ∧ P ≤ F ∧ (extremePoints ℝ (P : Set E)).ncard = 6 ∧
      P ≤ H ∧ H ≠ F)
    (hH : H.rank = 5) (hR : R.rank = 4) (hRH : R ≤ H)
    (hR5 : 5 ≤ (extremePoints ℝ (R : Set E)).ncard) :
    ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ F ∧ Q ≤ R := by
  rcases hHF with rfl | ⟨P, hP, hPF, hP6, hPH, hHF⟩
  · obtain ⟨R₀, rfl⟩ := Face.exists_ofFace_eq H R hRH
    have h6 : (extremePoints ℝ (R₀ : Set E)).ncard = 6 := by
      have h5' : 5 ≤ (extremePoints ℝ (R₀ : Set E)).ncard := hR5
      rcases (CombEquiv.typeA_ridges (H.isFaceOf.polytopeSet hX) hA).1 R₀ hR with h | h
      · omega
      · exact h
    exact exists_square_le_of_ncard_eq_six hX hA hR hRH h6
  · obtain ⟨P', hP'P, hGP, h4, h9, hP', hRP, hpack⟩ :=
      prismPacket_of_target hX hfull hc h5 h18 hF hA hK4 hP hPF hP6 hH hPH hHF
    obtain ⟨K, rfl⟩ := Face.exists_ofFace_eq H R hRH
    rcases hGP.eq_or_exists_square_le_of_prismPacket h4 h9 (hu H hH) hP' hRP hpack (K := K) hR hR5
      with rfl | ⟨Q, hQ, hQ4, hQP, hQK⟩
    · rw [hP'P]
      exact exists_square_le_of_ncard_eq_six hX hA hP hPF hP6
    · refine ⟨H.ofFace Q, hQ, hQ4, fun x hx ↦ hPF ?_, fun x hx ↦ hQK hx⟩
      rw [← hP'P]
      exact hQP hx

/-- **Low-charge block (b)**: let `F` be a source that selects a `K₄`, and let every facet
have charge at most `3`. If two facets `H, H'` contain a common ridge `R` with at least five
vertices and the node of `H` lies in the star of `mk F`, then so does the node of `H'`. -/
theorem CentralAt.mem_star_of_selectsK4 [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    (hu : ∀ G : Face X, G.rank = 5 → charge (G : Set E) ≤ 3) {H H' R : Face X}
    (hH : H.rank = 5) (hH' : H'.rank = 5) (hR : R.rank = 4) (hRH : R ≤ H) (hRH' : R ≤ H')
    (hR5 : 5 ≤ (extremePoints ℝ (R : Set E)).ncard)
    (hmem : Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ ∈
      CentralAt.star (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩)) :
    Quotient.mk (antipodalSetoid X 5) ⟨H', hH'⟩ ∈
      CentralAt.star (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) := by
  -- `H` or `-H` is `F` or a target of `F`
  have hcases : (H = F ∨ ∃ P : Face X, P.rank = 4 ∧ P ≤ F ∧
      (extremePoints ℝ (P : Set E)).ncard = 6 ∧ P ≤ H ∧ H ≠ F) ∨
      (negFace hc H = F ∨ ∃ P : Face X, P.rank = 4 ∧ P ≤ F ∧
        (extremePoints ℝ (P : Set E)).ncard = 6 ∧ P ≤ negFace hc H ∧ negFace hc H ≠ F) := by
    rcases hmem with h | h
    · rcases coe_eq_or_eq_neg h with h | h
      · exact Or.inl (Or.inl (SetLike.coe_injective h))
      · refine Or.inr (Or.inl (SetLike.coe_injective ?_))
        change -(H : Set E) = F
        rw [h, neg_neg]
    · obtain ⟨P, G, hP, hPF, hP6, hPG, hGF, hGH⟩ := (isPrismAdjacent_mk_iff hX hfull hc h5 hF _).1 h
      rcases coe_eq_or_eq_neg hGH with h | h
      · have hGH' : G.1 = H := SetLike.coe_injective h
        exact Or.inl (Or.inr ⟨P, hP, hPF, hP6, hGH' ▸ hPG, hGH' ▸ hGF⟩)
      · have hGH' : G.1 = negFace hc H := SetLike.coe_injective h
        exact Or.inr (Or.inr ⟨P, hP, hPF, hP6, hGH' ▸ hPG, hGH' ▸ hGF⟩)
  rcases hcases with hHF | hHF
  · obtain ⟨Q, hQ, hQ4, hQF, hQR⟩ :=
      exists_square_le_of_le hX hfull hc h5 h18 hF hA hK4 hu hHF hH hR hRH hR5
    exact mk_mem_star_of_square_le hX hfull hc h5 hF hA hK4 hQ hQ4 hQF hH' (hQR.trans hRH')
  · have hnR : (negFace hc R).rank = 4 := (Face.rank_eq_of_coe_eq_neg rfl).trans hR
    have hnR5 : 5 ≤ (extremePoints ℝ (negFace hc R : Set E)).ncard := by
      change 5 ≤ (extremePoints ℝ (-(R : Set E))).ncard
      rw [extremePoints_neg, Set.ncard_neg]
      exact hR5
    obtain ⟨Q, hQ, hQ4, hQF, hQR⟩ := exists_square_le_of_le hX hfull hc h5 h18 hF hA hK4 hu hHF
      (negRk hc ⟨H, hH⟩).2 hnR (fun x hx ↦ hRH hx) hnR5
    have h := mk_mem_star_of_square_le hX hfull hc h5 hF hA hK4 hQ hQ4 hQF (negRk hc ⟨H', hH'⟩).2
      (hQR.trans fun x hx ↦ hRH' hx)
    rwa [Subtype.coe_eta, mk_negRk] at h

/-! ### (c): block sums -/

/-- The signature of a prism neighbour of a source that selects a `K₄` (low-charge block (a)), on
nodes. -/
private theorem CentralAt.pairSignature_of_isPrismAdjacent [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18)
    {F : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hK4 : SelectsK4 F) (hu : ∀ G : Face X, G.rank = 5 → charge (G : Set E) ≤ 3)
    {ν : AntipodalPairs X 5} (hν : IsPrismAdjacent (Quotient.mk _ ⟨F, hF⟩) ν) :
    (pairLift vertexSurplus vertexSurplus_neg ν = 2 ∧ pairCharge ν = 1 ∧
        pairLift flagDefect flagDefect_neg ν = 0 ∧ pairLift facetSurplus facetSurplus_neg ν = 1 ∧
        pairLift toricG2 toricG2_neg ν = 0) ∨
      (pairLift vertexSurplus vertexSurplus_neg ν = 3 ∧ pairCharge ν = 3 ∧
        pairLift flagDefect flagDefect_neg ν = 6 ∧ pairLift facetSurplus facetSurplus_neg ν = 4 ∧
        pairLift toricG2 toricG2_neg ν = 0) := by
  obtain ⟨R, G, hR, hRF, hR6, hRG, hGF, rfl⟩ := (isPrismAdjacent_mk_iff hX hfull hc h5 hF _).1 hν
  exact signature_of_target_of_selectsK4 hX hfull hc h5 h18 hF hA hK4 hR hRF hR6 G.2 hRG hGF
    (hu G.1 G.2)

/-- **Low-charge block (c)**: let `F` be a source that selects a `K₄`, and let every facet
have charge at most `3`. With `h` the number of prism neighbours of `mk F` with `v = 3` (the targets
with eight vertices), the sums of `v, u, z, e, g` over the star of `mk F` are `11 + h`, `4 + 2h`,
`6h`, `5 + 3h` and `0`. -/
theorem CentralAt.low_charge_block_sums [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : SelectsK4 F)
    (hu : ∀ G : Face X, G.rank = 5 → charge (G : Set E) ≤ 3) :
    ∑ᶠ ν ∈ CentralAt.star (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩),
        pairLift vertexSurplus vertexSurplus_neg ν =
      11 + ({ν | IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) ν ∧
        pairLift vertexSurplus vertexSurplus_neg ν = 3}.ncard : ℤ) ∧
    ∑ᶠ ν ∈ CentralAt.star (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩), pairCharge ν =
      4 + 2 * ({ν | IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) ν ∧
        pairLift vertexSurplus vertexSurplus_neg ν = 3}.ncard : ℤ) ∧
    ∑ᶠ ν ∈ CentralAt.star (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩),
        pairLift flagDefect flagDefect_neg ν =
      6 * ({ν | IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) ν ∧
        pairLift vertexSurplus vertexSurplus_neg ν = 3}.ncard : ℤ) ∧
    ∑ᶠ ν ∈ CentralAt.star (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩),
        pairLift facetSurplus facetSurplus_neg ν =
      5 + 3 * ({ν | IsPrismAdjacent (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) ν ∧
        pairLift vertexSurplus vertexSurplus_neg ν = 3}.ncard : ℤ) ∧
    ∑ᶠ ν ∈ CentralAt.star (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩),
        pairLift toricG2 toricG2_neg ν = 0 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  set π₀ : AntipodalPairs X 5 := Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩ with hπ₀
  set h : ℤ := ({ν | IsPrismAdjacent π₀ ν ∧
    pairLift vertexSurplus vertexSurplus_neg ν = 3}.ncard : ℤ) with hh
  have hN : ({ν | IsPrismAdjacent π₀ ν} : Set (AntipodalPairs X 5)).ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    exact (prismNeighbours_of_source hX hfull hc h5 h18 hF hA).1
  have hsig := fun ν (hν : IsPrismAdjacent π₀ ν) ↦
    pairSignature_of_isPrismAdjacent hX hfull hc h5 h18 hF hA hK4 hu hν
  -- the source has signature `(3, 0, 0, 1, 0)`
  obtain ⟨-, hv₀, hu₀, hz₀, he₀, hg₀⟩ := CombEquiv.signature_typeA (F.isFaceOf.polytopeSet hX)
    (F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF) hA
  -- a sum over the star, from the source value `c` and the target values `a` (type `L`), `b` (`C₈`)
  have key : ∀ (f : AntipodalPairs X 5 → ℤ) (c a b : ℤ), f π₀ = c →
      (∀ ν, IsPrismAdjacent π₀ ν → pairLift vertexSurplus vertexSurplus_neg ν = 2 → f ν = a) →
      (∀ ν, IsPrismAdjacent π₀ ν → pairLift vertexSurplus vertexSurplus_neg ν = 3 → f ν = b) →
      ∑ᶠ ν ∈ star π₀, f ν = c + 4 * a + (b - a) * h := by
    intro f c a b hc' ha hb
    rw [star, finsum_mem_insert f
      (fun (h : IsPrismAdjacent π₀ π₀) ↦ h.1 rfl) (toFinite _), hc',
      finsum_mem_eq_of_two_values (s := {ν | IsPrismAdjacent π₀ ν}) (toFinite _)
        (fun ν ↦ pairLift vertexSurplus vertexSurplus_neg ν = 3)
        (fun ν hν hne ↦ ha ν hν ((hsig ν hν).elim (fun h ↦ h.1) fun h ↦ absurd h.1 hne))
        (fun ν hν h3 ↦ hb ν hν h3), hN,
      show {ν | IsPrismAdjacent π₀ ν} ∩ {ν | pairLift vertexSurplus vertexSurplus_neg ν = 3} =
        {ν | IsPrismAdjacent π₀ ν ∧ pairLift vertexSurplus vertexSurplus_neg ν = 3} from rfl, ← hh]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [key _ 3 2 3 hv₀ (fun _ _ h ↦ h) (fun _ _ h ↦ h)]
    ring
  · rw [key _ 0 1 3 hu₀ (fun ν hν h2 ↦ ((hsig ν hν).resolve_right fun h ↦ by omega).2.1)
      (fun ν hν h3 ↦ ((hsig ν hν).resolve_left fun h ↦ by omega).2.1)]
    ring
  · rw [key _ 0 0 6 hz₀ (fun ν hν h2 ↦ ((hsig ν hν).resolve_right fun h ↦ by omega).2.2.1)
      (fun ν hν h3 ↦ ((hsig ν hν).resolve_left fun h ↦ by omega).2.2.1)]
    ring
  · rw [key _ 1 1 4 he₀ (fun ν hν h2 ↦ ((hsig ν hν).resolve_right fun h ↦ by omega).2.2.2.1)
      (fun ν hν h3 ↦ ((hsig ν hν).resolve_left fun h ↦ by omega).2.2.2.1)]
    ring
  · rw [key _ 0 0 0 hg₀ (fun ν hν h2 ↦ ((hsig ν hν).resolve_right fun h ↦ by omega).2.2.2.2)
      (fun ν hν h3 ↦ ((hsig ν hν).resolve_left fun h ↦ by omega).2.2.2.2)]
    ring

/-! ### (d): totals -/

/-- **Low-charge block (d)**: let every facet have charge at most `3`, `V < 6`, and let `𝒜` be
a set of source pairs with `t = 5A`. With `h` the number of nodes that are not source pairs and have
`v = 3`, the sums of `v, u, z, e, g` over all nodes are `11A + h`, `S = 4A + 2h`, `6h`, `5A + 3h`
and `0`. -/
theorem CentralAt.low_charge_block_totals [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18)
    (hu : ∀ G : Face X, G.rank = 5 → charge (G : Set E) ≤ 3) (hV : polygonDefect X < 6)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π)
    (ht : Nat.card (AntipodalPairs X 5) = 5 * 𝒜.ncard) :
    ∑ᶠ π : AntipodalPairs X 5, pairLift vertexSurplus vertexSurplus_neg π =
      11 * (𝒜.ncard : ℤ) + ({π : AntipodalPairs X 5 | ¬ IsSourcePair π ∧
        pairLift vertexSurplus vertexSurplus_neg π = 3}.ncard : ℤ) ∧
    chargeSum X =
      4 * (𝒜.ncard : ℤ) + 2 * ({π : AntipodalPairs X 5 | ¬ IsSourcePair π ∧
        pairLift vertexSurplus vertexSurplus_neg π = 3}.ncard : ℤ) ∧
    ∑ᶠ π : AntipodalPairs X 5, pairLift flagDefect flagDefect_neg π =
      6 * ({π : AntipodalPairs X 5 | ¬ IsSourcePair π ∧
        pairLift vertexSurplus vertexSurplus_neg π = 3}.ncard : ℤ) ∧
    ∑ᶠ π : AntipodalPairs X 5, pairLift facetSurplus facetSurplus_neg π =
      5 * (𝒜.ncard : ℤ) + 3 * ({π : AntipodalPairs X 5 | ¬ IsSourcePair π ∧
        pairLift vertexSurplus vertexSurplus_neg π = 3}.ncard : ℤ) ∧
    ∑ᶠ π : AntipodalPairs X 5, pairLift toricG2 toricG2_neg π = 0 := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have hfin : 𝒜.Finite := toFinite _
  have hdisj : 𝒜.PairwiseDisjoint star := fun π hπ π' hπ' hne ↦
    disjoint_star_of_polygonDefect_lt_six hX hfull hc h5 h18 hV (h𝒜 π hπ) (h𝒜 π' hπ') hne
  -- the stars of the members of `𝒜` cover all nodes
  have hU : (⋃ π ∈ 𝒜, star π) = univ := by
    refine eq_of_subset_of_ncard_le (subset_univ _) ?_ (toFinite _)
    have h1 := finsum_mem_const_eq (toFinite (⋃ π ∈ 𝒜, star π)) 1
    rw [finsum_mem_biUnion hdisj hfin fun _ _ ↦ toFinite _,
      finsum_mem_congr rfl fun π hπ ↦ (finsum_mem_const_eq (toFinite (star π)) 1).trans
        (by rw [ncard_star hX hfull hc h5 h18 (h𝒜 π hπ)]),
      finsum_mem_const_eq hfin] at h1
    rw [ncard_univ, ht]
    omega
  -- a sum over all nodes, from the block sums `c + d * h_π` of (c)
  set hb : AntipodalPairs X 5 → ℤ := fun π ↦ ({ν | IsPrismAdjacent π ν ∧
    pairLift vertexSurplus vertexSurplus_neg ν = 3}.ncard : ℤ) with hhb
  have hsum : ∀ (f : AntipodalPairs X 5 → ℤ) (c d : ℤ),
      (∀ π ∈ 𝒜, ∑ᶠ ν ∈ star π, f ν = c + d * hb π) →
      ∑ᶠ π, f π = c * 𝒜.ncard + d * ∑ᶠ π ∈ 𝒜, hb π := by
    intro f c d hf
    rw [← finsum_mem_univ, ← hU, finsum_mem_biUnion hdisj hfin fun _ _ ↦ toFinite _,
      finsum_mem_congr rfl hf, finsum_mem_add_distrib hfin, finsum_mem_const_eq hfin,
      mul_finsum_mem' _ _ hfin]
    ring
  -- the block values of `h` add up to the number of nonsource nodes with `v = 3`
  have hH : ∑ᶠ π ∈ 𝒜, hb π = ({π : AntipodalPairs X 5 | ¬ IsSourcePair π ∧
      pairLift vertexSurplus vertexSurplus_neg π = 3}.ncard : ℤ) := by
    have hset : {π : AntipodalPairs X 5 | ¬ IsSourcePair π ∧
        pairLift vertexSurplus vertexSurplus_neg π = 3} = ⋃ π ∈ 𝒜, {ν | IsPrismAdjacent π ν ∧
          pairLift vertexSurplus vertexSurplus_neg ν = 3} := by
      ext ν
      rw [mem_iUnion₂]
      constructor
      · rintro ⟨hν, h3⟩
        have hν' : ν ∈ ⋃ π ∈ 𝒜, star π := hU ▸ mem_univ ν
        simp only [mem_iUnion, exists_prop] at hν'
        obtain ⟨π, hπ, hνπ⟩ := hν'
        rcases hνπ with rfl | hνπ
        · exact absurd (h𝒜 ν hπ) hν
        · exact ⟨π, hπ, hνπ, h3⟩
      · rintro ⟨π, hπ, hνπ, h3⟩
        refine ⟨fun hs ↦ ?_, h3⟩
        obtain ⟨F, rfl, hA⟩ := h𝒜 π hπ
        exact not_isPrismAdjacent_of_selectsK4 hX hfull hc h5 h18 F.2 hA
          (selectsK4_of_polygonDefect_lt_six hX hfull hc h5 h18 F.2 hA hV) hs
          (fun e ↦ hνπ.1 e.symm) (Or.inl rfl) hνπ.symm
    have h1 := finsum_mem_const_eq (toFinite (⋃ π ∈ 𝒜, {ν | IsPrismAdjacent π ν ∧
      pairLift vertexSurplus vertexSurplus_neg ν = 3})) 1
    rw [finsum_mem_biUnion (hdisj.mono fun π ν
      (hν : ν ∈ {q | IsPrismAdjacent π q ∧ pairLift vertexSurplus vertexSurplus_neg q = 3}) ↦
        Or.inr hν.1) hfin fun _ _ ↦ toFinite _, mul_one] at h1
    rw [hset, ← h1]
    exact finsum_mem_congr rfl fun π _ ↦ by rw [finsum_mem_const_eq (toFinite _), mul_one]
  -- the block sums of (c)
  have hblock : ∀ π ∈ 𝒜, ∑ᶠ ν ∈ star π, pairLift vertexSurplus vertexSurplus_neg ν = 11 + hb π ∧
      ∑ᶠ ν ∈ star π, pairCharge ν = 4 + 2 * hb π ∧
      ∑ᶠ ν ∈ star π, pairLift flagDefect flagDefect_neg ν = 6 * hb π ∧
      ∑ᶠ ν ∈ star π, pairLift facetSurplus facetSurplus_neg ν = 5 + 3 * hb π ∧
      ∑ᶠ ν ∈ star π, pairLift toricG2 toricG2_neg ν = 0 := by
    intro π hπ
    obtain ⟨F, rfl, hA⟩ := h𝒜 π hπ
    exact low_charge_block_sums hX hfull hc h5 h18 F.2 hA
      (selectsK4_of_polygonDefect_lt_six hX hfull hc h5 h18 F.2 hA hV) hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsum _ 11 1 fun π hπ ↦ by rw [(hblock π hπ).1]; ring, hH]
    ring
  · rw [chargeSum, hsum _ 4 2 fun π hπ ↦ (hblock π hπ).2.1, hH]
  · rw [hsum _ 0 6 fun π hπ ↦ by rw [(hblock π hπ).2.2.1]; ring, hH]
    ring
  · rw [hsum _ 5 3 fun π hπ ↦ (hblock π hπ).2.2.2.1, hH]
  · rw [hsum _ 0 0 fun π hπ ↦ by rw [(hblock π hπ).2.2.2.2]; ring]
    ring

end KalaiD5
