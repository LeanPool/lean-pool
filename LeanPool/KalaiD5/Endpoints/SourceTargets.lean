/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceGeometry

/-!
# Selected QP ridges and their targets

Notation: `mk = Quotient.mk _`, `A = simplexModel 3 ×ˢ simplexModel 1` and
`f₀ K = (extremePoints ℝ (K : Set E)).ncard`. `X` is a full-dimensional five-polytope centred at
`0` with `f₀ X = 18`, and `𝒜` is a selection of source pairs.

* `selectedQP 𝒜`: the selected QP target edges `{Y, -Y}` (source squares (d)); their number
  is `D`. `qpTargets 𝒜`: their target nodes, the pairs of facets through a lift of such an edge;
  their number is `K`.
* (a) `CentralAt.ncard_selectedQP_eq`: `D = |𝒪₃|`, by the bijection between the triangular
  source-square orbits and the selected QP target edges (Step 1), so `D ≤ a₀` by
  `CentralAt.squareMult_eq_one_of_orbitFacetMult_eq_three` (triangular orbits are private).
* (b) `CentralAt.qpTargets_eligible`: every target node is not a source pair, and each of its
  facets has at least seven vertices, a ridge with six vertices and a ridge with five vertices
  (Step 2, last sentence); `CentralAt.ncard_extremePoints_of_mem_selectedQP`: every lift of a
  selected edge has five vertices. The count `D ≤ C(K, 2)`, `CentralAt.ncard_selectedQP_le_choose`,
  is in `KalaiD5.Endpoints.SourceTargets2`.

All counts are natural-number cardinalities; there is no subtraction.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Definitions (source squares (d)) -/

/-- **Source squares (d)**: the *selected QP target edges* of a selection `𝒜` of source
pairs, the antipodal pairs `{Y, -Y}` of the *selected QP ridges* `Y`: ridges through a square `C`
(a `2`-face with four vertices) of a facet `F` of a selected pair, such that `q_C = 3`
(`facetMult`) and `Y ⊄ F`. Their number is `D` of source ledger. -/
def selectedQP (𝒜 : Set (AntipodalPairs X 5)) : Set (AntipodalPairs X 4) :=
  {ρ | ∃ Y : {Y : Face X // Y.rank = 4}, Quotient.mk _ Y = ρ ∧
    ∃ F : {F : Face X // F.rank = 5}, Quotient.mk _ F ∈ 𝒜 ∧
      ∃ C : Face X, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ C ≤ F.val ∧
        facetMult X (C : Set E) = 3 ∧ C ≤ Y.val ∧ ¬ Y.val ≤ F.val}

/-- **Source squares (d)**: the *target nodes* of a selection `𝒜`, the facet pairs `{G, -G}`
such that `G` contains a lift of a selected QP target edge (`selectedQP`). Their number is `K` of
source ledger. -/
def qpTargets (𝒜 : Set (AntipodalPairs X 5)) : Set (AntipodalPairs X 5) :=
  {π | ∃ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π ∧
    ∃ Y : {Y : Face X // Y.rank = 4}, Quotient.mk _ Y ∈ selectedQP 𝒜 ∧ Y.val ≤ G.val}

/-! ### Private helpers -/

/-- Two sets related by a relation that is total and single-valued in both directions have the
same number of elements. -/
private theorem ncard_eq_of_rel {α β : Type*} {s : Set α} {t : Set β} (r : α → β → Prop)
    (h₁ : ∀ a ∈ s, ∃ b ∈ t, r a b) (h₂ : ∀ b ∈ t, ∃ a ∈ s, r a b)
    (h₃ : ∀ a a' b, r a b → r a' b → a = a') (h₄ : ∀ a b b', r a b → r a b' → b = b') :
    s.ncard = t.ncard := by
  refine Set.ncard_congr (fun a ha ↦ (h₁ a ha).choose) (fun a ha ↦ (h₁ a ha).choose_spec.1)
    (fun a a' ha ha' h ↦ h₃ a a' _ (h₁ a ha).choose_spec.2
      (by rw [h]; exact (h₁ a' ha').choose_spec.2))
    fun b hb ↦ ?_
  obtain ⟨a, ha, hab⟩ := h₂ b hb
  exact ⟨a, ha, h₄ a _ _ (h₁ a ha).choose_spec.2 hab⟩

/-- Two members of one antipodal pair are equal or antipodal. -/
private theorem coe_eq_or_eq_neg {k : ℕ} {G H : {G : Face X // G.rank = k}}
    (h : Quotient.mk (antipodalSetoid X k) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- Faces that are equal or antipodal lie in one antipodal pair. -/
private theorem mk_eq_of_coe {k : ℕ} {G H : {G : Face X // G.rank = k}}
    (h : (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E)) :
    Quotient.mk (antipodalSetoid X k) G = Quotient.mk _ H :=
  (Quotient.sound h).symm

/-- If lifts `Y'` of `{Y, -Y}` and `G'` of `{G, -G}` satisfy `Y' ⊆ G'`, then `Y ⊆ G` or
`-Y ⊆ G`. -/
private theorem subset_or_neg_subset {k l : ℕ} {Y Y' : {Y : Face X // Y.rank = k}}
    {G G' : {G : Face X // G.rank = l}}
    (hY : Quotient.mk (antipodalSetoid X k) Y' = Quotient.mk _ Y)
    (hG : Quotient.mk (antipodalSetoid X l) G' = Quotient.mk _ G) (h : Y'.val ≤ G'.val) :
    (Y.val : Set E) ⊆ G.val ∨ -(Y.val : Set E) ⊆ G.val := by
  change (Y'.val : Set E) ⊆ G'.val at h
  rcases coe_eq_or_eq_neg hY with hY | hY <;> rcases coe_eq_or_eq_neg hG with hG | hG <;>
    rw [hY, hG] at h
  · exact Or.inl h
  · exact Or.inr (by simpa using neg_subset_neg.2 h)
  · exact Or.inr h
  · exact Or.inl (neg_subset_neg.1 h)

namespace CentralAt

/-- The antipode `-G` of a face of rank `k` of a set centred at `0`. -/
private def negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    {G : Face X // G.rank = k} :=
  ⟨⟨-(G.val : Set E), hc.isFaceOf_neg G.val.isFaceOf⟩,
      (Face.rank_eq_of_coe_eq_neg rfl).trans G.property⟩

@[simp]
private theorem coe_negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    ((negRk hc G).val : Set E) = -(G.val : Set E) :=
  rfl

private theorem mk_negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    Quotient.mk (antipodalSetoid X k) (negRk hc G) = Quotient.mk _ G :=
  Quotient.sound (Or.inr (neg_neg _).symm)

private theorem ncard_negRk (hc : CentralAt 0 X) {k : ℕ} (G : {G : Face X // G.rank = k}) :
    (extremePoints ℝ ((negRk hc G).val : Set E)).ncard =
        (extremePoints ℝ (G.val : Set E)).ncard := by
  rw [coe_negRk, extremePoints_neg, ncard_neg]

/-! ### Triangular source-square links (source triangles (a)-(d)) -/

/-- A *QP triple* `(F, C, Y)`: `F` is a source (a facet of type `A`), `C` a square of `F` with
`q_C = 3`, and `Y` a ridge through `C` not contained in `F`. -/
private def IsQPTriple (F : {F : Face X // F.rank = 5}) (C : {C : Face X // C.rank = 3})
    (Y : {Y : Face X // Y.rank = 4}) : Prop :=
  CombEquiv (F.val : Set E) (simplexModel 3 ×ˢ simplexModel 1) ∧
    (extremePoints ℝ (C.val : Set E)).ncard = 4 ∧ C.val ≤ F.val ∧ facetMult X (C.val : Set E) = 3 ∧
      C.val ≤ Y.val ∧ ¬ Y.val ≤ F.val

/-- A selected QP target edge is the pair of the ridge of a QP triple with a selected source. -/
private theorem mem_selectedQP_iff {𝒜 : Set (AntipodalPairs X 5)}
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) {ρ : AntipodalPairs X 4} :
    ρ ∈ selectedQP 𝒜 ↔ ∃ F C Y, Quotient.mk _ F ∈ 𝒜 ∧ IsQPTriple F C Y ∧ Quotient.mk _ Y = ρ := by
  constructor
  · rintro ⟨Y, rfl, F, hF, C, hC, hC4, hCF, hq, hCY, hYF⟩
    exact ⟨F, ⟨C, hC⟩, Y, hF, ⟨(isSourcePair_mk_iff F).1 (h𝒜 _ hF), hC4, hCF, hq, hCY, hYF⟩, rfl⟩
  · rintro ⟨F, C, Y, hF, ⟨-, hC4, hCF, hq, hCY, hYF⟩, rfl⟩
    exact ⟨Y, rfl, F, hF, C.val, C.property, hC4, hCF, hq, hCY, hYF⟩

/-- The negative `(-F, -C, -Y)` of a QP triple is a QP triple. -/
private theorem IsQPTriple.neg (hc : CentralAt 0 X) {F : {F : Face X // F.rank = 5}}
    {C : {C : Face X // C.rank = 3}} {Y : {Y : Face X // Y.rank = 4}} (h : IsQPTriple F C Y) :
    IsQPTriple (negRk hc F) (negRk hc C) (negRk hc Y) := by
  obtain ⟨hA, hC4, hCF, hq, hCY, hYF⟩ := h
  refine ⟨combEquiv_neg hA, (ncard_negRk hc C).trans hC4, neg_subset_neg.2 hCF, ?_,
    neg_subset_neg.2 hCY, fun h ↦ hYF (neg_subset_neg.1 h)⟩
  change facetMult X (-(C.val : Set E)) = 3
  rw [hc.facetMult_neg, hq]

/-- **Source triangles (a)**: for a square `C` of a source `F` with `q_C = 3`, some ridge
`Y ⊇ C` is not contained in `F`, it is the only one, and every facet `H ≠ F` through `C` contains
one of the two six-vertex ridges between `C` and `F` (nine pair source (b)). -/
private theorem exists_qpRidge (hX : PolytopeSet X) (hfull : FullDim X) (h5 : finrank ℝ E = 5)
    {F C : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F)
    (hq : facetMult X (C : Set E) = 3) :
    ∃ Y : Face X, Y.rank = 4 ∧ C ≤ Y ∧ ¬ Y ≤ F ∧
      (∀ R : Face X, R.rank = 4 → C ≤ R → ¬ R ≤ F → R = Y) ∧
      ∀ H : Face X, H.rank = 5 → C ≤ H → H ≠ F →
        ∃ R : Face X, R.rank = 4 ∧ R ≤ H ∧ (extremePoints ℝ (R : Set E)).ncard = 6 := by
  obtain ⟨P, P', hPP', hP, hP', hCP, hCP', hPF, hP'F, h6, h6', -, -, -⟩ :=
    hX.exists_prismRidges_of_square hF hA hC hC4 hCF
  obtain ⟨G, ⟨hG, hPG, hGF⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega) (F := F)
    (R := P) (by omega) (by omega) hPF
  obtain ⟨G', ⟨hG', hP'G', hG'F⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega) (F := F)
    (R := P') (by omega) (by omega) hP'F
  have hdim : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  obtain ⟨Y, hY, hYGG, hYF, hall, huniq⟩ := hX.exists_qpRidge_of_natCard_facets_eq_three hdim
    (by omega : C.rank + 2 = 5) hF hCF (by omega : P.rank + 1 = 5) (by omega : P'.rank + 1 = 5)
    hPP' hCP hCP' hPF hP'F (by omega) (by omega) hPG hP'G' hGF hG'F
    ((facetMult_coe C).symm.trans hq)
  have hCY : C ≤ Y := fun x hx ↦ show x ∈ (Y : Set E) from hYGG ▸
    (⟨hCP.trans hPG hx, hCP'.trans hP'G' hx⟩ : x ∈ (G : Set E) ∩ G')
  refine ⟨Y, by omega, hCY, hYF, fun R hR ↦ huniq R (by omega), fun H hH hCH hHF ↦ ?_⟩
  rcases hall H hH hCH with h | h | h
  · exact absurd h hHF
  · exact ⟨P, hP, by rw [h]; exact hPG, h6⟩
  · exact ⟨P', hP', by rw [h]; exact hP'G', h6'⟩

/-- **Source triangles (b)**: the ridge of a QP triple has five vertices. -/
private theorem IsQPTriple.ncard_ridge (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F : {F : Face X // F.rank = 5}} {C : {C : Face X // C.rank = 3}}
    {Y : {Y : Face X // Y.rank = 4}} (h : IsQPTriple F C Y) :
    (extremePoints ℝ (Y.val : Set E)).ncard = 5 :=
  ncard_extremePoints_qpRidge hX hfull hc h5 h18 F.property h.1 C.property h.2.1 h.2.2.1 h.2.2.2.1
      Y.property
    h.2.2.2.2.1 h.2.2.2.2.2

/-- **Source triangles (a), (c)**: two QP triples with the same square have the same source
(`F` is the only source through `C`) and the same ridge. -/
private theorem IsQPTriple.eq_of_square_eq (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F F' : {F : Face X // F.rank = 5}} {C C' : {C : Face X // C.rank = 3}}
    {Y Y' : {Y : Face X // Y.rank = 4}} (h : IsQPTriple F C Y) (h' : IsQPTriple F' C' Y')
    (hC : C'.val = C.val) :
    F'.val = F.val ∧ Y'.val = Y.val := by
  obtain ⟨hA, hC4, hCF, hq, hCY, hYF⟩ := h
  obtain ⟨hA', -, hC'F', -, hC'Y', hY'F'⟩ := h'
  rw [hC] at hC'F' hC'Y'
  have hF := eq_of_combEquiv_of_facetMult_eq_three hX hfull hc h5 h18 F.property hA C.property hC4
      hCF hq F'.property
    hC'F' hA'
  obtain ⟨Y₀, -, -, -, huniq, -⟩ := exists_qpRidge hX hfull h5 F.property hA C.property hC4 hCF hq
  rw [hF] at hY'F'
  exact ⟨hF, (huniq _ Y'.property hC'Y' hY'F').trans (huniq _ Y.property hCY hYF).symm⟩

/-- **Source triangles (a), (c)**, up to sign: if the squares of two QP triples are equal
or antipodal, so are their ridges. -/
private theorem IsQPTriple.coe_eq_or_eq_neg_of_square (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F F' : {F : Face X // F.rank = 5}} {C C' : {C : Face X // C.rank = 3}}
    {Y Y' : {Y : Face X // Y.rank = 4}} (h : IsQPTriple F C Y) (h' : IsQPTriple F' C' Y')
    (hC : (C'.val : Set E) = C.val ∨ (C'.val : Set E) = -(C.val : Set E)) :
    (Y'.val : Set E) = Y.val ∨ (Y'.val : Set E) = -(Y.val : Set E) := by
  rcases hC with hC | hC
  · exact Or.inl (by rw [(h.eq_of_square_eq hX hfull hc h5 h18 h' (SetLike.coe_injective hC)).2])
  · have := (h.eq_of_square_eq hX hfull hc h5 h18 (h'.neg hc)
      (SetLike.coe_injective (by rw [coe_negRk, hC, neg_neg]))).2
    exact Or.inr (by rw [← this, coe_negRk, neg_neg])

/-- **Source triangles (d)**: if the ridges of two QP triples `(F₁, C₁, Y₁)` and
`(F₂, C₂, Y₂)` are equal or antipodal, so are their squares and their sources. Up to negating the
second triple `Y₂ = Y₁`; then `C₁, C₂` are squares in the five-vertex ridge `Y₁`, so `C₂ = C₁`
(source triangles (b)), and `F₂ = F₁` since `F₁` is the only source through `C₁` ((c)). -/
private theorem IsQPTriple.coe_eq_or_eq_neg_of_ridge (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F₁ F₂ : {F : Face X // F.rank = 5}} {C₁ C₂ : {C : Face X // C.rank = 3}}
    {Y₁ Y₂ : {Y : Face X // Y.rank = 4}} (h₁ : IsQPTriple F₁ C₁ Y₁) (h₂ : IsQPTriple F₂ C₂ Y₂)
    (hY : (Y₂.val : Set E) = Y₁.val ∨ (Y₂.val : Set E) = -(Y₁.val : Set E)) :
    ((C₂.val : Set E) = C₁.val ∨ (C₂.val : Set E) = -(C₁.val : Set E)) ∧
      ((F₂.val : Set E) = F₁.val ∨ (F₂.val : Set E) = -(F₁.val : Set E)) := by
  have hY5 := h₁.ncard_ridge hX hfull hc h5 h18
  obtain ⟨hA₁, hC₁4, hC₁F, hq₁, hC₁Y, -⟩ := h₁
  -- the case `Y₂ = Y₁`
  have key : ∀ {F₂ : {F : Face X // F.rank = 5}} {C₂ : {C : Face X // C.rank = 3}}
      {Y₂ : {Y : Face X // Y.rank = 4}}, IsQPTriple F₂ C₂ Y₂ → Y₂.val = Y₁.val →
        C₂.val = C₁.val ∧ F₂.val = F₁.val := by
    intro F₂ C₂ Y₂ h₂ hY
    obtain ⟨hA₂, hC₂4, hC₂F, -, hC₂Y, -⟩ := h₂
    have hC : C₂.val = C₁.val :=
      hX.eq_of_le_of_ncard_eq_four Y₁.property hY5 C₂.property C₁.property hC₂4 hC₁4 (hY ▸
          hC₂Y) hC₁Y
    refine ⟨hC, ?_⟩
    exact eq_of_combEquiv_of_facetMult_eq_three hX hfull hc h5 h18 F₁.property hA₁ C₁.property hC₁4
        hC₁F hq₁
      F₂.property (hC ▸ hC₂F) hA₂
  rcases hY with hY | hY
  · obtain ⟨hC, hF⟩ := key h₂ (SetLike.coe_injective hY)
    exact ⟨Or.inl (by rw [hC]), Or.inl (by rw [hF])⟩
  · obtain ⟨hC, hF⟩ := key (h₂.neg hc) (SetLike.coe_injective (by rw [coe_negRk, hY, neg_neg]))
    exact ⟨Or.inr (by rw [← hC, coe_negRk, neg_neg]), Or.inr (by rw [← hF, coe_negRk, neg_neg])⟩

/-! ### (a): triangular orbits and selected QP target edges -/

/-- **Source ledger (a)**: a triangular source-square orbit is private, `m_σ = 1`. A lift
`C` of `σ` lies in a selected source `F`, and every selected pair containing `σ` has a source
through `C` or through `-C`; by source triangles (c) that source is `F` or `-F`. -/
theorem squareMult_eq_one_of_orbitFacetMult_eq_three (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) {σ : AntipodalPairs X 3}
    (hσ : σ ∈ sourceSquares 𝒜) (hq : orbitFacetMult σ = 3) : squareMult 𝒜 σ = 1 := by
  obtain ⟨π, hπ, C, F, rfl, rfl, hC4, hCF⟩ := hσ
  rw [orbitFacetMult_mk hc] at hq
  have hA := (isSourcePair_mk_iff F).1 (h𝒜 _ hπ)
  refine ncard_eq_one.2 ⟨Quotient.mk _ F,
    eq_singleton_iff_unique_mem.2 ⟨⟨hπ, C, F, rfl, rfl, hC4, hCF⟩, ?_⟩⟩
  rintro _ ⟨hπ', C', F', hC', rfl, -, hC'F'⟩
  have hA' := (isSourcePair_mk_iff F').1 (h𝒜 _ hπ')
  apply mk_eq_of_coe
  rcases coe_eq_or_eq_neg hC' with h | h
  · have h' : C'.val = C.val := SetLike.coe_injective h
    rw [eq_of_combEquiv_of_facetMult_eq_three hX hfull hc h5 h18 F.property hA C.property hC4 hCF hq
        F'.property
      (h' ▸ hC'F') hA']
    exact Or.inl rfl
  · have hneg : C.val ≤ (negRk hc F').val := by
      change (C.val : Set E) ⊆ -(F'.val : Set E)
      rw [← neg_neg (C.val : Set E), ← h]
      exact neg_subset_neg.2 hC'F'
    have := eq_of_combEquiv_of_facetMult_eq_three hX hfull hc h5 h18 F.property hA C.property hC4
        hCF hq
      (negRk hc F').property hneg (combEquiv_neg hA')
    exact Or.inr (by rw [← this, coe_negRk, neg_neg])

/-- **Source ledger (a)**: `D = |𝒪₃|`. The square orbit `σ = {C, -C}` and the edge
`ρ = {Y, -Y}` of a QP triple `(F, C, Y)` with `{F, -F}` selected correspond: every triangular
orbit has such a triple and every selected edge comes from one (source triangles (a));
`σ` determines `ρ` (source triangles (a), (c)) and `ρ` determines `σ`
(source triangles (d)). -/
theorem ncard_selectedQP_eq (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {𝒜 : Set (AntipodalPairs X 5)}
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) :
    (selectedQP 𝒜).ncard = {σ ∈ sourceSquares 𝒜 | orbitFacetMult σ = 3}.ncard := by
  refine ncard_eq_of_rel (fun ρ σ ↦ ∃ F C Y, Quotient.mk _ F ∈ 𝒜 ∧ IsQPTriple F C Y ∧
    Quotient.mk _ Y = ρ ∧ Quotient.mk _ C = σ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    obtain ⟨F, C, Y, hF, h, rfl⟩ := (mem_selectedQP_iff h𝒜).1 hρ
    obtain ⟨-, hC4, hCF, hq, -, -⟩ := id h
    exact ⟨Quotient.mk _ C, ⟨⟨_, hF, C, F, rfl, rfl, hC4, hCF⟩, (orbitFacetMult_mk hc C).trans hq⟩,
      F, C, Y, hF, h, rfl, rfl⟩
  · rintro _ ⟨⟨π, hπ, C, F, rfl, rfl, hC4, hCF⟩, hq⟩
    rw [orbitFacetMult_mk hc] at hq
    have hA := (isSourcePair_mk_iff F).1 (h𝒜 _ hπ)
    obtain ⟨Y, hY, hCY, hYF, -, -⟩ := exists_qpRidge hX hfull h5 F.property hA C.property hC4 hCF hq
    have h : IsQPTriple F C ⟨Y, hY⟩ := ⟨hA, hC4, hCF, hq, hCY, hYF⟩
    exact ⟨_, (mem_selectedQP_iff h𝒜).2 ⟨F, C, _, hπ, h, rfl⟩, F, C, _, hπ, h, rfl, rfl⟩
  · rintro ρ ρ' σ ⟨F, C, Y, -, h, rfl, rfl⟩ ⟨F', C', Y', -, h', rfl, hC⟩
    exact (mk_eq_of_coe (h.coe_eq_or_eq_neg_of_square hX hfull hc h5 h18 h'
      (coe_eq_or_eq_neg hC))).symm
  · rintro ρ σ σ' ⟨F, C, Y, -, h, rfl, rfl⟩ ⟨F', C', Y', -, h', hY, rfl⟩
    exact (mk_eq_of_coe (h.coe_eq_or_eq_neg_of_ridge hX hfull hc h5 h18 h'
      (coe_eq_or_eq_neg hY)).1).symm

/-! ### (b): the targets -/

/-- **Source triangles (b)** for edges: every lift `Y` of a selected QP target edge has five
vertices. -/
theorem ncard_extremePoints_of_mem_selectedQP (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {𝒜 : Set (AntipodalPairs X 5)} (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) {ρ : AntipodalPairs X 4}
    (hρ : ρ ∈ selectedQP 𝒜) (Y : {Y : Face X // Y.rank = 4}) (hY : Quotient.mk _ Y = ρ) :
    (extremePoints ℝ (Y.val : Set E)).ncard = 5 := by
  obtain ⟨F, C, Y₀, -, h, rfl⟩ := (mem_selectedQP_iff h𝒜).1 hρ
  rcases coe_eq_or_eq_neg hY with h' | h'
  · rw [h']
    exact h.ncard_ridge hX hfull hc h5 h18
  · rw [h', extremePoints_neg, ncard_neg]
    exact h.ncard_ridge hX hfull hc h5 h18

/-- **Source ledger (b)**, eligibility of the targets: a target node `π` is not a source
pair, and every facet `G` of `π` has at least seven vertices, a ridge with six vertices and a
ridge with five vertices. Up to sign `G` contains the ridge `Y` of a QP triple `(F, C, Y)`; it is
a facet through `C` other than `F`, so it contains a six-vertex ridge of `F`
(source triangles (a), (b)), and it is not of type `A` (source triangles (c)). -/
theorem qpTargets_eligible (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {𝒜 : Set (AntipodalPairs X 5)}
    (h𝒜 : ∀ π ∈ 𝒜, IsSourcePair π) {π : AntipodalPairs X 5} (hπ : π ∈ qpTargets 𝒜) :
    ¬ IsSourcePair π ∧ ∀ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π →
      7 ≤ (extremePoints ℝ (G.val : Set E)).ncard ∧
        (∃ R : Face X, R.rank = 4 ∧ R ≤ G.val ∧ (extremePoints ℝ (R : Set E)).ncard = 6) ∧
        ∃ Y : Face X, Y.rank = 4 ∧ Y ≤ G.val ∧ (extremePoints ℝ (Y : Set E)).ncard = 5 := by
  obtain ⟨G₀, rfl, Y₀, hY₀, hY₀G₀⟩ := hπ
  obtain ⟨F, C, Y, -, h, hY⟩ := (mem_selectedQP_iff h𝒜).1 hY₀
  -- every lift of `π` contains the ridge of a QP triple
  have key : ∀ G : {G : Face X // G.rank = 5},
      Quotient.mk (antipodalSetoid X 5) G = Quotient.mk _ G₀ →
        ∃ F C Y, IsQPTriple F C Y ∧ Y.val ≤ G.val := by
    intro G hG
    rcases subset_or_neg_subset hY.symm hG.symm hY₀G₀ with h' | h'
    · exact ⟨F, C, Y, h, h'⟩
    · exact ⟨negRk hc F, negRk hc C, negRk hc Y, h.neg hc, h'⟩
  refine ⟨fun hA ↦ ?_, fun G hG ↦ ?_⟩
  · obtain ⟨F, C, Y, ⟨hA', hC4, hCF, hq, hCY, hYF⟩, hYG⟩ := key G₀ rfl
    have := eq_of_combEquiv_of_facetMult_eq_three hX hfull hc h5 h18 F.property hA' C.property hC4
        hCF hq G₀.property
      (hCY.trans hYG) ((isSourcePair_mk_iff G₀).1 hA)
    exact hYF (this ▸ hYG)
  · obtain ⟨F, C, Y, ⟨hA, hC4, hCF, hq, hCY, hYF⟩, hYG⟩ := key G hG
    obtain ⟨-, -, -, -, -, hsix⟩ := exists_qpRidge hX hfull h5 F.property hA C.property hC4 hCF hq
    exact ⟨seven_le_ncard_of_qpRidge_le hX hfull hc h5 h18 F.property hA C.property hC4 hCF hq
        Y.property hCY hYF G.property
      hYG, hsix G.val G.property (hCY.trans hYG) (fun h ↦ hYF (h ▸ hYG)), Y.val, Y.property, hYG,
      ncard_extremePoints_qpRidge hX hfull hc h5 h18 F.property hA C.property hC4 hCF hq Y.property
          hCY hYF⟩

end CentralAt

end KalaiD5
