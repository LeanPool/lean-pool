/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CombModelCounts
public import LeanPool.KalaiD5.Geometry.FaceProd
public import LeanPool.KalaiD5.Geometry.SimplexFaces

/-!
# Facets and vertices of a polytope of type `Δ_p × Δ_q`

Let `X` be a polytope combinatorially equivalent to `Δ_p × Δ_q` (`simplexModel p ×ˢ simplexModel q`)
with `p, q ≥ 1`. Only the face poset of `X`, transported from the model through rank preservation
(`Face.rank_orderIso_apply`), is used; no affine product structure is ever assumed.

* `PolytopeSet.exists_facetEquiv_of_combEquiv_simplexModel_prod` (a): `dim X = p + q`, and there
  are bijections `ρ` from `Fin (p + 1) ⊕ Fin (q + 1)` onto the facets of `X` and `ω` from
  `Fin (p + 1) × Fin (q + 1)` onto the vertices of `X` such that the vertex `ω (i, j)` lies in
  every facet except `ρ (inl i)` and `ρ (inr j)`.
* `PolytopeSet.exists_face_missing_eq` (b): for nonempty `I` and `J` there is a nonempty face `A`
  of `X` whose set of missed facets is exactly `{ρ (inl i) | i ∈ I} ∪ {ρ (inr j) | j ∈ J}`; it
  is the intersection of `X` with the facets outside this set. Besides the incidence of (a),
  only the convexity of `X` is used (`hX`); `hT`, `hp` and `hq` are not needed.
* `CombEquiv.faceCount_eq` (c): combinatorially equivalent sets have the same face count. The
  order isomorphism alone suffices (it preserves the least face `∅`), so no
  convexity hypotheses are needed. `faceCount_simplexModel`: `s(Δ_n) + 1 = 2 ^ (n + 1)`, from
  `simplexModel_orderIso`. `PolytopeSet.faceCount_of_combEquiv_simplexModel_prod`:
  `s(X) = (2 ^ (p + 1) - 1) (2 ^ (q + 1) - 1)` in `ℤ`, from `faceCount_prod`.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-! ### (c): the face count of a combinatorial type -/

/-- The empty face is the least face: `G = ∅` iff `G` lies below every face. -/
private theorem coe_eq_empty_iff_forall_le {X : Set E} (G : Face X) :
    (G : Set E) = ∅ ↔ ∀ H : Face X, G ≤ H :=
  ⟨fun h H ↦ show (G : Set E) ⊆ H from h ▸ empty_subset _, fun h ↦
    subset_empty_iff.1 (h ⟨∅, IsFaceOf.empty⟩)⟩

/-- An order isomorphism of face posets preserves the empty face. -/
private theorem coe_orderIso_apply_eq_empty_iff {X : Set E} {Y : Set F} (e : Face X ≃o Face Y)
    (G : Face X) : ((e G : Face Y) : Set F) = ∅ ↔ (G : Set E) = ∅ := by
  rw [coe_eq_empty_iff_forall_le, coe_eq_empty_iff_forall_le]
  refine ⟨fun h H ↦ (e.le_iff_le).1 (h (e H)), fun h H ↦ ?_⟩
  obtain ⟨H', rfl⟩ := e.surjective H
  exact e.monotone (h H')

/-- Combinatorially equivalent sets have the same number of
nonempty faces. No polytope hypothesis is needed: the order isomorphism preserves the empty
face. -/
theorem CombEquiv.faceCount_eq {X : Set E} {Y : Set F} (h : CombEquiv X Y) :
    faceCount X = faceCount Y := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun G ↦ by
    simp only [ne_empty_iff_nonempty.symm, ne_eq, OrderIso.coe_toEquiv,
      coe_orderIso_apply_eq_empty_iff e G])

/-- The standard `n`-simplex has `2 ^ (n + 1) - 1` nonempty faces, stated without natural-number
subtraction. It follows from `simplexModel_orderIso`:
the faces of `Δ_n` form a Boolean algebra `Fin (n + 1) → Bool`, whose least element is `∅`. -/
theorem faceCount_simplexModel (n : ℕ) : faceCount (simplexModel n) + 1 = 2 ^ (n + 1) := by
  classical
  obtain ⟨e⟩ := simplexModel_orderIso n
  have hbot : ∀ G : Face (simplexModel n),
      ((G : Set (Fin (n + 1) → ℝ)) = ∅) ↔ e G = ⊥ := by
    intro G
    rw [coe_eq_empty_iff_forall_le]
    refine ⟨fun h ↦ le_antisymm ?_ bot_le, fun h H ↦ ?_⟩
    · obtain ⟨H, hH⟩ := e.surjective (⊥ : Fin (n + 1) → Bool)
      rw [← hH]
      exact e.monotone (h H)
    · rw [← e.le_iff_le, h]
      exact bot_le
  have h1 : faceCount (simplexModel n) = Nat.card {b : Fin (n + 1) → Bool // b ≠ ⊥} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun G ↦ by
      simp only [ne_empty_iff_nonempty.symm, ne_eq, OrderIso.coe_toEquiv, hbot G])
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : Fintype.card (Fin (n + 1) → Bool) = 2 ^ (n + 1) := by simp
  have h2 : 0 < Fintype.card (Fin (n + 1) → Bool) := Fintype.card_pos
  omega

/-- A polytope of type `Δ_p × Δ_q` has
`(2 ^ (p + 1) - 1) (2 ^ (q + 1) - 1)` nonempty faces (in `ℤ`, so no truncated subtraction). -/
theorem PolytopeSet.faceCount_of_combEquiv_simplexModel_prod {X : Set E} {p q : ℕ}
    (hT : CombEquiv X (simplexModel p ×ˢ simplexModel q)) :
    (faceCount X : ℤ) = (2 ^ (p + 1) - 1) * (2 ^ (q + 1) - 1) := by
  rw [hT.faceCount_eq, faceCount_prod]
  have hp := faceCount_simplexModel p
  have hq := faceCount_simplexModel q
  push_cast
  have hp' : (faceCount (simplexModel p) : ℤ) = 2 ^ (p + 1) - 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hp
    push_cast at this
    linarith
  have hq' : (faceCount (simplexModel q) : ℤ) = 2 ^ (q + 1) - 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hq
    push_cast at this
    linarith
  rw [hp', hq']

/-! ### (a): facets and vertices -/

/-- Vertices are transported by an order isomorphism of face posets: if the vertices of `Y` are
the injective family `v`, there is a bijection `ω` from the index type onto the vertices of `X`
with `ω i ∈ Ψ⁻¹ G ↔ v i ∈ G`. -/
private theorem exists_vertexEquiv {X : Set E} {Y : Set F} (hX : PolytopeSet X)
    (hY : PolytopeSet Y) (Ψ : Face X ≃o Face Y) {ι : Type*} (v : ι → F)
    (hv : Function.Injective v) (hrange : extremePoints ℝ Y = range v) :
    ∃ ω : ι ≃ extremePoints ℝ X, ∀ (i : ι) (G : Face Y),
      (ω i : E) ∈ ((Ψ.symm G : Face X) : Set E) ↔ v i ∈ (G : Set F) := by
  classical
  have hvY : ∀ i, v i ∈ extremePoints ℝ Y := fun i ↦ hrange ▸ mem_range_self i
  -- the vertex face `{v i}` of `Y`
  let S : ι → Face Y := fun i ↦
    ⟨{v i}, convex_singleton _, isExtreme_singleton.2 (hvY i)⟩
  have hS : ∀ i, (S i).rank = 1 := fun i ↦ (Face.rank_eq_one_iff hY _).2 ⟨v i, hvY i, rfl⟩
  have hex : ∀ i, ∃ x ∈ extremePoints ℝ X, ((Ψ.symm (S i) : Face X) : Set E) = {x} := fun i ↦
    (Face.rank_eq_one_iff hX _).1 (by rw [Face.rank_orderIso_apply hY hX Ψ.symm, hS])
  choose x hx hxS using hex
  have hmem : ∀ i (G : Face Y), x i ∈ ((Ψ.symm G : Face X) : Set E) ↔ v i ∈ (G : Set F) := by
    intro i G
    have h1 : x i ∈ ((Ψ.symm G : Face X) : Set E) ↔ Ψ.symm (S i) ≤ Ψ.symm G := by
      change _ ↔ ((Ψ.symm (S i) : Face X) : Set E) ⊆ _
      rw [hxS, singleton_subset_iff]
    rw [h1, Ψ.symm.le_iff_le]
    change ({v i} : Set F) ⊆ (G : Set F) ↔ _
    rw [singleton_subset_iff]
  have hinj : Function.Injective fun i ↦ (⟨x i, hx i⟩ : extremePoints ℝ X) := by
    intro i j hij
    have hxij : x i = x j := congrArg Subtype.val hij
    apply hv
    have := (hmem i (S j)).1 (by rw [hxij]; exact (hmem j (S j)).2 rfl)
    exact this
  have hsurj : Function.Surjective fun i ↦ (⟨x i, hx i⟩ : extremePoints ℝ X) := by
    rintro ⟨y, hy⟩
    let T : Face X := ⟨{y}, convex_singleton _, isExtreme_singleton.2 hy⟩
    have hT : T.rank = 1 := (Face.rank_eq_one_iff hX _).2 ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hwT⟩ := (Face.rank_eq_one_iff hY _).1
      (by rw [Face.rank_orderIso_apply hX hY Ψ, hT])
    obtain ⟨i, rfl⟩ : w ∈ range v := hrange ▸ hw
    refine ⟨i, Subtype.ext ?_⟩
    have h1 : y ∈ ((Ψ.symm (S i) : Face X) : Set E) := by
      have : Ψ.symm (S i) = T := by
        apply Ψ.injective
        rw [OrderIso.apply_symm_apply]
        exact SetLike.coe_injective hwT.symm
      rw [this]
      exact mem_singleton y
    rw [hxS, mem_singleton_iff] at h1
    exact h1.symm
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun i G ↦ hmem i G⟩

namespace PolytopeSet

/-- For a polytope `X` of type `Δ_p × Δ_q` with `p, q ≥ 1`,
`dim X = p + q`, the facets of `X` are indexed by `Fin (p + 1) ⊕ Fin (q + 1)` through `ρ` and the
vertices by `Fin (p + 1) × Fin (q + 1)` through `ω`, and the vertex `ω (i, j)` lies in every
facet except `ρ (inl i)` and `ρ (inr j)`. Only the face poset is transported, through rank
preservation; no affine product structure is used. -/
theorem exists_facetEquiv_of_combEquiv_simplexModel_prod {X : Set E} (hX : PolytopeSet X)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hT : CombEquiv X (simplexModel p ×ˢ simplexModel q)) :
    finrank ℝ (vectorSpan ℝ X) = p + q ∧
      ∃ (ρ : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face X // G.rank = p + q})
        (ω : Fin (p + 1) × Fin (q + 1) ≃ extremePoints ℝ X),
        ∀ (i : Fin (p + 1)) (j : Fin (q + 1)) (k : Fin (p + 1) ⊕ Fin (q + 1)),
          (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j := by
  obtain ⟨Ψ⟩ := hT
  have hY : PolytopeSet (simplexModel p ×ˢ simplexModel q) :=
    (polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)
  refine ⟨?_, ?_⟩
  · -- the dimension: `Ψ` maps `X` to the model, and both have the top rank
    let tX : Face X := ⟨X, IsFaceOf.self hX.convex⟩
    let tY : Face (simplexModel p ×ˢ simplexModel q) := ⟨_, IsFaceOf.self hY.convex⟩
    have hΨ : Ψ tX = tY := le_antisymm
      (show Ψ tX ≤ tY from (Ψ tX).isFaceOf.isExtreme.subset)
      (Ψ.symm_apply_le.1 (show Ψ.symm tY ≤ tX from (Ψ.symm tY).isFaceOf.isExtreme.subset))
    have hne : (simplexModel p ×ˢ simplexModel q).Nonempty :=
      ⟨(Pi.single 0 1, Pi.single 0 1),
        subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
    have hrY : tY.rank = p + q + 1 := by
      rw [Face.rank_eq_finrank_vectorSpan_add_one tY hne]
      change finrank ℝ (vectorSpan ℝ (simplexModel p ×ˢ simplexModel q)) + 1 = _
      rw [finrank_vectorSpan_simplexModel_prod]
    have hrX : tX.rank = p + q + 1 := by
      rw [← hrY, ← hΨ, Face.rank_orderIso_apply hX hY Ψ]
    have hXne : X.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h
      have := (Face.rank_eq_zero_iff tX).2 h
      omega
    have h2 : tX.rank = finrank ℝ (vectorSpan ℝ X) + 1 :=
      Face.rank_eq_finrank_vectorSpan_add_one tX hXne
    omega
  · obtain ⟨e, he⟩ := exists_facetEquiv_simplexModel_prod hp hq
    obtain ⟨ω, hω⟩ := exists_vertexEquiv hX hY Ψ
      (fun ij : Fin (p + 1) × Fin (q + 1) ↦
        ((Pi.single ij.1 1 : Fin (p + 1) → ℝ), (Pi.single ij.2 1 : Fin (q + 1) → ℝ)))
      (by
        rintro ⟨i, j⟩ ⟨i', j'⟩ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        have h1' := congr_fun h1 i
        have h2' := congr_fun h2 j
        simp [Pi.single_apply] at h1' h2'
        simp [h1', h2'])
      (extremePoints_simplexModel_prod p q)
    refine ⟨e.trans (Ψ.symm.toEquiv.subtypeEquiv fun G ↦ ?_), ω, fun i j k ↦ ?_⟩
    · rw [OrderIso.coe_toEquiv, Face.rank_orderIso_apply hY hX Ψ.symm]
    · have := hω (i, j) (e k).val
      simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply, OrderIso.coe_toEquiv]
      rw [this]
      exact he i j k

/-- Given the incidence of (a), for nonempty `I` and `J`
there is a nonempty face `A` of `X` missing exactly the facets `ρ (inl i)`, `i ∈ I`, and
`ρ (inr j)`, `j ∈ J`: it is the intersection of `X` with the facets outside this set. Besides the
incidence only the convexity of `X` is used (`hX`); `hT`, `hp` and `hq` are not needed. -/
theorem exists_face_missing_eq {X : Set E} (hX : PolytopeSet X) {p q : ℕ}
    {ρ : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face X // G.rank = p + q}}
    {ω : Fin (p + 1) × Fin (q + 1) ≃ extremePoints ℝ X}
    (hρω : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)) (k : Fin (p + 1) ⊕ Fin (q + 1)),
      (ω (i, j) : E) ∉ ((ρ k : Face X) : Set E) ↔ k = Sum.inl i ∨ k = Sum.inr j)
    {I : Finset (Fin (p + 1))} {J : Finset (Fin (q + 1))} (hI : I.Nonempty) (hJ : J.Nonempty) :
    ∃ A : Face X, (A : Set E).Nonempty ∧
      {k | ¬ (A : Set E) ⊆ ((ρ k : Face X) : Set E)} = Sum.inl '' ↑I ∪ Sum.inr '' ↑J := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Set (Fin (p + 1) ⊕ Fin (q + 1)), M = Sum.inl '' ↑I ∪ Sum.inr '' ↑J :=
    ⟨_, rfl⟩
  rw [← hM]
  let fam : Set (Set E) := insert X ((fun k ↦ ((ρ k : Face X) : Set E)) '' Mᶜ)
  have hfam : fam.Nonempty := ⟨X, mem_insert _ _⟩
  have hconv : Convex ℝ (⋂₀ fam) := by
    refine convex_sInter fun B hB ↦ ?_
    rcases hB with rfl | ⟨k, -, rfl⟩
    · exact hX.convex
    · exact (ρ k).val.isFaceOf.convex
  have hext : IsExtreme ℝ X (⋂₀ fam) := by
    refine isExtreme_sInter hfam fun B hB ↦ ?_
    rcases hB with rfl | ⟨k, -, rfl⟩
    · exact IsExtreme.refl ℝ _
    · exact (ρ k).val.isFaceOf.isExtreme
  let A : Face X := ⟨⋂₀ fam, hconv, hext⟩
  have hAsub : ∀ k ∉ M, (A : Set E) ⊆ ((ρ k : Face X) : Set E) := fun k hk ↦
    sInter_subset_of_mem (mem_insert_of_mem _ ⟨k, hk, rfl⟩)
  have hωA : ∀ i ∈ I, ∀ j ∈ J, (ω (i, j) : E) ∈ (A : Set E) := by
    intro i hi j hj
    refine mem_sInter.2 fun B hB ↦ ?_
    rcases hB with rfl | ⟨k, hk, rfl⟩
    · exact extremePoints_subset (ω (i, j)).property
    · by_contra hnot
      rcases (hρω i j k).1 hnot with rfl | rfl
      · exact hk (by rw [hM]; exact Or.inl ⟨i, hi, rfl⟩)
      · exact hk (by rw [hM]; exact Or.inr ⟨j, hj, rfl⟩)
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨j₀, hj₀⟩ := hJ
  refine ⟨A, ⟨ω (i₀, j₀), hωA i₀ hi₀ j₀ hj₀⟩, ?_⟩
  ext k
  simp only [mem_ofPred_eq]
  constructor
  · intro hk
    by_contra hkM
    exact hk (hAsub k hkM)
  · intro hk hsub
    rw [hM] at hk
    rcases hk with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact (hρω i j₀ _).2 (Or.inl rfl) (hsub (hωA i hi j₀ hj₀))
    · exact (hρω i₀ j _).2 (Or.inr rfl) (hsub (hωA i₀ hi₀ j hj))

end PolytopeSet

end KalaiD5
