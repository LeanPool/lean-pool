/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolygonLink

/-!
# The triangle test for the polygonal link

Let `X` be a polytope of dimension `d`, `C` a face with `rk C + 2 = d`, `F` a facet containing `C`,
`P ≠ P'` the two ridges between `C` and `F`, and `G, G'` the other facets through `P, P'`. Then
`F, G, G'` are distinct, `F ∩ G = P`, `F ∩ G' = P'`, and:

* `PolytopeSet.triangle_test`: exactly three facets contain `C` iff `G ∩ G' ≠ C`. The forward
  direction is `exists_qpRidge_of_natCard_facets_eq_three`; the backward one uses the cyclic
  indexing `PolytopeSet.exists_polygonLink` by `ZMod q`: the neighbours of `F` in the cycle are `G`
  and `G'`, and `G ∩ G'` a ridge makes them neighbours too, so `3 = 0` in `ZMod q`.
* `PolytopeSet.exists_qpRidge_of_natCard_facets_eq_three`: if there are three facets, they are
  `F, G, G'`, and `Y = G ∩ G'` is the only ridge containing `C` not contained in `F`.

No dimension-five hypothesis is used anywhere.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

section Link

variable {X : Set E} {d : ℕ} {C : Face X}

private lemma eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

private lemma rank_top (hX : PolytopeSet X) (hd : finrank ℝ (vectorSpan ℝ X) = d)
    (hC : C.rank + 2 = d) : (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = d + 1 := by
  have hXne : X.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  rw [Face.rank_eq_finrank_vectorSpan_add_one _ hXne]
  exact congrArg (· + 1) hd

/-- A ridge lies in exactly two facets. -/
private lemma exists_two_facets (hX : PolytopeSet X) (hd : finrank ℝ (vectorSpan ℝ X) = d)
    (hC : C.rank + 2 = d) {R : Face X} (hR : R.rank + 1 = d) :
    ∃ H₁ H₂ : Face X, H₁ ≠ H₂ ∧ ∀ H : Face X, (R ≤ H ∧ H.rank = d) ↔ (H = H₁ ∨ H = H₂) := by
  have h2 := Face.ncard_covers_eq_two_of_rank_add_two hX R (by rw [rank_top hX hd hC]; omega)
  obtain ⟨H₁, H₂, hne, hset⟩ := Set.ncard_eq_two.1 h2
  refine ⟨H₁, H₂, hne, fun H ↦ ?_⟩
  have : H ∈ {H : Face X | R < H ∧ H.rank = R.rank + 1} ↔ H ∈ ({H₁, H₂} : Set (Face X)) := by
    rw [hset]
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at this
  rw [← this]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 fun h ↦ ?_, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.le, by omega⟩⟩
  rw [← h] at h2
  omega

/-- If three facets `A, B, H` contain a ridge `R` and `A ≠ B`, then `H ∈ {A, B}`. -/
private lemma eq_or_eq_of_facets (hX : PolytopeSet X) (hd : finrank ℝ (vectorSpan ℝ X) = d)
    (hC : C.rank + 2 = d) {R : Face X} (hR : R.rank + 1 = d) {A B H : Face X}
    (hA : R ≤ A) (hA' : A.rank = d) (hB : R ≤ B) (hB' : B.rank = d) (hAB : A ≠ B)
    (hH : R ≤ H) (hH' : H.rank = d) : H = A ∨ H = B := by
  obtain ⟨H₁, H₂, hne, h⟩ := exists_two_facets hX hd hC hR
  have hA₁ := (h A).1 ⟨hA, hA'⟩
  have hB₁ := (h B).1 ⟨hB, hB'⟩
  have hH₁ := (h H).1 ⟨hH, hH'⟩
  rcases hA₁ with rfl | rfl <;> rcases hB₁ with rfl | rfl <;> rcases hH₁ with rfl | rfl <;>
    simp_all

/-- Another facet through a ridge. -/
private lemma exists_other_facet (hX : PolytopeSet X) (hd : finrank ℝ (vectorSpan ℝ X) = d)
    (hC : C.rank + 2 = d) {R A : Face X} (hR : R.rank + 1 = d) (hA : R ≤ A) (hA' : A.rank = d) :
    ∃ B : Face X, B ≠ A ∧ R ≤ B ∧ B.rank = d := by
  obtain ⟨H₁, H₂, hne, h⟩ := exists_two_facets hX hd hC hR
  rcases (h A).1 ⟨hA, hA'⟩ with rfl | rfl
  · exact ⟨H₂, hne.symm, ((h H₂).2 (Or.inr rfl)).1, ((h H₂).2 (Or.inr rfl)).2⟩
  · exact ⟨H₁, hne, ((h H₁).2 (Or.inl rfl)).1, ((h H₁).2 (Or.inl rfl)).2⟩

/-- A facet `G ⊇ C` contains exactly two ridges `⊇ C`; given one, `P`, there is another, `Y`. -/
private lemma exists_other_ridge (hX : PolytopeSet X) (hC : C.rank + 2 = d) {G P : Face X}
    (hG : G.rank = d) (hCP : C ≤ P) (hPG : P ≤ G) (hP : P.rank + 1 = d) :
    ∃ Y : Face X, C ≤ Y ∧ Y ≤ G ∧ Y.rank + 1 = d ∧ Y ≠ P ∧
      ∀ Z : Face X, C ≤ Z → Z ≤ G → Z.rank + 1 = d → Z = P ∨ Z = Y := by
  obtain ⟨h2, hmid⟩ := Face.ncard_Ioo_eq_two hX (hCP.trans hPG) (show G.rank = C.rank + 2 by omega)
  have hmem : ∀ Z : Face X, C ≤ Z → Z ≤ G → Z.rank + 1 = d → Z ∈ Set.Ioo C G := fun Z h1 h2 h3 ↦
    ⟨lt_of_le_of_ne h1 fun h ↦ by rw [← h] at h3; omega,
      lt_of_le_of_ne h2 fun h ↦ by rw [h] at h3; omega⟩
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.1 h2
  have hPab : P ∈ ({a, b} : Set (Face X)) := hset ▸ hmem P hCP hPG hP
  have hall : ∀ Z : Face X, C ≤ Z → Z ≤ G → Z.rank + 1 = d → Z = a ∨ Z = b := fun Z h1 h2 h3 ↦ by
    have := hset ▸ hmem Z h1 h2 h3
    simpa using this
  have hab' : ∀ Z ∈ ({a, b} : Set (Face X)), C ≤ Z ∧ Z ≤ G ∧ Z.rank + 1 = d := fun Z hZ ↦ by
    have := hset ▸ hZ
    exact ⟨this.1.le, this.2.le, by have := hmid Z this; omega⟩
  rcases hPab with rfl | hb
  · obtain ⟨h1, h2, h3⟩ := hab' b (by simp)
    exact ⟨b, h1, h2, h3, hab.symm, fun Z hZ1 hZ2 hZ3 ↦ hall Z hZ1 hZ2 hZ3⟩
  · rw [mem_singleton_iff] at hb
    subst hb
    obtain ⟨h1, h2, h3⟩ := hab' a (by simp)
    exact ⟨a, h1, h2, h3, hab, fun Z hZ1 hZ2 hZ3 ↦ (hall Z hZ1 hZ2 hZ3).symm⟩

/-- The common consequences of the hypotheses of the triangle test. -/
private lemma triangle_prelude (hX : PolytopeSet X) {F P P' G G' : Face X}
    (hF : F.rank = d) (hP : P.rank + 1 = d) (hP' : P'.rank + 1 = d) (hPP' : P ≠ P')
    (hPF : P ≤ F) (hP'F : P' ≤ F)
    (hG : G.rank = d) (hG' : G'.rank = d) (hPG : P ≤ G) (hP'G' : P' ≤ G')
    (hGF : G ≠ F) (hG'F : G' ≠ F) :
    (F : Set E) ∩ G = P ∧ (F : Set E) ∩ G' = P' ∧ G ≠ G' := by
  have h1 := Face.coe_inter_eq_of_rank_eq_add_one hX hPF hPG (by omega) (by omega) hGF.symm
  have h2 := Face.coe_inter_eq_of_rank_eq_add_one hX hP'F hP'G' (by omega) (by omega) hG'F.symm
  refine ⟨h1, h2, fun h ↦ hPP' (SetLike.coe_injective ?_)⟩
  rw [← h1, ← h2, h]

/-- **The ridge `Y` of a triangular link**. In the
situation of `PolytopeSet.triangle_test`, if exactly three facets contain `C`, they are `F, G, G'`,
and `Y = G ∩ G'` is a ridge, the only ridge containing `C` that is not contained in `F`. -/
theorem PolytopeSet.exists_qpRidge_of_natCard_facets_eq_three {X : Set E} (hX : PolytopeSet X)
    {d : ℕ} (hd : finrank ℝ (vectorSpan ℝ X) = d) {C : Face X} (hC : C.rank + 2 = d)
    {F P P' G G' : Face X} (hF : F.rank = d) (hCF : C ≤ F) (hP : P.rank + 1 = d)
    (hP' : P'.rank + 1 = d) (hPP' : P ≠ P') (hCP : C ≤ P) (hCP' : C ≤ P') (hPF : P ≤ F)
    (hP'F : P' ≤ F) (hG : G.rank = d) (hG' : G'.rank = d) (hPG : P ≤ G) (hP'G' : P' ≤ G')
    (hGF : G ≠ F) (hG'F : G' ≠ F) (hq : Nat.card {H : Face X // C ≤ H ∧ H.rank = d} = 3) :
    ∃ Y : Face X, Y.rank + 1 = d ∧ (Y : Set E) = (G : Set E) ∩ G' ∧ ¬ Y ≤ F ∧
      (∀ H : Face X, H.rank = d → C ≤ H → H = F ∨ H = G ∨ H = G') ∧
      ∀ R : Face X, R.rank + 1 = d → C ≤ R → ¬ R ≤ F → R = Y := by
  obtain ⟨hFG, hFG', hGG'⟩ := triangle_prelude hX hF hP hP' hPP' hPF hP'F hG hG' hPG hP'G' hGF hG'F
  have hCG : C ≤ G := hCP.trans hPG
  have hCG' : C ≤ G' := hCP'.trans hP'G'
  obtain ⟨Y, hCY, hYG, hYr, hYP, -⟩ := exists_other_ridge hX hC hG hCP hPG hP
  have hYF : ¬ Y ≤ F := fun h ↦ hYP (eq_of_le_of_rank_eq hX
    (show Y ≤ P from fun z hz ↦ by
      have hz' : z ∈ (F : Set E) ∩ G := ⟨h hz, hYG hz⟩
      rwa [hFG] at hz') (by omega))
  have : Finite {H : Face X // C ≤ H ∧ H.rank = d} := Nat.finite_of_card_ne_zero (by omega)
  have hall : ∀ H : Face X, H.rank = d → C ≤ H → H = F ∨ H = G ∨ H = G' := by
    intro H hH hCH
    have hu : ({⟨F, hCF, hF⟩, ⟨G, hCG, hG⟩, ⟨G', hCG', hG'⟩} :
        Set {H : Face X // C ≤ H ∧ H.rank = d}) = univ := by
      refine Set.eq_of_subset_of_ncard_le (subset_univ _) ?_
      rw [Set.ncard_univ, hq]
      refine (Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩).ge
      · exact fun h ↦ hGF.symm (congrArg Subtype.val h)
      · exact fun h ↦ hG'F.symm (congrArg Subtype.val h)
      · exact fun h ↦ hGG' (congrArg Subtype.val h)
    have hmem : (⟨H, hCH, hH⟩ : {H : Face X // C ≤ H ∧ H.rank = d}) ∈
        ({⟨F, hCF, hF⟩, ⟨G, hCG, hG⟩, ⟨G', hCG', hG'⟩} :
          Set {H : Face X // C ≤ H ∧ H.rank = d}) := hu ▸ mem_univ _
    simpa [Subtype.ext_iff] using hmem
  obtain ⟨B, hBG, hYB, hB⟩ := exists_other_facet hX hd hC hYr hYG hG
  have hBG' : B = G' := by
    rcases hall B hB (hCY.trans hYB) with rfl | rfl | rfl
    · exact absurd hYB hYF
    · exact absurd rfl hBG
    · rfl
  have hYG' : Y ≤ G' := hBG' ▸ hYB
  have hinter : (G : Set E) ∩ G' = Y :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hYG hYG' (by omega) (by omega) hGG'
  refine ⟨Y, hYr, hinter.symm, hYF, hall, fun R hR hCR hRF ↦ ?_⟩
  obtain ⟨A₁, A₂, hne, h⟩ := exists_two_facets hX hd hC hR
  have hA₁ := (h A₁).2 (Or.inl rfl)
  have hA₂ := (h A₂).2 (Or.inr rfl)
  have hne₁ : A₁ ≠ F := fun e ↦ hRF (e ▸ hA₁.1)
  have hne₂ : A₂ ≠ F := fun e ↦ hRF (e ▸ hA₂.1)
  have hRGG : R ≤ G ∧ R ≤ G' := by
    rcases hall A₁ hA₁.2 (hCR.trans hA₁.1) with e₁ | e₁ | e₁ <;>
      rcases hall A₂ hA₂.2 (hCR.trans hA₂.1) with e₂ | e₂ | e₂ <;>
      first
        | exact absurd e₁ hne₁
        | exact absurd e₂ hne₂
        | exact absurd (e₁.trans e₂.symm) hne
        | exact ⟨e₁ ▸ hA₁.1, e₂ ▸ hA₂.1⟩
        | exact ⟨e₂ ▸ hA₂.1, e₁ ▸ hA₁.1⟩
  exact eq_of_le_of_rank_eq hX (show R ≤ Y from fun z hz ↦ by
    have hz' : z ∈ (G : Set E) ∩ G' := ⟨hRGG.1 hz, hRGG.2 hz⟩
    rwa [hinter] at hz') (by omega)

/-- In a cyclic indexing of the facets containing `C` by `ZMod q`, if `F, G, G'` are pairwise
distinct facets such that `F, G` and `F, G'` and `G, G'` each share a ridge containing `C`, then
`q = 3`. -/
private lemma card_eq_three_of_cycle {X : Set E} (hX : PolytopeSet X) {d : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = d) {C : Face X} (hC : C.rank + 2 = d) {q : ℕ}
    (hq3 : 3 ≤ q) (hqR : Nat.card {R : Face X // C ≤ R ∧ R.rank + 1 = d} = q)
    (e : ZMod q ≃ {H : Face X // C ≤ H ∧ H.rank = d})
    (he : ∀ i, ∃ R : Face X, C ≤ R ∧ R.rank + 1 = d ∧ ((e i).val : Set E) ∩ (e (i + 1)).val = R)
    (f a b : ZMod q) (hfa : f ≠ a) (hfb : f ≠ b) (hab : a ≠ b)
    (hadjfa : ∃ Z : Face X, C ≤ Z ∧ Z.rank + 1 = d ∧ Z ≤ (e f).val ∧ Z ≤ (e a).val)
    (hadjfb : ∃ Z : Face X, C ≤ Z ∧ Z.rank + 1 = d ∧ Z ≤ (e f).val ∧ Z ≤ (e b).val)
    (hadjab : ∃ Z : Face X, C ≤ Z ∧ Z.rank + 1 = d ∧ Z ≤ (e a).val ∧ Z ≤ (e b).val) : q = 3 := by
  have : NeZero q :=⟨by omega⟩
  have h1 : (1 : ZMod q) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 q).1 (by exact_mod_cast h))
    omega
  have h2 : (2 : ZMod q) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h))
    omega
  have conv : ∀ {a b : ZMod q}, (e a).val = (e b).val → a = b := fun h ↦ e.injective (Subtype.ext h)
  choose R hCR hRrk hRe using he
  have hRle₁ : ∀ i, R i ≤ (e i).val := fun i ↦ by
    rw [← SetLike.coe_subset_coe, ← hRe i]
    exact inter_subset_left
  have hRle₂ : ∀ i, R i ≤ (e (i + 1)).val := fun i ↦ by
    rw [← SetLike.coe_subset_coe, ← hRe i]
    exact inter_subset_right
  have hne_adj : ∀ i, (e i).val ≠ (e (i + 1)).val := fun i h ↦ h1 (by simpa using conv h)
  have hρinj : Function.Injective
      (fun i ↦ (⟨R i, hCR i, hRrk i⟩ : {R : Face X // C ≤ R ∧ R.rank + 1 = d})) := by
    intro i k hik
    have hik' : R i = R k := Subtype.mk.inj hik
    have hk₁ : R i ≤ (e k).val := hik' ▸ hRle₁ k
    have hk₂ : R i ≤ (e (k + 1)).val := hik' ▸ hRle₂ k
    have a1 := eq_or_eq_of_facets hX hd hC (hRrk i) (hRle₁ i) (e i).property.2 (hRle₂ i) (e (i +
        1)).property.2
      (hne_adj i) hk₁ (e k).property.2
    have a2 := eq_or_eq_of_facets hX hd hC (hRrk i) (hRle₁ i) (e i).property.2 (hRle₂ i) (e (i +
        1)).property.2
      (hne_adj i) hk₂ (e (k + 1)).property.2
    rcases a1 with a1 | a1
    · exact (conv a1).symm
    · have hk : k = i + 1 := conv a1
      rcases a2 with a2 | a2
      · have hk' : k + 1 = i := conv a2
        exact absurd (by linear_combination hk' - hk) h2
      · have hk' : k + 1 = i + 1 := conv a2
        exact (add_right_cancel hk').symm
  have : Finite {R : Face X // C ≤ R ∧ R.rank + 1 = d} :=
    Nat.finite_of_card_ne_zero (by omega)
  have hρbij := hρinj.bijective_of_nat_card_le (by rw [hqR, Nat.card_zmod])
  -- two distinct facets sharing a ridge are neighbours in the cycle
  have hadj : ∀ i j : ZMod q, i ≠ j →
      (∃ Z : Face X, C ≤ Z ∧ Z.rank + 1 = d ∧ Z ≤ (e i).val ∧ Z ≤ (e j).val) →
      j = i + 1 ∨ j = i - 1 := by
    rintro i j hij ⟨Z, hCZ, hZr, hZi, hZj⟩
    obtain ⟨k, hk⟩ := hρbij.2 ⟨Z, hCZ, hZr⟩
    have hZk : R k = Z := Subtype.mk.inj hk
    have b1 := eq_or_eq_of_facets hX hd hC (hRrk k) (hRle₁ k) (e k).property.2 (hRle₂ k) (e (k +
        1)).property.2
      (hne_adj k) (hZk ▸ hZi) (e i).property.2
    have b2 := eq_or_eq_of_facets hX hd hC (hRrk k) (hRle₁ k) (e k).property.2 (hRle₂ k) (e (k +
        1)).property.2
      (hne_adj k) (hZk ▸ hZj) (e j).property.2
    rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
    · exact absurd ((conv b1).trans (conv b2).symm) hij
    · left
      rw [conv b1, conv b2]
    · right
      rw [conv b1, conv b2]
      ring
    · exact absurd ((conv b1).trans (conv b2).symm) hij
  have key : ∀ f a b : ZMod q, (a = f + 1 ∨ a = f - 1) → (b = f + 1 ∨ b = f - 1) →
      (b = a + 1 ∨ b = a - 1) → (3 : ZMod q) = 0 ∨ (1 : ZMod q) = 0 := by
    rintro f a b (h₁ | h₁) (h₂ | h₂) (h₃ | h₃) <;> subst h₁ h₂ <;>
      first
        | (right; linear_combination h₃)
        | (right; linear_combination -h₃)
        | (left; linear_combination h₃)
        | (left; linear_combination -h₃)
  have hfa' := hadj f a hfa hadjfa
  have hfb' := hadj f b hfb hadjfb
  have hab' := hadj a b hab hadjab
  rcases key f a b hfa' hfb' hab' with h | h
  · have := Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 q).1 (by exact_mod_cast h))
    omega
  · exact absurd h h1

/-- If `G ∩ G' ≠ C` then exactly three facets contain `C` (the backward half of the triangle test).
The facets containing `C` form a cycle `ZMod q`; `F` is adjacent to `G` and `G'`, and `G ∩ G'` a
ridge makes `G, G'` adjacent, which forces `3 = 0` in `ZMod q`. -/
private lemma natCard_facets_eq_three_of_ne {X : Set E} (hX : PolytopeSet X) {d : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ X) = d) {C : Face X} (hC : C.rank + 2 = d)
    {F P P' G G' : Face X} (hF : F.rank = d) (hCF : C ≤ F) (hP : P.rank + 1 = d)
    (hP' : P'.rank + 1 = d) (hPP' : P ≠ P') (hCP : C ≤ P) (hCP' : C ≤ P') (hPF : P ≤ F)
    (hP'F : P' ≤ F) (hG : G.rank = d) (hG' : G'.rank = d) (hPG : P ≤ G) (hP'G' : P' ≤ G')
    (hGF : G ≠ F) (hG'F : G' ≠ F) (hne : (G : Set E) ∩ G' ≠ C) :
    Nat.card {H : Face X // C ≤ H ∧ H.rank = d} = 3 := by
  obtain ⟨-, -, hGG'⟩ := triangle_prelude hX hF hP hP' hPP' hPF hP'F hG hG' hPG hP'G' hGF hG'F
  have hCG : C ≤ G := hCP.trans hPG
  have hCG' : C ≤ G' := hCP'.trans hP'G'
  obtain ⟨hq3, hqR, e, he⟩ := hX.exists_polygonLink hd hC
  -- the ridge `K = G ∩ G'`
  let K : Face X := ⟨(G : Set E) ∩ G', G.isFaceOf.inter G'.isFaceOf⟩
  have hCK : C ≤ K := fun z hz ↦ ⟨hCG hz, hCG' hz⟩
  have hKG : K ≤ G := fun z hz ↦ hz.1
  have hKG' : K ≤ G' := fun z hz ↦ hz.2
  have hCKne : C ≠ K := fun h ↦ hne (congrArg (fun F : Face X ↦ (F : Set E)) h.symm)
  have hKGne : K ≠ G := fun h ↦ hGG' (eq_of_le_of_rank_eq hX (h ▸ hKG' : G ≤ G') (by omega))
  have hKr : K.rank + 1 = d := by
    have h₁ := Face.rank_strictMono hX (lt_of_le_of_ne hCK hCKne)
    have h₂ := Face.rank_strictMono hX (lt_of_le_of_ne hKG hKGne)
    omega
  obtain ⟨f, hf⟩ : ∃ f, (e f).val = F := ⟨e.symm ⟨F, hCF, hF⟩, by simp⟩
  obtain ⟨a, ha⟩ : ∃ a, (e a).val = G := ⟨e.symm ⟨G, hCG, hG⟩, by simp⟩
  obtain ⟨b, hb⟩ : ∃ b, (e b).val = G' := ⟨e.symm ⟨G', hCG', hG'⟩, by simp⟩
  refine card_eq_three_of_cycle hX hd hC hq3 hqR e he f a b ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun h ↦ hGF (by rw [← ha, ← hf, h])
  · exact fun h ↦ hG'F (by rw [← hb, ← hf, h])
  · exact fun h ↦ hGG' (by rw [← ha, ← hb, h])
  · exact ⟨P, hCP, hP, by rw [hf]; exact hPF, by rw [ha]; exact hPG⟩
  · exact ⟨P', hCP', hP', by rw [hf]; exact hP'F, by rw [hb]; exact hP'G'⟩
  · exact ⟨K, hCK, hKr, by rw [ha]; exact hKG, by rw [hb]; exact hKG'⟩

/-- **The triangle test**. Let `C` be a face of corank three of
a polytope `X` of dimension `d`, `F` a facet containing `C`, `P ≠ P'` the two ridges between `C` and
`F`, and `G, G'` the facets other than `F` through `P, P'`. Then exactly three facets contain `C`
iff `G ∩ G' ≠ C`. -/
theorem PolytopeSet.triangle_test {X : Set E} (hX : PolytopeSet X)
    {d : ℕ} (hd : finrank ℝ (vectorSpan ℝ X) = d) {C : Face X} (hC : C.rank + 2 = d)
    {F P P' G G' : Face X} (hF : F.rank = d) (hCF : C ≤ F) (hP : P.rank + 1 = d)
    (hP' : P'.rank + 1 = d) (hPP' : P ≠ P') (hCP : C ≤ P) (hCP' : C ≤ P') (hPF : P ≤ F)
    (hP'F : P' ≤ F) (hG : G.rank = d) (hG' : G'.rank = d) (hPG : P ≤ G) (hP'G' : P' ≤ G')
    (hGF : G ≠ F) (hG'F : G' ≠ F) :
    Nat.card {H : Face X // C ≤ H ∧ H.rank = d} = 3 ↔ (G : Set E) ∩ G' ≠ C := by
  refine ⟨fun hq ↦ ?_, natCard_facets_eq_three_of_ne hX hd hC hF hCF hP hP' hPP' hCP hCP' hPF hP'F
    hG hG' hPG hP'G' hGF hG'F⟩
  obtain ⟨Y, hYr, hYe, -⟩ := hX.exists_qpRidge_of_natCard_facets_eq_three hd hC hF hCF hP hP' hPP'
    hCP hCP' hPF hP'F hG hG' hPG hP'G' hGF hG'F hq
  rw [← hYe]
  intro h
  have := Face.rank_eq_of_coe_eq h
  omega

end Link

end KalaiD5
