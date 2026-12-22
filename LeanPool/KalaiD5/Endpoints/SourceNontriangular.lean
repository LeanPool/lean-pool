/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceSupports
public import LeanPool.KalaiD5.LocalGeometry.TypeARidges

/-!
# Nontriangular squares of a source

Clause (a) is `CentralAt.facetMult_inter_eq_three_trans` (source signs (a)) and is not restated.

Notation: `f₀ K = (extremePoints ℝ (K : Set E)).ncard`, and `N F` is
`Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ f₀ C = 4 ∧ facetMult X C ≠ 3}`, the number of
nontriangular squares of the source `F`.

* `CentralAt.three_le_natCard_nontriangular`: if `F` does not select a `K₄`, then `3 ≤ N F`.
* `CentralAt.four_le_natCard_nontriangular`: two disjoint nontriangular squares give `4 ≤ N F`.
* `CentralAt.five_le_natCard_nontriangular`: if the three squares of a ridge `R ≤ F` with six
  vertices are nontriangular and one more square outside `R` is, then `5 ≤ N F`.

Proof: the four ridges of `F` with six vertices (`CombEquiv.typeA_ridges`) meet pairwise in squares
(`PolytopeSet.exists_square_eq_inter_of_typeA`), and a square lies in exactly two of them
(`PolytopeSet.exists_prismRidges_of_square`), so distinct pairs of ridges give distinct squares.
`CentralAt.facetMult_inter_eq_three_trans` (the transitivity (a)) produces the extra nontriangular
squares, and each bound exhibits three, four or five distinct members of the subtype. No hypothesis
supplies a count.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

private theorem natCard_ofFace' (F : Face X) {p : Face X → Prop} {q : Face (F : Set E) → Prop}
    (hpq : ∀ K, q K ↔ p (F.ofFace K)) (hp : ∀ K, p K → (K : Set E) ⊆ F) :
    Nat.card {K : Face (F : Set E) // q K} = Nat.card {K : Face X // p K} := by
  refine Nat.card_congr (Equiv.ofBijective (fun K ↦ ⟨F.ofFace K.1, (hpq K.1).1 K.2⟩)
    ⟨fun K L h ↦ Subtype.ext (Face.ofFace_injective F (congrArg Subtype.val h)), fun K ↦ ?_⟩)
  obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq F K.1 (hp K.1 K.2)
  exact ⟨⟨K', (hpq K').2 (hK' ▸ K.2)⟩, Subtype.ext hK'⟩

/-- the four prism ridges of a source -/
private theorem natCard_prismRidges (hX : PolytopeSet X) {F : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {R : Face X // R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 6 ∧ R ≤ F} = 4 :=
  (natCard_ofFace' F (q := fun K ↦ K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 6)
    (p := fun K ↦ K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 6 ∧ K ≤ F)
    (fun K ↦ ⟨fun h ↦ ⟨h.1, h.2, K.isFaceOf.isExtreme.subset⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩)
    (fun _ hK ↦ hK.2.2)).symm.trans (CombEquiv.typeA_ridges (F.isFaceOf.polytopeSet hX) hA).2.1

/-- two more prism ridges besides `P ≠ P'` -/
private theorem exists_two_other (hX : PolytopeSet X) {F : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {P P' : Face X}
    (hP : P.rank = 4 ∧ (extremePoints ℝ (P : Set E)).ncard = 6 ∧ P ≤ F)
    (hP' : P'.rank = 4 ∧ (extremePoints ℝ (P' : Set E)).ncard = 6 ∧ P' ≤ F) (hPP' : P ≠ P') :
    ∃ Q Q' : Face X, (Q.rank = 4 ∧ (extremePoints ℝ (Q : Set E)).ncard = 6 ∧ Q ≤ F) ∧
      (Q'.rank = 4 ∧ (extremePoints ℝ (Q' : Set E)).ncard = 6 ∧ Q' ≤ F) ∧
      Q ≠ Q' ∧ Q ≠ P ∧ Q ≠ P' ∧ Q' ≠ P ∧ Q' ≠ P' := by
  classical
  have := hX.finite_face
  set S : Set (Face X) := {R | R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 6 ∧ R ≤ F}
  have hS : S.ncard = 4 := by rw [← Nat.card_coe_set_eq]; exact natCard_prismRidges hX hA
  have hsub : ({P, P'} : Set (Face X)) ⊆ S := by
    intro R hR; rcases hR with rfl | rfl <;> assumption
  have h2 : (S \ {P, P'}).ncard = 2 := by
    rw [ncard_sdiff hsub, hS, ncard_pair hPP']
  obtain ⟨Q, Q', hQQ', hQ⟩ := ncard_eq_two.1 h2
  have hQm : Q ∈ S \ {P, P'} := hQ ▸ mem_insert _ _
  have hQ'm : Q' ∈ S \ {P, P'} := hQ ▸ mem_insert_of_mem _ (mem_singleton _)
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or] at hQm hQ'm
  exact ⟨Q, Q', hQm.1, hQ'm.1, hQQ', hQm.2.1, hQm.2.2, hQ'm.2.1, hQ'm.2.2⟩

/-- a ridge of `F` containing the square `R₁ ∩ R₂` of two prism ridges is one of them -/
private theorem eq_or_eq_of_inter_le (hX : PolytopeSet X) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {R₁ R₂ Z : Face X}
    (h₁ : R₁.rank = 4 ∧ (extremePoints ℝ (R₁ : Set E)).ncard = 6 ∧ R₁ ≤ F)
    (h₂ : R₂.rank = 4 ∧ (extremePoints ℝ (R₂ : Set E)).ncard = 6 ∧ R₂ ≤ F) (h12 : R₁ ≠ R₂)
    (hZ : Z.rank = 4) (hZF : Z ≤ F) (hZs : (R₁ : Set E) ∩ R₂ ⊆ Z) : Z = R₁ ∨ Z = R₂ := by
  obtain ⟨C, hC, hC4, hCe, -⟩ :=
    hX.exists_square_eq_inter_of_typeA hF hA h₁.1 h₂.1 h₁.2.2 h₂.2.2 h₁.2.1 h₂.2.1 h12
  have hC1 : C ≤ R₁ := fun x hx ↦ (show x ∈ (R₁ : Set E) ∩ R₂ from hCe ▸ hx).1
  have hC2 : C ≤ R₂ := fun x hx ↦ (show x ∈ (R₁ : Set E) ∩ R₂ from hCe ▸ hx).2
  obtain ⟨P, P', -, -, -, -, -, -, -, -, -, -, -, huniq⟩ :=
    hX.exists_prismRidges_of_square hF hA hC hC4 (hC1.trans h₁.2.2)
  have hZC : C ≤ Z := fun x hx ↦ hZs (hCe ▸ hx)
  rcases huniq R₁ h₁.1 hC1 h₁.2.2 with r1 | r1 <;>
  rcases huniq R₂ h₂.1 hC2 h₂.2.2 with r2 | r2 <;>
  rcases huniq Z hZ hZC hZF with rz | rz
  all_goals first
    | exact absurd (r1.trans r2.symm) h12
    | (left; exact rz.trans r1.symm)
    | (right; exact rz.trans r2.symm)

/-- the square `R₁ ∩ R₂` of two distinct prism ridges, as a member of the nontriangular subtype -/
private theorem exists_sq (hX : PolytopeSet X) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {R₁ R₂ : Face X}
    (h₁ : R₁.rank = 4 ∧ (extremePoints ℝ (R₁ : Set E)).ncard = 6 ∧ R₁ ≤ F)
    (h₂ : R₂.rank = 4 ∧ (extremePoints ℝ (R₂ : Set E)).ncard = 6 ∧ R₂ ≤ F) (h12 : R₁ ≠ R₂)
    (hq : facetMult X ((R₁ : Set E) ∩ R₂) ≠ 3) :
    ∃ s : {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      facetMult X (C : Set E) ≠ 3}, (s.1 : Set E) = (R₁ : Set E) ∩ R₂ := by
  obtain ⟨S, hS, hS4, hSe, -⟩ :=
    hX.exists_square_eq_inter_of_typeA hF hA h₁.1 h₂.1 h₁.2.2 h₂.2.2 h₁.2.1 h₂.2.1 h12
  exact ⟨⟨S, hS, fun x hx ↦ h₁.2.2 (show x ∈ (R₁ : Set E) ∩ R₂ from hSe ▸ hx).1, hS4,
    by rw [hSe]; exact hq⟩, hSe⟩

/-- two squares inside a ridge with six vertices meet -/
private theorem inter_nonempty_of_le_six (hX : PolytopeSet X) {C C' P : Face X} (hCP : C ≤ P)
    (hC'P : C' ≤ P) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hC'4 : (extremePoints ℝ (C' : Set E)).ncard = 4)
    (hP6 : (extremePoints ℝ (P : Set E)).ncard = 6) : ((C : Set E) ∩ C').Nonempty := by
  have hsub : ∀ {K : Face X}, K ≤ P → extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (P : Set E) :=
    fun {K} hK ↦ by
      have e1 : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
        K.isFaceOf.extremePoints_eq
      have e2 : extremePoints ℝ (P : Set E) = (P : Set E) ∩ extremePoints ℝ X :=
        P.isFaceOf.extremePoints_eq
      rw [e1, e2]
      exact inter_subset_inter_left _ hK
  have hfin : (extremePoints ℝ (P : Set E)).Finite :=
    (P.isFaceOf.polytopeSet hX).extremePoints_finite
  have hu := ncard_union_add_ncard_inter (extremePoints ℝ (C : Set E))
    (extremePoints ℝ (C' : Set E)) (hfin.subset (hsub hCP)) (hfin.subset (hsub hC'P))
  have hle := ncard_le_ncard (union_subset (hsub hCP) (hsub hC'P)) hfin
  obtain ⟨x, hx, hx'⟩ : (extremePoints ℝ (C : Set E) ∩ extremePoints ℝ (C' : Set E)).Nonempty :=
    nonempty_of_ncard_ne_zero (by omega)
  exact ⟨x, extremePoints_subset hx, extremePoints_subset hx'⟩

/-- distinct pairs of prism ridges give distinct squares -/
private theorem sq_ne (hX : PolytopeSet X) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {A₁ A₂ B₁ B₂ : Face X}
    {s t : {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      facetMult X (C : Set E) ≠ 3}}
    (m₁ : A₁.rank = 4 ∧ (extremePoints ℝ (A₁ : Set E)).ncard = 6 ∧ A₁ ≤ F)
    (m₂ : A₂.rank = 4 ∧ (extremePoints ℝ (A₂ : Set E)).ncard = 6 ∧ A₂ ≤ F) (h12 : A₁ ≠ A₂)
    (mB : B₂.rank = 4 ∧ (extremePoints ℝ (B₂ : Set E)).ncard = 6 ∧ B₂ ≤ F)
    (hs : (s.1 : Set E) = (A₁ : Set E) ∩ A₂) (ht : (t.1 : Set E) = (B₁ : Set E) ∩ B₂)
    (hB1 : B₂ ≠ A₁) (hB2 : B₂ ≠ A₂) : s ≠ t := fun hst ↦ by
  have he : (A₁ : Set E) ∩ A₂ = (B₁ : Set E) ∩ B₂ := by rw [← hs, ← ht, hst]
  rcases eq_or_eq_of_inter_le hX hF hA m₁ m₂ h12 mB.1 mB.2.2 (he ▸ inter_subset_right) with
    h | h <;> contradiction

namespace CentralAt

/-- **Source nontriangular (b)**: if the source `F` does not select a `K₄`, it has at least
three nontriangular squares. -/
theorem three_le_natCard_nontriangular [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hK4 : ¬ SelectsK4 F) :
    3 ≤ Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      facetMult X (C : Set E) ≠ 3} := by
  classical
  have := hX.finite_face
  simp only [SelectsK4, not_forall] at hK4
  obtain ⟨C, hC, hC4, hCF, hq⟩ := hK4
  obtain ⟨P, P', hPP', hP, hP', -, -, hPF, hP'F, hP6, hP'6, hPP'C, -, -⟩ :=
    hX.exists_prismRidges_of_square hF hA hC hC4 hCF
  have mP : P.rank = 4 ∧ (extremePoints ℝ (P : Set E)).ncard = 6 ∧ P ≤ F := ⟨hP, hP6, hPF⟩
  have mP' : P'.rank = 4 ∧ (extremePoints ℝ (P' : Set E)).ncard = 6 ∧ P' ≤ F := ⟨hP', hP'6, hP'F⟩
  obtain ⟨Q, Q', mQ, mQ', hQQ', hQP, hQP', hQ'P, hQ'P'⟩ := exists_two_other hX hA mP mP' hPP'
  have hqPP' : facetMult X ((P : Set E) ∩ P') ≠ 3 := by rw [hPP'C]; exact hq
  -- the contrapositive of the transitivity
  have key : ∀ Z : Face X, Z.rank = 4 ∧ (extremePoints ℝ (Z : Set E)).ncard = 6 ∧ Z ≤ F →
      Z ≠ P → Z ≠ P' → ∃ W : Face X, (W = P ∨ W = P') ∧ facetMult X ((W : Set E) ∩ Z) ≠ 3 := by
    intro Z mZ hZP hZP'
    by_contra! h
    exact hqPP' (facetMult_inter_eq_three_trans hX hfull hc h5 h18 hF hA hP mZ.1 hP' hPF
      mZ.2.2 hP'F hP6 mZ.2.1 hP'6 (Ne.symm hZP) hZP' hPP' (h P (Or.inl rfl))
      (by rw [inter_comm]; exact h P' (Or.inr rfl)))
  obtain ⟨W, hW, hWq⟩ := key Q mQ hQP hQP'
  obtain ⟨W', hW', hW'q⟩ := key Q' mQ' hQ'P hQ'P'
  have mW : W.rank = 4 ∧ (extremePoints ℝ (W : Set E)).ncard = 6 ∧ W ≤ F := by
    rcases hW with rfl | rfl <;> assumption
  have mW' : W'.rank = 4 ∧ (extremePoints ℝ (W' : Set E)).ncard = 6 ∧ W' ≤ F := by
    rcases hW' with rfl | rfl <;> assumption
  have hWQ : W ≠ Q := by rintro rfl; rcases hW with h | h <;> contradiction
  have hW'Q' : W' ≠ Q' := by rintro rfl; rcases hW' with h | h <;> contradiction
  have hQ'W : Q' ≠ W := by rintro rfl; rcases hW with h | h <;> contradiction
  obtain ⟨s₁, hs₁⟩ := exists_sq hX hF hA mP mP' hPP' hqPP'
  obtain ⟨s₂, hs₂⟩ := exists_sq hX hF hA mW mQ hWQ hWq
  obtain ⟨s₃, hs₃⟩ := exists_sq hX hF hA mW' mQ' hW'Q' hW'q
  have h12 : s₁ ≠ s₂ := sq_ne hX hF hA mP mP' hPP' mQ hs₁ hs₂ hQP hQP'
  have h13 : s₁ ≠ s₃ := sq_ne hX hF hA mP mP' hPP' mQ' hs₁ hs₃ hQ'P hQ'P'
  have h23 : s₂ ≠ s₃ := sq_ne hX hF hA mW mQ hWQ mQ' hs₂ hs₃ hQ'W (Ne.symm hQQ')
  calc 3 = ({s₁, s₂, s₃} : Set _).ncard := (ncard_eq_three.2 ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩).symm
    _ ≤ (univ : Set _).ncard := ncard_le_ncard (subset_univ _)
    _ = _ := ncard_univ _

/-- **Source nontriangular (c)**: if two disjoint squares of the source `F` are
nontriangular, then `F` has at least four nontriangular squares. -/
theorem four_le_natCard_nontriangular [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {C C' : Face X}
    (hC : C.rank = 3) (hC' : C'.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hC'4 : (extremePoints ℝ (C' : Set E)).ncard = 4) (hCF : C ≤ F) (hC'F : C' ≤ F)
    (hCC' : Disjoint (C : Set E) C') (hq : facetMult X (C : Set E) ≠ 3)
    (hq' : facetMult X (C' : Set E) ≠ 3) :
    4 ≤ Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      facetMult X (C : Set E) ≠ 3} := by
  classical
  have := hX.finite_face
  obtain ⟨P, P', hPP', hP, hP', hCP, hCP', hPF, hP'F, hP6, hP'6, hPP'C, -, -⟩ :=
    hX.exists_prismRidges_of_square hF hA hC hC4 hCF
  obtain ⟨Q, Q', hQQ', hQ, hQ', hC'Q, hC'Q', hQF, hQ'F, hQ6, hQ'6, hQQ'C, -, -⟩ :=
    hX.exists_prismRidges_of_square hF hA hC' hC'4 hC'F
  have mP : P.rank = 4 ∧ (extremePoints ℝ (P : Set E)).ncard = 6 ∧ P ≤ F := ⟨hP, hP6, hPF⟩
  have mP' : P'.rank = 4 ∧ (extremePoints ℝ (P' : Set E)).ncard = 6 ∧ P' ≤ F := ⟨hP', hP'6, hP'F⟩
  have mQ : Q.rank = 4 ∧ (extremePoints ℝ (Q : Set E)).ncard = 6 ∧ Q ≤ F := ⟨hQ, hQ6, hQF⟩
  have mQ' : Q'.rank = 4 ∧ (extremePoints ℝ (Q' : Set E)).ncard = 6 ∧ Q' ≤ F := ⟨hQ', hQ'6, hQ'F⟩
  -- the four ridges are distinct: two squares in one ridge with six vertices meet
  have hdisj : ∀ {K : Face X}, (extremePoints ℝ (K : Set E)).ncard = 6 → C ≤ K → C' ≤ K → False :=
    fun hK6 hCK hC'K ↦ (inter_nonempty_of_le_six hX hCK hC'K hC4 hC'4 hK6).ne_empty
      (disjoint_iff_inter_eq_empty.1 hCC')
  have hQP : Q ≠ P := by rintro rfl; exact hdisj hQ6 hCP hC'Q
  have hQP' : Q ≠ P' := by rintro rfl; exact hdisj hQ6 hCP' hC'Q
  have hQ'P : Q' ≠ P := by rintro rfl; exact hdisj hQ'6 hCP hC'Q'
  have hQ'P' : Q' ≠ P' := by rintro rfl; exact hdisj hQ'6 hCP' hC'Q'
  have hqPP' : facetMult X ((P : Set E) ∩ P') ≠ 3 := by rw [hPP'C]; exact hq
  have hqQQ' : facetMult X ((Q : Set E) ∩ Q') ≠ 3 := by rw [hQQ'C]; exact hq'
  have key : ∀ Z : Face X, Z.rank = 4 ∧ (extremePoints ℝ (Z : Set E)).ncard = 6 ∧ Z ≤ F →
      Z ≠ P → Z ≠ P' → ∃ W : Face X, (W = P ∨ W = P') ∧ facetMult X ((W : Set E) ∩ Z) ≠ 3 := by
    intro Z mZ hZP hZP'
    by_contra! h
    exact hqPP' (facetMult_inter_eq_three_trans hX hfull hc h5 h18 hF hA hP mZ.1 hP' hPF
      mZ.2.2 hP'F hP6 mZ.2.1 hP'6 (Ne.symm hZP) hZP' hPP' (h P (Or.inl rfl))
      (by rw [inter_comm]; exact h P' (Or.inr rfl)))
  obtain ⟨W, hW, hWq⟩ := key Q mQ hQP hQP'
  obtain ⟨W', hW', hW'q⟩ := key Q' mQ' hQ'P hQ'P'
  have mW : W.rank = 4 ∧ (extremePoints ℝ (W : Set E)).ncard = 6 ∧ W ≤ F := by
    rcases hW with rfl | rfl <;> assumption
  have mW' : W'.rank = 4 ∧ (extremePoints ℝ (W' : Set E)).ncard = 6 ∧ W' ≤ F := by
    rcases hW' with rfl | rfl <;> assumption
  have hWQ : W ≠ Q := by rintro rfl; rcases hW with h | h <;> contradiction
  have hWQ' : W ≠ Q' := by rintro rfl; rcases hW with h | h <;> contradiction
  have hW'Q : W' ≠ Q := by rintro rfl; rcases hW' with h | h <;> contradiction
  have hW'Q' : W' ≠ Q' := by rintro rfl; rcases hW' with h | h <;> contradiction
  obtain ⟨s₁, hs₁⟩ := exists_sq hX hF hA mP mP' hPP' hqPP'
  obtain ⟨s₂, hs₂⟩ := exists_sq hX hF hA mQ mQ' hQQ' hqQQ'
  obtain ⟨s₃, hs₃⟩ := exists_sq hX hF hA mW mQ hWQ hWq
  obtain ⟨s₄, hs₄⟩ := exists_sq hX hF hA mW' mQ' hW'Q' hW'q
  have h12 : s₁ ≠ s₂ := sq_ne hX hF hA mP mP' hPP' mQ' hs₁ hs₂ hQ'P hQ'P'
  have h13 : s₁ ≠ s₃ := sq_ne hX hF hA mP mP' hPP' mQ hs₁ hs₃ hQP hQP'
  have h14 : s₁ ≠ s₄ := sq_ne hX hF hA mP mP' hPP' mQ' hs₁ hs₄ hQ'P hQ'P'
  have h23 : s₂ ≠ s₃ := sq_ne hX hF hA mQ mQ' hQQ' mW hs₂ (hs₃.trans (inter_comm _ _)) hWQ hWQ'
  have h24 : s₂ ≠ s₄ := sq_ne hX hF hA mQ mQ' hQQ' mW' hs₂ (hs₄.trans (inter_comm _ _)) hW'Q hW'Q'
  have h34 : s₃ ≠ s₄ := sq_ne hX hF hA mW mQ hWQ mQ' hs₃ hs₄ (fun e ↦ hWQ' e.symm) (Ne.symm hQQ')
  have hcard : ({s₁, s₂, s₃, s₄} : Set _).ncard = 4 := by
    rw [ncard_insert_of_notMem (by simp [h12, h13, h14]),
      ncard_insert_of_notMem (by simp [h23, h24]), ncard_pair h34]
  calc 4 = ({s₁, s₂, s₃, s₄} : Set _).ncard := hcard.symm
    _ ≤ (univ : Set _).ncard := ncard_le_ncard (subset_univ _)
    _ = _ := ncard_univ _

/-- **Source nontriangular (d)**: if the three squares of a ridge `R ≤ F` with six vertices
are nontriangular, and some square of `F` not contained in `R` is nontriangular, then `F` has at
least five nontriangular squares. -/
theorem five_le_natCard_nontriangular [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X} (hF : F.rank = 5)
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) {R : Face X}
    (hR : R.rank = 4) (hRF : R ≤ F) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hRq : ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 → C ≤ R →
      facetMult X (C : Set E) ≠ 3)
    {C' : Face X} (hC' : C'.rank = 3) (hC'4 : (extremePoints ℝ (C' : Set E)).ncard = 4)
    (hC'F : C' ≤ F) (hC'R : ¬ C' ≤ R) (hq' : facetMult X (C' : Set E) ≠ 3) :
    5 ≤ Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      facetMult X (C : Set E) ≠ 3} := by
  classical
  have := hX.finite_face
  have mR : R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 6 ∧ R ≤ F := ⟨hR, hR6, hRF⟩
  obtain ⟨Q, Q', hQQ', hQ, hQ', -, -, hQF, hQ'F, hQ6, hQ'6, hQQ'C, -, -⟩ :=
    hX.exists_prismRidges_of_square hF hA hC' hC'4 hC'F
  have mQ : Q.rank = 4 ∧ (extremePoints ℝ (Q : Set E)).ncard = 6 ∧ Q ≤ F := ⟨hQ, hQ6, hQF⟩
  have mQ' : Q'.rank = 4 ∧ (extremePoints ℝ (Q' : Set E)).ncard = 6 ∧ Q' ≤ F := ⟨hQ', hQ'6, hQ'F⟩
  have hRQ : R ≠ Q := by
    rintro rfl; exact hC'R (fun x hx ↦ (show x ∈ (R : Set E) ∩ Q' from hQQ'C ▸ hx).1)
  have hRQ' : R ≠ Q' := by
    rintro rfl; exact hC'R (fun x hx ↦ (show x ∈ (Q : Set E) ∩ R from hQQ'C ▸ hx).2)
  -- the fourth prism ridge `Z`
  obtain ⟨Z, mZ, hZR, hZQ, hZQ'⟩ : ∃ Z : Face X,
      (Z.rank = 4 ∧ (extremePoints ℝ (Z : Set E)).ncard = 6 ∧ Z ≤ F) ∧ Z ≠ R ∧ Z ≠ Q ∧ Z ≠ Q' := by
    obtain ⟨Z₁, Z₂, m₁, m₂, h12, h1Q, h1Q', h2Q, h2Q'⟩ := exists_two_other hX hA mQ mQ' hQQ'
    by_cases h : Z₁ = R
    · exact ⟨Z₂, m₂, fun e ↦ h12 (h.trans e.symm), h2Q, h2Q'⟩
    · exact ⟨Z₁, m₁, h, h1Q, h1Q'⟩
  -- the squares in `R` are nontriangular
  have hqR : ∀ Y : Face X, Y.rank = 4 ∧ (extremePoints ℝ (Y : Set E)).ncard = 6 ∧ Y ≤ F →
      R ≠ Y → facetMult X ((R : Set E) ∩ Y) ≠ 3 := fun Y mY hRY ↦ by
    obtain ⟨S, hS, hS4, hSe, -⟩ :=
      hX.exists_square_eq_inter_of_typeA hF hA hR mY.1 hRF mY.2.2 hR6 mY.2.1 hRY
    rw [← hSe]
    exact hRq S hS hS4 (fun x hx ↦ (show x ∈ (R : Set E) ∩ Y from hSe ▸ hx).1)
  have hqQQ' : facetMult X ((Q : Set E) ∩ Q') ≠ 3 := by rw [hQQ'C]; exact hq'
  -- transitivity: `Q ∩ Z` or `Q' ∩ Z` is nontriangular
  obtain ⟨W, hW, hWq⟩ : ∃ W : Face X, (W = Q ∨ W = Q') ∧ facetMult X ((W : Set E) ∩ Z) ≠ 3 := by
    by_contra! h
    exact hqQQ' (facetMult_inter_eq_three_trans hX hfull hc h5 h18 hF hA hQ mZ.1 hQ' hQF
      mZ.2.2 hQ'F hQ6 mZ.2.1 hQ'6 (Ne.symm hZQ) hZQ' hQQ' (h Q (Or.inl rfl))
      (by rw [inter_comm]; exact h Q' (Or.inr rfl)))
  have mW : W.rank = 4 ∧ (extremePoints ℝ (W : Set E)).ncard = 6 ∧ W ≤ F := by
    rcases hW with rfl | rfl <;> assumption
  have hWZ : W ≠ Z := by rintro rfl; rcases hW with h | h <;> contradiction
  have hWR : W ≠ R := by rintro rfl; rcases hW with h | h <;> contradiction
  obtain ⟨s₁, hs₁⟩ := exists_sq hX hF hA mR mQ hRQ (hqR Q mQ hRQ)
  obtain ⟨s₂, hs₂⟩ := exists_sq hX hF hA mR mQ' hRQ' (hqR Q' mQ' hRQ')
  obtain ⟨s₃, hs₃⟩ := exists_sq hX hF hA mR mZ (Ne.symm hZR) (hqR Z mZ (Ne.symm hZR))
  obtain ⟨s₄, hs₄⟩ := exists_sq hX hF hA mQ mQ' hQQ' hqQQ'
  obtain ⟨s₅, hs₅⟩ := exists_sq hX hF hA mW mZ hWZ hWq
  have h12 : s₁ ≠ s₂ := sq_ne hX hF hA mR mQ hRQ mQ' hs₁ hs₂ (Ne.symm hRQ') (Ne.symm hQQ')
  have h13 : s₁ ≠ s₃ := sq_ne hX hF hA mR mQ hRQ mZ hs₁ hs₃ hZR hZQ
  have h14 : s₁ ≠ s₄ := sq_ne hX hF hA mR mQ hRQ mQ' hs₁ hs₄ (Ne.symm hRQ') (Ne.symm hQQ')
  have h15 : s₁ ≠ s₅ := sq_ne hX hF hA mR mQ hRQ mZ hs₁ hs₅ hZR hZQ
  have h23 : s₂ ≠ s₃ := sq_ne hX hF hA mR mQ' hRQ' mZ hs₂ hs₃ hZR hZQ'
  have h24 : s₂ ≠ s₄ := sq_ne hX hF hA mR mQ' hRQ' mQ hs₂ (hs₄.trans (inter_comm _ _))
    (Ne.symm hRQ) hQQ'
  have h25 : s₂ ≠ s₅ := sq_ne hX hF hA mR mQ' hRQ' mZ hs₂ hs₅ hZR hZQ'
  have h34 : s₃ ≠ s₄ := sq_ne hX hF hA mR mZ (Ne.symm hZR) mQ' hs₃ hs₄ (Ne.symm hRQ')
    (Ne.symm hZQ')
  have h35 : s₃ ≠ s₅ := sq_ne hX hF hA mZ mR hZR mW (hs₃.trans (inter_comm _ _))
    (hs₅.trans (inter_comm _ _)) hWZ hWR
  have h45 : s₄ ≠ s₅ := sq_ne hX hF hA mQ mQ' hQQ' mZ hs₄ hs₅ hZQ hZQ'
  have hcard : ({s₁, s₂, s₃, s₄, s₅} : Set _).ncard = 5 := by
    rw [ncard_insert_of_notMem (by simp [h12, h13, h14, h15]),
      ncard_insert_of_notMem (by simp [h23, h24, h25]),
      ncard_insert_of_notMem (by simp [h34, h35]), ncard_pair h45]
  calc 5 = ({s₁, s₂, s₃, s₄, s₅} : Set _).ncard := hcard.symm
    _ ≤ (univ : Set _).ncard := ncard_le_ncard (subset_univ _)
    _ = _ := ncard_univ _

end CentralAt

end KalaiD5
