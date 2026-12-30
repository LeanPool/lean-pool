/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.Algebra

/-! # Hook dimension ratio on a rectangular grid -/

public section
namespace LiebAll.Rank
open Finset Lieb Lieb.SWD Lieb.Durfee Lieb.Durfee.HD7

/-!
The square identity in ProductInputSoundness ties the number of variables
to the width. Here the complementary sites occupy a rectangle of width
b₀ and height q. The argument is adapted from the square proof.
-/

private theorem rect_compl (γ : YoungDiagram) {q b₀ : ℕ}
    (hrow : γ.rowLen 0 ≤ b₀) (hcol : γ.colLen 0 ≤ q) :
    range ((q + b₀)) \ (univ : Finset (Fin q)).image (shiftedRowLen γ q) =
      (range b₀).image (fun j => q + j - γ.colLen j) := by
  set A := (univ : Finset (Fin q)).image (shiftedRowLen γ q)
  set C := (range b₀).image (fun j => q + j - γ.colLen j)
  have hA_sub : A ⊆ range ((q + b₀)) := by
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range]; unfold shiftedRowLen
    have := γ.rowLen_anti 0 i.val (Nat.zero_le _); omega
  have hC_sub : C ⊆ range ((q + b₀)) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range] at hj ⊢; omega
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro u huA huC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 huA
    obtain ⟨j, hj, hEq⟩ := Finset.mem_image.1 huC
    rw [Finset.mem_range] at hj
    have hci : γ.colLen j ≤ q := (γ.colLen_anti 0 j (Nat.zero_le _)).trans hcol
    have heq' : γ.rowLen i.val + γ.colLen j = i.val + j + 1 := by
      unfold shiftedRowLen at hEq; omega
    by_cases hmem : (i.val, j) ∈ γ
    · have h1 : j < γ.rowLen i.val := (YoungDiagram.mem_iff_lt_rowLen).1 hmem
      have h2 : i.val < γ.colLen j := (YoungDiagram.mem_iff_lt_colLen).1 hmem
      omega
    · have h1 : γ.rowLen i.val ≤ j := not_lt.1 fun h => hmem ((YoungDiagram.mem_iff_lt_rowLen).2 h)
      have h2 : γ.colLen j ≤ i.val := not_lt.1 fun h => hmem ((YoungDiagram.mem_iff_lt_colLen).2 h)
      omega
  have hA_inj : Function.Injective (shiftedRowLen γ q) := fun i₁ i₂ h => by
    unfold shiftedRowLen at h
    rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · have := γ.rowLen_anti i₁.val i₂.val hlt.le; omega
    · exact Fin.ext heq
    · have := γ.rowLen_anti i₂.val i₁.val hgt.le; omega
  have hC_inj : Set.InjOn (fun j => q + j - γ.colLen j) (range b₀ : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ h
    dsimp only at h
    have hc1 : γ.colLen j₁ ≤ q := (γ.colLen_anti 0 j₁ (Nat.zero_le _)).trans hcol
    have hc2 : γ.colLen j₂ ≤ q := (γ.colLen_anti 0 j₂ (Nat.zero_le _)).trans hcol
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · have := γ.colLen_anti j₁ j₂ hlt.le; omega
    · exact heq
    · have := γ.colLen_anti j₂ j₁ hgt.le; omega
  have hcardA : A.card = q := by
    rw [Finset.card_image_of_injective _ hA_inj, Finset.card_univ, Fintype.card_fin]
  have hcardC : C.card = b₀ := by
    rw [Finset.card_image_of_injOn hC_inj, Finset.card_range]
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro u hu
    exact Finset.mem_sdiff.2 ⟨hC_sub hu, fun huA => Finset.disjoint_left.1 hdisj huA hu⟩
  · rw [Finset.card_sdiff_of_subset hA_sub, Finset.card_range, hcardA, hcardC]; omega

open scoped Classical ComplexOrder in
private theorem rectangular_removed_column_length :
    ∀ {_q : ℕ},
    ∀ {b₀ : ℕ},
    ∀ {γ : YoungDiagram},
    ∀ {J : Finset (ℕ × ℕ)},
    ∀ (_hrow : γ.rowLen 0 = b₀),
    ∀ (_hJ : IsLegalRemoval γ J),
    let μ := removeDiag γ J
    ∀ (_hμle : μ ≤ γ),
    ∀ j < b₀, μ.colLen j =
    if (γ.colLen j - 1, j) ∈ J then γ.colLen j - 1 else γ.colLen j := by
  classical
  intro q b₀ γ J hrow hJ μ hμle j hj
  have hpos : 0 < γ.colLen j :=
    (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 (hrow ▸ hj))
  by_cases hmem : (γ.colLen j - 1, j) ∈ J
  · rw [ite_eq_left hmem]
    apply le_antisymm
    · by_contra hgt
      have hlt : γ.colLen j - 1 < μ.colLen j := by omega
      have hinμ : (γ.colLen j - 1, j) ∈ μ.cells :=
        (YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_colLen).2 hlt)
      rw [removeDiag_cells hJ] at hinμ
      exact (Finset.mem_sdiff.1 hinμ).2 hmem
    · by_cases h0 : γ.colLen j - 1 = 0
      · omega
      · have hprev : (γ.colLen j - 2, j) ∈ μ.cells := by
          rw [removeDiag_cells hJ, Finset.mem_sdiff]
          refine ⟨(YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_colLen).2 (by omega)),
            fun hJ' => ?_⟩
          have hsd := sdiff_removeDiag_cells hJ
          have hcol_eq : (γ.colLen j - 2, j) = (γ.colLen j - 1, j) :=
            (isHorizStripOver_removeDiag hJ).2 _ (hsd.symm ▸ hJ') _
              (hsd.symm ▸ hmem) rfl
          have := (Prod.mk.inj hcol_eq).1; omega
        have := (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_cells _).1 hprev)
        omega
  · rw [ite_eq_right hmem]
    apply le_antisymm
    · by_contra hgt
      have hlt : γ.colLen j < μ.colLen j := by omega
      have hinμ : (γ.colLen j, j) ∈ μ := (YoungDiagram.mem_iff_lt_colLen).2 hlt
      have hinγ : (γ.colLen j, j) ∈ γ := hμle hinμ
      have := (YoungDiagram.mem_iff_lt_colLen).1 hinγ; omega
    · have hbot : (γ.colLen j - 1, j) ∈ μ.cells := by
        rw [removeDiag_cells hJ, Finset.mem_sdiff]
        exact ⟨(YoungDiagram.mem_cells _).2 ((YoungDiagram.mem_iff_lt_colLen).2 (by omega)), hmem⟩
      have := (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_cells _).1 hbot)
      omega

open scoped Classical ComplexOrder in
private theorem rectangular_shifted_column_set :
    ∀ {q : ℕ},
    ∀ {b₀ : ℕ},
    ∀ {γ : YoungDiagram},
    ∀ {J : Finset (ℕ × ℕ)},
    ∀ (_hrow : γ.rowLen 0 = b₀),
    ∀ (_hcol : γ.colLen 0 < q),
    let Z := fullStrip γ
    let μ := removeDiag γ J
    ∀ (_hμcol_j : ∀ j < b₀, μ.colLen j =
          if (γ.colLen j - 1, j) ∈ J then γ.colLen j - 1 else γ.colLen j),
    let b : ℕ × ℕ → ℕ := fun x => ((q : ℤ) - 1 + boxContent x).toNat
    let b' : ℕ × ℕ → ℕ := fun x => if x ∈ J then b x + 1 else b x
    ∀ (_hb_eq : ∀ x ∈ Z, (b x : ℤ) = (q : ℤ) - 1 + boxContent x ∧ b x + 1 < (q + b₀)),
    (range b₀).image (fun j => q + j - μ.colLen j) = Z.image b' := by
  classical
  intro q b₀ γ J hrow hcol Z μ hμcol_j b b' hb_eq
  ext u
  simp only [Finset.mem_image, Finset.mem_range, Z, fullStrip]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : j < γ.rowLen 0 := hrow.symm ▸ hj
    have h1 : 0 < γ.colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj')
    have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
    refine ⟨(γ.colLen j - 1, j), ⟨j, hj', rfl⟩, ?_⟩
    have hval := (hb_eq (γ.colLen j - 1, j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj', rfl⟩)).1
    simp only [boxContent] at hval
    rw [hμcol_j j hj]
    simp only [b']
    split_ifs <;> omega
  · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
    have h1 : 0 < γ.colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj)
    have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
    refine ⟨j, hrow ▸ hj, ?_⟩
    have hval := (hb_eq (γ.colLen j - 1, j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)).1
    simp only [boxContent] at hval
    rw [hμcol_j j (hrow ▸ hj)]
    simp only [b']
    split_ifs <;> omega

open scoped Classical ComplexOrder in
private theorem rectangular_shifted_product_ratio :
    ∀ {q : ℕ},
    ∀ {b₀ : ℕ},
    ∀ {γ : YoungDiagram},
    ∀ {J : Finset (ℕ × ℕ)},
    let Z := fullStrip γ
    ∀ (_hJZ : J ⊆ Z),
    let b : ℕ × ℕ → ℕ := fun x => ((q : ℤ) - 1 + boxContent x).toNat
    let b' : ℕ × ℕ → ℕ := fun x => if x ∈ J then b x + 1 else b x
    ∀ (_hb_eq : ∀ x ∈ Z, (b x : ℤ) = (q : ℤ) - 1 + boxContent x ∧ b x + 1 < (q + b₀)),
    ∀ (_hb_inj : Set.InjOn b (Z : Set (ℕ × ℕ))),
    ∀ (_hb'_inj : Set.InjOn b' (Z : Set (ℕ × ℕ))),
    (∏ u ∈ Z.image b', ((u.factorial : ℚ) * (((q + b₀) - 1 - u).factorial : ℚ))) *
            (∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ))) =
          (∏ u ∈ Z.image b, ((u.factorial : ℚ) * (((q + b₀) - 1 - u).factorial : ℚ))) *
            (∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) := by
  classical
  intro q b₀ γ J Z hJZ b b' hb_eq hb_inj hb'_inj
  rw [Finset.prod_image (fun x hx y hy h => hb'_inj hx hy h),
    Finset.prod_image (fun x hx y hy h => hb_inj hx hy h),
    ← Finset.prod_sdiff hJZ, ← Finset.prod_sdiff hJZ]
  have hZJ_eq : ∏ x ∈ Z \ J, ((b' x).factorial : ℚ) * (((q + b₀) - 1 - b' x).factorial : ℚ) =
      ∏ x ∈ Z \ J, ((b x).factorial : ℚ) * (((q + b₀) - 1 - b x).factorial : ℚ) :=
    Finset.prod_congr rfl fun x hx => by simp [b', (Finset.mem_sdiff.1 hx).2]
  rw [hZJ_eq, mul_assoc, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x hx => ?_
  simp only [b', hx, ↓reduceIte]
  have hbx := hb_eq x (hJZ hx)
  have hsub : (q + b₀) - 1 - b x = ((q + b₀) - 1 - (b x + 1)) + 1 := by omega
  rw [Nat.factorial_succ (b x), hsub, Nat.factorial_succ ((q + b₀) - 1 - (b x + 1))]
  have h1 : ((b x + 1 : ℕ) : ℚ) = (q : ℚ) + (boxContent x : ℚ) := by
    have : ((b x : ℤ) + 1) = (q : ℤ) + boxContent x := by omega
    exact_mod_cast this
  have h2 : (((q + b₀) - 1 - (b x + 1) + 1 : ℕ) : ℚ) = (b₀ : ℚ) - (boxContent x : ℚ) := by
    have : (((q + b₀) - 1 - (b x + 1) + 1 : ℕ) : ℤ) = (b₀ : ℤ) - boxContent x := by omega
    exact_mod_cast this
  rw [Nat.cast_mul, Nat.cast_mul, h1, h2]
  ring

open scoped Classical ComplexOrder in
private theorem rectangular_vandermonde_ratio :
    ∀ {q : ℕ},
    ∀ {b₀ : ℕ},
    ∀ {γ : YoungDiagram},
    ∀ {J : Finset (ℕ × ℕ)},
    let Z := fullStrip γ
    ∀ (_hJZ : J ⊆ Z),
    let b : ℕ × ℕ → ℕ := fun x => ((q : ℤ) - 1 + boxContent x).toNat
    let b' : ℕ × ℕ → ℕ := fun x => if x ∈ J then b x + 1 else b x
    ∀ (_hb_eq : ∀ x ∈ Z, (b x : ℤ) = (q : ℤ) - 1 + boxContent x ∧ b x + 1 < (q + b₀)),
    ∀ (_hb_inj : Set.InjOn b (Z : Set (ℕ × ℕ))),
    ∀ (_hb'_inj : Set.InjOn b' (Z : Set (ℕ × ℕ))),
    setVand (Z.image b') = sliceWeight J Z * setVand (Z.image b) := by
  classical
  intro q b₀ γ J Z hJZ b b' hb_eq hb_inj hb'_inj
  have hsq_eq : setVand (Z.image b') ^ 2 = sliceWeight J Z ^ 2 * setVand (Z.image b) ^ 2 := by
    rw [setVand_sq, setVand_sq,
      Finset.prod_image (fun x hx y hy h => hb'_inj hx hy h),
      Finset.prod_image (fun x hx y hy h => hb_inj hx hy h)]
    have hinner : ∀ (f : ℕ × ℕ → ℕ), Set.InjOn f (Z : Set (ℕ × ℕ)) →
        ∏ x ∈ Z, ∏ y ∈ (Z.image f).erase (f x), |(y : ℚ) - (f x : ℚ)| =
          ∏ x ∈ Z, ∏ y ∈ Z.erase x, |(f y : ℚ) - (f x : ℚ)| := by
      intro f hf
      refine Finset.prod_congr rfl fun x hx => ?_
      have himg : (Z.image f).erase (f x) = (Z.erase x).image f := by
        ext u; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, y, hy, rfl⟩; exact ⟨y, ⟨fun h => hne (h ▸ rfl), hy⟩, rfl⟩
        · rintro ⟨y, ⟨hne, hy⟩, rfl⟩; exact ⟨fun h => hne (hf hy hx h), y, hy, rfl⟩
      rw [himg, Finset.prod_image (fun y₁ hy₁ y₂ hy₂ h =>
        hf (Finset.mem_erase.1 hy₁).2 (Finset.mem_erase.1 hy₂).2 h)]
    rw [hinner b' hb'_inj, hinner b hb_inj]
    -- Split `x ∈ Z` into `J` and `Z \ J`, and `y ∈ Z.erase x` into `J` and `Z \ J`
    have hsplit2 : ∀ (f : ℕ × ℕ → ℕ),
        ∏ x ∈ Z, ∏ y ∈ Z.erase x, |(f y : ℚ) - (f x : ℚ)| =
          (∏ x ∈ J, ∏ y ∈ J.erase x, |(f y : ℚ) - (f x : ℚ)|) *
          (∏ x ∈ Z \ J, ∏ y ∈ (Z \ J).erase x, |(f y : ℚ) - (f x : ℚ)|) *
          (∏ x ∈ J, ∏ y ∈ Z \ J, |(f y : ℚ) - (f x : ℚ)|) ^ 2 := by
      intro f
      rw [← Finset.prod_sdiff hJZ, mul_comm (∏ x ∈ Z \ J, _)]
      have hJ_split : ∀ x ∈ J,
          ∏ y ∈ Z.erase x, |(f y : ℚ) - (f x : ℚ)| =
            (∏ y ∈ J.erase x, |(f y : ℚ) - (f x : ℚ)|) *
            (∏ y ∈ Z \ J, |(f y : ℚ) - (f x : ℚ)|) := by
        intro x hx
        have heq : Z.erase x = J.erase x ∪ (Z \ J) := by
          ext y; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨hne, hyZ⟩; by_cases hyJ : y ∈ J
            · exact Or.inl ⟨hne, hyJ⟩
            · exact Or.inr ⟨hyZ, hyJ⟩
          · rintro (⟨hne, hyJ⟩ | ⟨hyZ, hyJ⟩)
            · exact ⟨hne, hJZ hyJ⟩
            · exact ⟨fun h => hyJ (h ▸ hx), hyZ⟩
        have hd : Disjoint (J.erase x) (Z \ J) :=
          Finset.disjoint_of_subset_left (Finset.erase_subset _ _) Finset.disjoint_sdiff
        rw [heq, Finset.prod_union hd]
      have hZJ_split : ∀ x ∈ Z \ J,
          ∏ y ∈ Z.erase x, |(f y : ℚ) - (f x : ℚ)| =
            (∏ y ∈ (Z \ J).erase x, |(f y : ℚ) - (f x : ℚ)|) *
            (∏ y ∈ J, |(f y : ℚ) - (f x : ℚ)|) := by
        intro x hx
        have hxJ : x ∉ J := (Finset.mem_sdiff.1 hx).2
        have heq : Z.erase x = (Z \ J).erase x ∪ J := by
          ext y; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨hne, hyZ⟩; by_cases hyJ : y ∈ J
            · exact Or.inr hyJ
            · exact Or.inl ⟨hne, hyZ, hyJ⟩
          · rintro (⟨hne, hyZ, _⟩ | hyJ)
            · exact ⟨hne, hyZ⟩
            · exact ⟨fun h => hxJ (h ▸ hyJ), hJZ hyJ⟩
        have hd : Disjoint ((Z \ J).erase x) J :=
          Finset.disjoint_of_subset_left (Finset.erase_subset _ _) Finset.disjoint_sdiff.symm
        rw [heq, Finset.prod_union hd]
      rw [Finset.prod_congr rfl hJ_split, Finset.prod_congr rfl hZJ_split,
        Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hcomm : ∏ x ∈ Z \ J, ∏ y ∈ J, |(f y : ℚ) - (f x : ℚ)| =
          ∏ x ∈ J, ∏ y ∈ Z \ J, |(f y : ℚ) - (f x : ℚ)| := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => abs_sub_comm _ _
      rw [hcomm]; ring
    rw [hsplit2 b', hsplit2 b]
    have hJJ : ∏ x ∈ J, ∏ y ∈ J.erase x, |(b' y : ℚ) - (b' x : ℚ)| =
        ∏ x ∈ J, ∏ y ∈ J.erase x, |(b y : ℚ) - (b x : ℚ)| := by
      refine Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun y hy => ?_
      have hyJ := (Finset.mem_erase.1 hy).2
      simp only [b', hx, hyJ, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    have hZZ : ∏ x ∈ Z \ J, ∏ y ∈ (Z \ J).erase x, |(b' y : ℚ) - (b' x : ℚ)| =
        ∏ x ∈ Z \ J, ∏ y ∈ (Z \ J).erase x, |(b y : ℚ) - (b x : ℚ)| := by
      refine Finset.prod_congr rfl fun x hx => Finset.prod_congr rfl fun y hy => ?_
      have hxJ := (Finset.mem_sdiff.1 hx).2
      have hyJ := (Finset.mem_sdiff.1 (Finset.mem_erase.1 hy).2).2
      simp only [b', hxJ, hyJ, ↓reduceIte]
    have hcross : ∏ x ∈ J, ∏ y ∈ Z \ J, |(b' y : ℚ) - (b' x : ℚ)| =
        sliceWeight J Z * ∏ x ∈ J, ∏ y ∈ Z \ J, |(b y : ℚ) - (b x : ℚ)| := by
      unfold sliceWeight
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y hy => ?_
      have hxZ := hJZ hx
      have hyZ := (Finset.mem_sdiff.1 hy).1
      have hyJ := (Finset.mem_sdiff.1 hy).2
      simp only [b', hx, hyJ, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hbx := (hb_eq x hxZ).1
      have hby := (hb_eq y hyZ).1
      set d : ℤ := boxContent x - boxContent y
      have hd_eq : (b x : ℚ) - (b y : ℚ) = (d : ℚ) := by
        have : (b x : ℤ) - (b y : ℤ) = d := by omega
        exact_mod_cast this
      have hc_eq : (boxContent x : ℚ) - (boxContent y : ℚ) = (d : ℚ) := by
        simp [d]
      have hd_ne : d ≠ 0 := sub_ne_zero.2 fun h =>
        hyJ ((boxContent_injOn_fullStrip γ hxZ hyZ h) ▸ hx)
      have hleft : |(b y : ℚ) - ((b x : ℚ) + 1)| = |((d + 1 : ℤ) : ℚ)| := by
        have : (b y : ℚ) - ((b x : ℚ) + 1) = -((d + 1 : ℤ) : ℚ) := by push_cast; linarith
        rw [this, abs_neg]
      have hright : |(b y : ℚ) - (b x : ℚ)| = |(d : ℚ)| := by
        have : (b y : ℚ) - (b x : ℚ) = -(d : ℚ) := by linarith
        rw [this, abs_neg]
      rw [hleft, hright, hc_eq]
      have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd_ne
      have hfrac : (1 + 1 / (d : ℚ)) * |(d : ℚ)| = |((d + 1 : ℤ) : ℚ)| := by
        rcases lt_or_gt_of_ne hd_ne with hlt | hgt
        · have h1 : (d : ℚ) < 0 := Int.cast_lt_zero.2 hlt
          have h2 : ((d + 1 : ℤ) : ℚ) ≤ 0 := by exact_mod_cast (by omega : d + 1 ≤ 0)
          rw [abs_of_neg h1, abs_of_nonpos h2]; push_cast; field_simp
        · have h1 : (0 : ℚ) < (d : ℚ) := Int.cast_pos.2 hgt
          have h2 : (0 : ℚ) ≤ ((d + 1 : ℤ) : ℚ) := by exact_mod_cast (by omega : 0 ≤ d + 1)
          rw [abs_of_pos h1, abs_of_nonneg h2]; push_cast; field_simp
      exact hfrac.symm
    rw [hJJ, hZZ, hcross]; ring
  have hsw_nn : (0 : ℚ) ≤ sliceWeight J Z := by
    refine Finset.prod_nonneg fun x hx => Finset.prod_nonneg fun y hy => ?_
    have hxZ := hJZ hx
    have hyZ := (Finset.mem_sdiff.1 hy).1
    have hyJ := (Finset.mem_sdiff.1 hy).2
    set d : ℤ := boxContent x - boxContent y
    have hd : d ≠ 0 := sub_ne_zero.2 fun h => hyJ ((boxContent_injOn_fullStrip γ hxZ hyZ h) ▸ hx)
    have hcast : (d : ℚ) = (boxContent x : ℚ) - (boxContent y : ℚ) := by simp [d]
    rw [← hcast]
    have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 hd
    have h1 : (1 : ℚ) + 1 / (d : ℚ) = ((d + 1 : ℤ) : ℚ) / (d : ℚ) := by push_cast; field_simp
    rw [h1]
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · exact div_nonneg_of_nonpos (by exact_mod_cast (by omega : d + 1 ≤
        0)) (by exact_mod_cast hlt.le)
    · exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ d + 1)) (by exact_mod_cast hgt.le)
  have hLpos := setVand_pos (Z.image b')
  have hRnn : (0 : ℚ) ≤ sliceWeight J Z * setVand (Z.image b) :=
    mul_nonneg hsw_nn (setVand_pos _).le
  nlinarith

private theorem rect_schur {q b₀ : ℕ} {γ : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hrow : γ.rowLen 0 = b₀) (hcol : γ.colLen 0 < q) (hJ : IsLegalRemoval γ J) :
    (sliceWeight J (fullStrip γ) : ℝ) *
      (schurPoly γ (fun _ : Fin q => (1 : ℝ)) /
        schurPoly (removeDiag γ J) (fun _ : Fin q => (1 : ℝ))) =
      ∏ x ∈ J, (((q : ℝ) + (boxContent x : ℝ)) / ((b₀ : ℝ) - (boxContent x : ℝ))) := by
  set Z := fullStrip γ
  set μ := removeDiag γ J
  have hJZ : J ⊆ Z := subset_fullStrip_of_isLegalRemoval hJ
  have hμle : μ ≤ γ := (isHorizStripOver_removeDiag hJ).1
  have hμrow : μ.rowLen 0 ≤ b₀ := ((le_iff_rowLen_le _ _).1 hμle 0).trans hrow.le
  have hμcol : μ.colLen 0 < q := (Nat.lt_of_le_of_lt (by
    rw [← YoungAux.rowLen_eq_zero_iff]
    have h1 := (le_iff_rowLen_le _ _).1 hμle (γ.colLen 0)
    rw [(YoungAux.rowLen_eq_zero_iff _ _).2 le_rfl] at h1
    omega) hcol)
  have hμcol_j : ∀ j < b₀, μ.colLen j =
      if (γ.colLen j - 1, j) ∈ J then γ.colLen j - 1 else γ.colLen j :=
    @rectangular_removed_column_length q b₀ γ J hrow hJ hμle
  -- Express `C(γ)` and `C(μ)` via `b : Z → ℕ` and `b' : Z → ℕ`
  let b : ℕ × ℕ → ℕ := fun x => ((q : ℤ) - 1 + boxContent x).toNat
  let b' : ℕ × ℕ → ℕ := fun x => if x ∈ J then b x + 1 else b x
  have hb_eq : ∀ x ∈ Z, (b x : ℤ) = (q : ℤ) - 1 + boxContent x ∧ b x + 1 < (q + b₀) := by
    intro x hx
    simp only [Z, fullStrip, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have h1 : 0 < γ.colLen j :=
      (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj)
    have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
    have hpos : (0 : ℤ) ≤ (q : ℤ) - 1 + boxContent (γ.colLen j - 1, j) := by
      simp only [boxContent]; omega
    have hval : (b (γ.colLen j - 1, j) : ℤ) = (q : ℤ) - 1 + boxContent (γ.colLen j - 1, j) :=
      Int.toNat_of_nonneg hpos
    refine ⟨hval, ?_⟩
    simp only [boxContent] at hval; omega
  have hb_inj : Set.InjOn b (Z : Set (ℕ × ℕ)) := fun x hx y hy h => by
    have h1 := (hb_eq x hx).1
    have h2 := (hb_eq y hy).1
    have hcast : (b x : ℤ) = (b y : ℤ) := congrArg Nat.cast h
    exact boxContent_injOn_fullStrip γ hx hy (by omega)
  have hCγ : (range b₀).image (fun j => q + j - γ.colLen j) = Z.image b := by
    ext u
    simp only [Finset.mem_image, Finset.mem_range, Z, fullStrip]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < γ.rowLen 0 := hrow.symm ▸ hj
      have h1 : 0 < γ.colLen j :=
        (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj')
      have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
      refine ⟨(γ.colLen j - 1, j), ⟨j, hj', rfl⟩, ?_⟩
      have hval := (hb_eq (γ.colLen j - 1, j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj',
        rfl⟩)).1
      simp only [boxContent] at hval; omega
    · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
      have h1 : 0 < γ.colLen j :=
        (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hj)
      have h2 : γ.colLen j ≤ γ.colLen 0 := γ.colLen_anti 0 j (Nat.zero_le _)
      refine ⟨j, hrow ▸ hj, ?_⟩
      have hval := (hb_eq (γ.colLen j - 1, j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj,
        rfl⟩)).1
      simp only [boxContent] at hval; omega
  have hCμ : (range b₀).image (fun j => q + j - μ.colLen j) = Z.image b' :=
    @rectangular_shifted_column_set q b₀ γ J hrow hcol hμcol_j hb_eq
  have hb'_inj : Set.InjOn b' (Z : Set (ℕ × ℕ)) := by
    have hcard_eq : (Z.image b').card = Z.card := by
      rw [← hCμ, Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h => by
        have hc1 : μ.colLen j₁ ≤ q := (μ.colLen_anti 0 j₁ (Nat.zero_le _)).trans hμcol.le
        have hc2 : μ.colLen j₂ ≤ q := (μ.colLen_anti 0 j₂ (Nat.zero_le _)).trans hμcol.le
        rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
        · have := μ.colLen_anti j₁ j₂ hlt.le; omega
        · exact heq
        · have := μ.colLen_anti j₂ j₁ hgt.le; omega), Finset.card_range, card_fullStrip, hrow]
    exact Finset.injOn_of_card_image_eq hcard_eq
  -- Ratio of `setVand (Z.image b') / setVand (Z.image b) = sliceWeight J Z`
  have hV_ratio : setVand (Z.image b') = sliceWeight J Z * setVand (Z.image b) :=
    @rectangular_vandermonde_ratio q b₀ γ J hJZ hb_eq hb_inj hb'_inj
  -- Ratio of factorial products `P(Z.image b') / P(Z.image b)`
  have hP_ratio :
      (∏ u ∈ Z.image b', ((u.factorial : ℚ) * (((q + b₀) - 1 - u).factorial : ℚ))) *
        (∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ))) =
      (∏ u ∈ Z.image b, ((u.factorial : ℚ) * (((q + b₀) - 1 - u).factorial : ℚ))) *
        (∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) :=
    @rectangular_shifted_product_ratio q b₀ γ J hJZ hb_eq hb_inj hb'_inj
  -- Put everything together via `setVand_mul_prod_compl` and `schurPoly_ones_mul_prod`
  have hAγ_sub : (univ : Finset (Fin q)).image (shiftedRowLen γ q) ⊆ range ((q + b₀)) := by
    intro u hu; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range]; unfold shiftedRowLen
    have := γ.rowLen_anti 0 i.val (Nat.zero_le _); omega
  have hAμ_sub : (univ : Finset (Fin q)).image (shiftedRowLen μ q) ⊆ range ((q + b₀)) := by
    intro u hu; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range]; unfold shiftedRowLen
    have := μ.rowLen_anti 0 i.val (Nat.zero_le _); omega
  have hMγ := setVand_mul_prod_compl ((q + b₀)) _ hAγ_sub
  rw [rect_compl γ hrow.le hcol.le, hCγ, setVand_mayaRows_eq] at hMγ
  have hMμ := setVand_mul_prod_compl ((q + b₀)) _ hAμ_sub
  rw [rect_compl μ hμrow hμcol.le, hCμ, setVand_mayaRows_eq] at hMμ
  set Vγ : ℚ := ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen γ q i - shiftedRowLen γ q j : ℕ) : ℚ)
  set Vμ : ℚ := ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen μ q i - shiftedRowLen μ q j : ℕ) : ℚ)
  set Pγ : ℚ := ∏ u ∈ Z.image b, ((u.factorial : ℚ) * (((q + b₀) - 1 - u).factorial : ℚ))
  set Pμ : ℚ := ∏ u ∈ Z.image b', ((u.factorial : ℚ) * (((q + b₀) - 1 - u).factorial : ℚ))
  set U : ℚ := ∏ u ∈ range ((q + b₀)), (u.factorial : ℚ)
  have hUpos : (0 : ℚ) < U := Finset.prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)
  have hPγ_pos : (0 : ℚ) < Pγ := Finset.prod_pos fun _ _ =>
    mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hVμ_pos : (0 : ℚ) < Vμ := by
    change (0 : ℚ) < ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen μ q i - shiftedRowLen μ q j : ℕ) : ℚ)
    rw [← setVand_mayaRows_eq μ q]; exact setVand_pos _
  -- From `Vγ * Pγ = setVand (Z.image b) * U` and `Vμ * Pμ = setVand (Z.image b') * U =
  -- sliceWeight * setVand (Z.image b) * U`:
  have hQ_id : sliceWeight J Z * Vγ * (∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ))) =
      Vμ * (∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) := by
    have h1 : sliceWeight J Z * (Vγ * Pγ) = Vμ * Pμ := by
      rw [hMγ, hMμ, hV_ratio]; ring
    have h2 : (sliceWeight J Z * Vγ * ∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ))) * Pγ =
        (Vμ * ∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) * Pγ := by
      calc (sliceWeight J Z * Vγ * ∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ))) * Pγ
          = (sliceWeight J Z * (Vγ * Pγ)) * ∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ)) := by ring
        _ = (Vμ * Pμ) * ∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ)) := by rw [h1]
        _ = Vμ * (Pμ * ∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ))) := by ring
        _ = Vμ * (Pγ * ∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) := by rw [hP_ratio]
        _ = (Vμ * ∏ x ∈ J, ((q : ℚ) + (boxContent x : ℚ))) * Pγ := by ring
    exact mul_right_cancel₀ hPγ_pos.ne' h2
  -- Cast `hQ_id` to `ℝ` and use `schurPoly_ones_mul_prod`
  have hWγ := schurPoly_ones_mul_prod γ hcol.le
  have hWμ := schurPoly_ones_mul_prod μ hμcol.le
  set Vbot : ℝ := ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen ⊥ q i - shiftedRowLen ⊥ q j : ℕ) : ℝ)
  have hVbot_pos : (0 : ℝ) < Vbot := by
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => Nat.cast_pos.2 ?_
    have hlt := Fin.lt_def.1 (Finset.mem_Ioi.1 hj)
    simp only [shiftedRowLen, YoungAux.rowLen_bot, zero_add]; omega
  have hR_id : (sliceWeight J Z : ℝ) * (Vγ : ℝ) * (∏ x ∈ J, ((b₀ : ℝ) - (boxContent x : ℝ))) =
      (Vμ : ℝ) * (∏ x ∈ J, ((q : ℝ) + (boxContent x : ℝ))) := by
    have := congrArg (fun r : ℚ => (r : ℝ)) hQ_id
    simpa [Vγ, Vμ] using this
  have hVγ_eq : (Vγ : ℝ) = schurPoly γ (fun _ : Fin q => (1 : ℝ)) * Vbot := by
    have : (Vγ : ℝ) = ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen γ q i - shiftedRowLen γ q j : ℕ)
      : ℝ) := by
      simp [Vγ]
    rw [this, ← hWγ]
  have hVμ_eq : (Vμ : ℝ) = schurPoly μ (fun _ : Fin q => (1 : ℝ)) * Vbot := by
    have : (Vμ : ℝ) = ∏ i : Fin q, ∏ j ∈ Ioi i, ((shiftedRowLen μ q i - shiftedRowLen μ q j : ℕ)
      : ℝ) := by
      simp [Vμ]
    rw [this, ← hWμ]
  have hSμ_pos : (0 : ℝ) < schurPoly μ (fun _ : Fin q => (1 : ℝ)) := by
    have hVμR : (0 : ℝ) < (Vμ : ℝ) := by exact_mod_cast hVμ_pos
    rw [hVμ_eq] at hVμR
    exact pos_of_mul_pos_left hVμR hVbot_pos.le
  have hden_pos : (0 : ℝ) < ∏ x ∈ J, ((b₀ : ℝ) - (boxContent x : ℝ)) := by
    refine Finset.prod_pos fun x hx => ?_
    have hbx := hb_eq x (hJZ hx)
    have : (0 : ℤ) < (b₀ : ℤ) - boxContent x := by omega
    exact_mod_cast this
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_eq_div_iff hSμ_pos.ne' hden_pos.ne']
  rw [hVγ_eq, hVμ_eq] at hR_id
  refine mul_right_cancel₀ hVbot_pos.ne' ?_
  linarith
private theorem rect_hook {q b₀ : ℕ} {γ : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hrow : γ.rowLen 0 = b₀) (hcol : γ.colLen 0 < q) (hJ : IsLegalRemoval γ J) :
    sliceWeight J (fullStrip γ) *
      (hookDimQ γ / (((γ.card.descFactorial J.card : ℕ) : ℚ) * hookDimQ (removeDiag γ J))) =
      ∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ))⁻¹ := by
  set Z := fullStrip γ
  set μ := removeDiag γ J
  have hJZ : J ⊆ Z := subset_fullStrip_of_isLegalRemoval hJ
  have hμle : μ ≤ γ := (isHorizStripOver_removeDiag hJ).1
  have hμcol : μ.colLen 0 < q := Nat.lt_of_le_of_lt (by
    rw [← YoungAux.rowLen_eq_zero_iff]
    have h1 := (le_iff_rowLen_le _ _).1 hμle (γ.colLen 0)
    rw [(YoungAux.rowLen_eq_zero_iff _ _).2 le_rfl] at h1; omega) hcol
  have hS := rect_schur hrow hcol hJ
  have hHCγ := schurPoly_ones_eq_hookContent γ hcol.le
  have hHCμ := schurPoly_ones_eq_hookContent μ hμcol.le
  have hHγ : (0 : ℝ) < ∏ c ∈ γ.cells, (hookLength γ c : ℝ) := prod_hookLength_pos γ
  have hHμ : (0 : ℝ) < ∏ c ∈ μ.cells, (hookLength μ c : ℝ) := prod_hookLength_pos μ
  have hcard : μ.card + J.card = γ.card := removeDiag_card hJ
  have hJle : J.card ≤ γ.card := by omega
  have hfact : ((γ.card.factorial : ℝ)) = ((μ.card.factorial : ℝ)) *
    ((γ.card.descFactorial J.card : ℕ) : ℝ) := by
    have h := Nat.factorial_mul_descFactorial hJle
    rw [show γ.card - J.card = μ.card by omega] at h
    exact_mod_cast h.symm
  have hSγ : schurPoly γ (fun _ : Fin q => (1 : ℝ)) =
      (hookDimQ γ : ℝ) / (γ.card.factorial : ℝ) * ∏ c ∈ γ.cells, ((q : ℝ) +
        (boxContent c : ℝ)) := by
    have hh : (hookDimQ γ : ℝ) = (γ.card.factorial : ℝ) / ∏ c ∈ γ.cells, (hookLength γ c : ℝ) := by
      simp [hookDimQ]
    rw [hh, div_div_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
      inv_mul_eq_div, eq_div_iff hHγ.ne', hHCγ]
  have hSμ : schurPoly μ (fun _ : Fin q => (1 : ℝ)) =
      (hookDimQ μ : ℝ) / (μ.card.factorial : ℝ) * ∏ c ∈ μ.cells, ((q : ℝ) +
        (boxContent c : ℝ)) := by
    have hh : (hookDimQ μ : ℝ) = (μ.card.factorial : ℝ) / ∏ c ∈ μ.cells, (hookLength μ c : ℝ) := by
      simp [hookDimQ]
    rw [hh, div_div_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
      inv_mul_eq_div, eq_div_iff hHμ.ne', hHCμ]
  have hCsplit : ∏ c ∈ γ.cells, ((q : ℝ) + (boxContent c : ℝ)) =
      (∏ c ∈ J, ((q : ℝ) + (boxContent c : ℝ))) * ∏ c ∈ μ.cells, ((q : ℝ) +
        (boxContent c : ℝ)) := by
    have hsub : μ.cells ⊆ γ.cells := YoungDiagram.cells_subset_iff.2 hμle
    rw [← Finset.prod_sdiff hsub, sdiff_removeDiag_cells hJ]
  have hCμ_pos : (0 : ℝ) < ∏ c ∈ μ.cells, ((q : ℝ) + (boxContent c : ℝ)) := by
    refine Finset.prod_pos fun c hc => ?_
    have h1 : c.1 < μ.colLen c.2 := (YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.mem_cells _).1 hc)
    have h2 : μ.colLen c.2 ≤ μ.colLen 0 := μ.colLen_anti 0 c.2 (Nat.zero_le _)
    have : (0 : ℤ) < (q : ℤ) + boxContent c := by simp [boxContent]; omega
    exact_mod_cast this
  have hCJ_pos : (0 : ℝ) < ∏ c ∈ J, ((q : ℝ) + (boxContent c : ℝ)) := by
    refine Finset.prod_pos fun c hc => ?_
    have hcγ : c ∈ γ.cells := by
      have := sdiff_removeDiag_cells hJ; exact (Finset.mem_sdiff.1 (this.symm ▸ hc)).1
    have h1 : c.1 < γ.colLen c.2 := (YoungDiagram.mem_iff_lt_colLen).1
      ((YoungDiagram.mem_cells _).1 hcγ)
    have h2 : γ.colLen c.2 ≤ γ.colLen 0 := γ.colLen_anti 0 c.2 (Nat.zero_le _)
    have : (0 : ℤ) < (q : ℤ) + boxContent c := by simp [boxContent]; omega
    exact_mod_cast this
  have hhdμ_pos : (0 : ℝ) < (hookDimQ μ : ℝ) := by
    have hh : (hookDimQ μ : ℝ) = (μ.card.factorial : ℝ) / ∏ c ∈ μ.cells, (hookLength μ c : ℝ) := by
      simp [hookDimQ]
    rw [hh]; exact div_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) hHμ
  have hdesc_pos : (0 : ℝ) < ((γ.card.descFactorial J.card : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 hJle)
  have hratioR : (sliceWeight J Z : ℝ) *
      ((hookDimQ γ : ℝ) / (((γ.card.descFactorial J.card : ℕ) : ℝ) * (hookDimQ μ : ℝ))) =
      ∏ x ∈ J, ((b₀ : ℝ) - (boxContent x : ℝ))⁻¹ := by
    rw [hSγ, hSμ, hCsplit, hfact] at hS
    have hmf : (μ.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hdiv : ((hookDimQ γ : ℝ) / ((μ.card.factorial : ℝ) *
      ((γ.card.descFactorial J.card : ℕ) : ℝ)) *
          ((∏ c ∈ J, ((q : ℝ) + (boxContent c : ℝ))) * ∏ c ∈ μ.cells, ((q : ℝ) +
            (boxContent c : ℝ)))) /
        ((hookDimQ μ : ℝ) / (μ.card.factorial : ℝ) * ∏ c ∈ μ.cells, ((q : ℝ) +
          (boxContent c : ℝ))) =
        ((hookDimQ γ : ℝ) / (((γ.card.descFactorial J.card : ℕ) : ℝ) * (hookDimQ μ : ℝ))) *
          ∏ c ∈ J, ((q : ℝ) + (boxContent c : ℝ)) := by
      field_simp [hmf, hCμ_pos.ne', hhdμ_pos.ne', hdesc_pos.ne']
    rw [hdiv, ← mul_assoc, Finset.prod_div_distrib] at hS
    rw [div_eq_mul_inv (∏ x ∈ J, _), ← Finset.prod_inv_distrib] at hS
    exact mul_right_cancel₀ hCJ_pos.ne' (by linarith)
  have hcast : ((sliceWeight J Z *
      (hookDimQ γ / (((γ.card.descFactorial J.card : ℕ) : ℚ) * hookDimQ μ)) : ℚ) : ℝ) =
      ((∏ x ∈ J, ((b₀ : ℚ) - (boxContent x : ℚ))⁻¹ : ℚ) : ℝ) := by
    simpa using hratioR
  exact Rat.cast_injective hcast

theorem arbitrary_hook_ratio {b : ℕ} {γ : YoungDiagram} {J : Finset (ℕ × ℕ)}
    (hrow : γ.rowLen 0 = b) (hJ : IsLegalRemoval γ J) :
    sliceWeight J (fullStrip γ) *
      (hookDimQ γ / (((γ.card.descFactorial J.card : ℕ) : ℚ) * hookDimQ (removeDiag γ J))) =
      ∏ x ∈ J, ((b : ℚ) - (boxContent x : ℚ))⁻¹ :=
  rect_hook hrow (Nat.lt_succ_self _) hJ

end LiebAll.Rank
