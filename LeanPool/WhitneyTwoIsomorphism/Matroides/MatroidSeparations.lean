/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.MatroidComponents

/-! # Finite-rank matroid connectivity and separations -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Matroides

open scoped Matroid

section MatroidConnectivityRank
variable {α : Type*}

/-- The natural-number conversion of the extended rank. -/
noncomputable def matroidNatRank (M : Matroid α) (X : Set α) : ℕ :=
  (M.eRk X).toNat

/-- The connectivity expression formed from natural-number ranks. -/
noncomputable def matroidLambda (M : Matroid α) (X : Set α) : ℕ :=
  matroidNatRank M X + matroidNatRank M (M.E \ X) - matroidNatRank M M.E

theorem matroid_eRk_ne_top_of_rankFinite (M : Matroid α) [M.RankFinite] (X : Set α) :
    M.eRk X ≠ ⊤ := by
  apply Matroid.eRk_ne_top_iff.mpr
  apply Matroid.isRkFinite_set

theorem matroidNatRank_inter_add_union_le
    (M : Matroid α) [M.RankFinite] (X Y : Set α) :
    matroidNatRank M (X ∩ Y) + matroidNatRank M (X ∪ Y) ≤
      matroidNatRank M X + matroidNatRank M Y := by
  have hn := matroid_eRk_ne_top_of_rankFinite M
  have h := ENat.toNat_le_toNat (M.eRk_inter_add_eRk_union_le X Y)
    (by simp [hn])
  simpa only [ENat.toNat_add (hn _) (hn _), matroidNatRank] using h

theorem matroidNatRank_union_le
    (M : Matroid α) [M.RankFinite] (X Y : Set α) :
    matroidNatRank M (X ∪ Y) ≤ matroidNatRank M X + matroidNatRank M Y := by
  have h := matroidNatRank_inter_add_union_le M X Y
  omega

theorem matroidNatRank_ground_le_add_compl
    (M : Matroid α) [M.RankFinite] (X : Set α) (hX : X ⊆ M.E) :
    matroidNatRank M M.E ≤ matroidNatRank M X + matroidNatRank M (M.E \ X) := by
  have h := matroidNatRank_union_le M X (M.E \ X)
  rwa [Set.union_sdiff_cancel hX] at h

theorem matroidLambda_add_rank
    (M : Matroid α) [M.RankFinite] (X : Set α) (hX : X ⊆ M.E) :
    matroidLambda M X + matroidNatRank M M.E =
      matroidNatRank M X + matroidNatRank M (M.E \ X) := by
  have h := matroidNatRank_ground_le_add_compl M X hX
  unfold matroidLambda
  omega

theorem matroidLambda_compl (M : Matroid α) (X : Set α) (hX : X ⊆ M.E) :
    matroidLambda M (M.E \ X) = matroidLambda M X := by
  have h : M.E \ (M.E \ X) = X := by
    ext e
    simp only [Set.mem_sdiff]
    constructor
    · intro he
      by_contra hn
      exact he.2 ⟨he.1, hn⟩
    · intro he
      exact ⟨hX he, fun hn => hn.2 he⟩
  unfold matroidLambda
  rw [h, Nat.add_comm]

theorem matroidLambda_empty (M : Matroid α) : matroidLambda M ∅ = 0 := by
  simp [matroidLambda, matroidNatRank, Matroid.eRk_empty]

theorem matroidLambda_ground (M : Matroid α) : matroidLambda M M.E = 0 := by
  simp [matroidLambda, matroidNatRank, Matroid.eRk_empty]

theorem matroidLambda_submodular
    (M : Matroid α) [M.RankFinite] (X Y : Set α) (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    matroidLambda M (X ∩ Y) + matroidLambda M (X ∪ Y) ≤
      matroidLambda M X + matroidLambda M Y := by
  have h1 := matroidNatRank_inter_add_union_le M X Y
  have h2 := matroidNatRank_inter_add_union_le M (M.E \ X) (M.E \ Y)
  rw [Set.sdiff_inter_sdiff, ← Set.sdiff_inter] at h2
  have h3 := matroidLambda_add_rank M X hX
  have h4 := matroidLambda_add_rank M Y hY
  have h5 := matroidLambda_add_rank M (X ∩ Y) (Set.inter_subset_left.trans hX)
  have h6 := matroidLambda_add_rank M (X ∪ Y) (Set.union_subset hX hY)
  omega

end MatroidConnectivityRank

end Theorie.Matroides

namespace Theorie.Matroides

open scoped Matroid

section MatroidConnectivityRankIndep
variable {α : Type*}

theorem matroidNatRank_mono (M : Matroid α) [M.RankFinite] {X Y : Set α}
    (hXY : X ⊆ Y) : matroidNatRank M X ≤ matroidNatRank M Y :=
  ENat.toNat_le_toNat (M.eRk_mono hXY) (matroid_eRk_ne_top_of_rankFinite M Y)

theorem matroidNatRank_le_ncard (M : Matroid α) (X : Set α) (hX : X.Finite) :
    matroidNatRank M X ≤ X.ncard := by
  have hn : X.encard ≠ ⊤ := Set.encard_ne_top_iff.mpr hX
  exact ENat.toNat_le_toNat (M.eRk_le_encard X) hn

theorem matroid_indep_iff_natRank_eq_ncard (M : Matroid α) [M.RankFinite]
    (X : Set α) (hX : X.Finite) :
    M.Indep X ↔ matroidNatRank M X = X.ncard := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite hX]
  constructor
  · intro h
    exact congrArg ENat.toNat h
  · intro h
    have he := congrArg (fun n : ℕ => (n : ℕ∞)) h
    change ((M.eRk X).toNat : ℕ∞) = (X.encard.toNat : ℕ∞) at he
    rwa [ENat.natCast_toNat (matroid_eRk_ne_top_of_rankFinite M X),
      ENat.natCast_toNat (Set.encard_ne_top_iff.mpr hX)] at he

theorem matroidNatRank_add_of_disjoint_indep_union
    (M : Matroid α) [M.RankFinite] (X Y : Set α) (hd : Disjoint X Y)
    (hi : M.Indep (X ∪ Y)) :
    matroidNatRank M (X ∪ Y) = matroidNatRank M X + matroidNatRank M Y := by
  rw [(matroid_indep_iff_natRank_eq_ncard M _ (hi.finite)).mp hi,
    (matroid_indep_iff_natRank_eq_ncard M X (hi.finite.subset Set.subset_union_left)).mp
      (hi.subset Set.subset_union_left),
    (matroid_indep_iff_natRank_eq_ncard M Y (hi.finite.subset Set.subset_union_right)).mp
      (hi.subset Set.subset_union_right)]
  exact Set.ncard_union_eq hd (hi.finite.subset Set.subset_union_left)
    (hi.finite.subset Set.subset_union_right)

end MatroidConnectivityRankIndep

end Theorie.Matroides

namespace Theorie.Matroides

section MatroidRankSeparation
variable {α : Type*}

theorem matroidNatRank_additive_of_subset
    (M : Matroid α) [M.RankFinite] (X Y A B : Set α)
    (hd : Disjoint X Y) (hA : A ⊆ X) (hB : B ⊆ Y)
    (hr : matroidNatRank M (X ∪ Y) = matroidNatRank M X + matroidNatRank M Y) :
    matroidNatRank M (A ∪ B) = matroidNatRank M A + matroidNatRank M B := by
  have hi1 : (A ∪ Y) ∩ X = A := by
    ext e
    constructor
    · rintro ⟨he | he, hx⟩
      · exact he
      · exact False.elim (Set.disjoint_left.mp hd hx he)
    · intro he
      exact ⟨Or.inl he, hA he⟩
  have hu1 : (A ∪ Y) ∪ X = X ∪ Y := by
    ext e
    constructor
    · rintro ((he | he) | he)
      · exact Or.inl (hA he)
      · exact Or.inr he
      · exact Or.inl he
    · rintro (he | he)
      · exact Or.inr he
      · exact Or.inl (Or.inr he)
  have h1 := matroidNatRank_inter_add_union_le M (A ∪ Y) X
  rw [hi1, hu1, hr] at h1
  have hi2 : (A ∪ B) ∩ Y = B := by
    ext e
    constructor
    · rintro ⟨he | he, hy⟩
      · exact False.elim (Set.disjoint_left.mp hd (hA he) hy)
      · exact he
    · intro he
      exact ⟨Or.inr he, hB he⟩
  have hu2 : (A ∪ B) ∪ Y = A ∪ Y := by
    ext e
    constructor
    · rintro ((he | he) | he)
      · exact Or.inl he
      · exact Or.inr (hB he)
      · exact Or.inr he
    · rintro (he | he)
      · exact Or.inl (Or.inl he)
      · exact Or.inr he
  have h2 := matroidNatRank_inter_add_union_le M (A ∪ B) Y
  rw [hi2, hu2] at h2
  have h3 := matroidNatRank_union_le M A B
  omega

theorem matroidLambda_zero_imp_circuit_confined
    (M : Matroid α) [M.Finite] (X : Set α) (hX : X ⊆ M.E)
    (hz : matroidLambda M X = 0) (C : Set α) (hC : M.IsCircuit C) :
    C ⊆ X ∨ C ⊆ M.E \ X := by
  classical
  by_contra hn
  have hnX : ¬ C ⊆ X := fun h => hn (Or.inl h)
  have hnY : ¬ C ⊆ M.E \ X := fun h => hn (Or.inr h)
  let A := C ∩ X
  let B := C ∩ (M.E \ X)
  have hd : Disjoint X (M.E \ X) := Set.disjoint_sdiff_right
  have hAB : A ∪ B = C := by
    ext e
    constructor
    · rintro (he | he)
      · exact he.1
      · exact he.1
    · intro he
      by_cases hx : e ∈ X
      · exact Or.inl ⟨he, hx⟩
      · exact Or.inr ⟨he, hC.subset_ground he, hx⟩
  have hAs : A ⊂ C := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, ?_⟩
    intro he
    exact hnX (he ▸ (Set.inter_subset_right : A ⊆ X))
  have hBs : B ⊂ C := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, ?_⟩
    intro he
    exact hnY (he ▸ (Set.inter_subset_right : B ⊆ M.E \ X))
  have hAi := hC.ssubset_indep hAs
  have hBi := hC.ssubset_indep hBs
  have hr := matroidLambda_add_rank M X hX
  rw [hz, zero_add] at hr
  have hrU : matroidNatRank M (X ∪ (M.E \ X)) =
      matroidNatRank M X + matroidNatRank M (M.E \ X) := by
    rw [Set.union_sdiff_cancel hX]
    exact hr
  have ha := matroidNatRank_additive_of_subset M X (M.E \ X) A B hd
    Set.inter_subset_right Set.inter_subset_right hrU
  have hdAB : Disjoint A B := hd.mono Set.inter_subset_right Set.inter_subset_right
  rw [hAB, (matroid_indep_iff_natRank_eq_ncard M A
      (M.ground_finite.subset hAi.subset_ground)).mp hAi,
    (matroid_indep_iff_natRank_eq_ncard M B (M.ground_finite.subset hBi.subset_ground)).mp hBi,
    ← Set.ncard_union_eq hdAB (M.ground_finite.subset hAi.subset_ground)
      (M.ground_finite.subset hBi.subset_ground), hAB] at ha
  exact hC.not_indep ((matroid_indep_iff_natRank_eq_ncard M C
    (M.ground_finite.subset hC.subset_ground)).mpr ha)

end MatroidRankSeparation

end Theorie.Matroides

namespace Theorie.Matroides

section MatroidLambdaZero
variable {α : Type*}

theorem matroidLambda_zero_of_circuit_confined
    (M : Matroid α) [M.Finite] (X : Set α) (hX : X ⊆ M.E)
    (hc : ∀ C : Set α, M.IsCircuit C → C ⊆ X ∨ C ⊆ M.E \ X) :
    matroidLambda M X = 0 := by
  classical
  obtain ⟨I, hI⟩ := M.exists_isBasis X hX
  obtain ⟨J, hJ⟩ := M.exists_isBasis (M.E \ X) Set.sdiff_subset
  have hd : Disjoint X (M.E \ X) := Set.disjoint_sdiff_right
  have hdIJ : Disjoint I J := hd.mono hI.subset hJ.subset
  have hIE : I ⊆ M.E := hI.subset.trans hX
  have hJE : J ⊆ M.E := hJ.subset.trans Set.sdiff_subset
  have hU : I ∪ J ⊆ M.E := Set.union_subset hIE hJE
  have hi : M.Indep (I ∪ J) := by
    apply (Matroid.indep_iff_forall_subset_not_isCircuit hU).mpr
    intro C hCU hC
    rcases hc C hC with hCX | hCY
    · have hCI : C ⊆ I := by
        intro e he
        rcases hCU he with hei | hej
        · exact hei
        · exact False.elim (Set.disjoint_left.mp hd (hCX he) (hJ.subset hej))
      exact hC.not_indep (hI.indep.subset hCI)
    · have hCJ : C ⊆ J := by
        intro e he
        rcases hCU he with hei | hej
        · exact False.elim (Set.disjoint_left.mp hd (hI.subset hei) (hCY he))
        · exact hej
      exact hC.not_indep (hJ.indep.subset hCJ)
  have hrI : matroidNatRank M I = matroidNatRank M X :=
    congrArg ENat.toNat hI.isBasis'.eRk_eq_eRk
  have hrJ : matroidNatRank M J = matroidNatRank M (M.E \ X) :=
    congrArg ENat.toNat hJ.isBasis'.eRk_eq_eRk
  have ha := matroidNatRank_add_of_disjoint_indep_union M I J hdIJ hi
  rw [hrI, hrJ] at ha
  have hm := matroidNatRank_mono M hU
  have hl := matroidLambda_add_rank M X hX
  omega

theorem matroidLambda_zero_iff_circuit_confined
    (M : Matroid α) [M.Finite] (X : Set α) (hX : X ⊆ M.E) :
    matroidLambda M X = 0 ↔
      ∀ C : Set α, M.IsCircuit C → C ⊆ X ∨ C ⊆ M.E \ X := by
  exact ⟨matroidLambda_zero_imp_circuit_confined M X hX,
    matroidLambda_zero_of_circuit_confined M X hX⟩

end MatroidLambdaZero

end Theorie.Matroides

namespace Theorie.Matroides

section MatroidSeparations
variable {α : Type*}

/-- A ground-set partition with both parts of size at least `k` and connectivity less than `k`. -/
def MatroidKSeparation (M : Matroid α) (k : ℕ) (X : Set α) : Prop :=
  X ⊆ M.E ∧ k ≤ X.ncard ∧ k ≤ (M.E \ X).ncard ∧ matroidLambda M X < k

/-- A `k`-separation whose connectivity is exactly `k - 1`. -/
def MatroidExactKSeparation (M : Matroid α) (k : ℕ) (X : Set α) : Prop :=
  MatroidKSeparation M k X ∧ matroidLambda M X + 1 = k

theorem matroid_oneSeparation_iff (M : Matroid α) [M.Finite] (X : Set α) :
    MatroidKSeparation M 1 X ↔
      MatroidCircuitSeparatingPartition M X (M.E \ X) := by
  classical
  constructor
  · rintro ⟨hX, h1, h2, hl⟩
    have hz : matroidLambda M X = 0 := by omega
    refine ⟨(Set.ncard_pos (M.ground_finite.subset hX)).mp (by omega),
      (Set.ncard_pos (M.ground_finite.subset Set.sdiff_subset)).mp (by omega),
      Set.disjoint_sdiff_right, Set.union_sdiff_cancel hX, ?_⟩
    exact (matroidLambda_zero_iff_circuit_confined M X hX).mp hz
  · rintro ⟨h1, h2, _, hu, hc⟩
    have hX : X ⊆ M.E := hu ▸ Set.subset_union_left
    have hz := (matroidLambda_zero_iff_circuit_confined M X hX).mpr hc
    have hp1 := (Set.ncard_pos (M.ground_finite.subset hX)).mpr h1
    have hp2 := (Set.ncard_pos (M.ground_finite.subset Set.sdiff_subset)).mpr h2
    exact ⟨hX, by omega, by omega, by omega⟩

theorem matroid_twoSeparation_iff (M : Matroid α) (X : Set α) :
    MatroidKSeparation M 2 X ↔ X ⊆ M.E ∧ 2 ≤ X.ncard ∧
      2 ≤ (M.E \ X).ncard ∧ matroidLambda M X ≤ 1 := by
  unfold MatroidKSeparation
  constructor
  · rintro ⟨hX, h1, h2, hl⟩
    exact ⟨hX, h1, h2, by omega⟩
  · rintro ⟨hX, h1, h2, hl⟩
    exact ⟨hX, h1, h2, by omega⟩

theorem matroid_exactTwoSeparation_iff (M : Matroid α) (X : Set α) :
    MatroidExactKSeparation M 2 X ↔ X ⊆ M.E ∧ 2 ≤ X.ncard ∧
      2 ≤ (M.E \ X).ncard ∧ matroidLambda M X = 1 := by
  unfold MatroidExactKSeparation MatroidKSeparation
  constructor
  · rintro ⟨⟨hX, h1, h2, hl⟩, he⟩
    exact ⟨hX, h1, h2, by omega⟩
  · rintro ⟨hX, h1, h2, he⟩
    exact ⟨⟨hX, h1, h2, by omega⟩, by omega⟩

theorem matroidCircuitConnected_iff_no_oneSeparation (M : Matroid α) [M.Finite] :
    MatroidCircuitConnected M ↔ ¬ ∃ X : Set α, MatroidKSeparation M 1 X := by
  rw [matroidCircuitConnected_iff_no_separatingPartition]
  constructor
  · intro hn h
    obtain ⟨X, hX⟩ := h
    exact hn ⟨X, M.E \ X, (matroid_oneSeparation_iff M X).mp hX⟩
  · intro hn h
    obtain ⟨X, Y, h1, h2, hd, hu, hc⟩ := h
    have hY : Y = M.E \ X := by
      ext e
      constructor
      · intro he
        exact ⟨hu ▸ Or.inr he, fun hx => Set.disjoint_left.mp hd hx he⟩
      · rintro ⟨he, hnX⟩
        have heU : e ∈ X ∪ Y := hu.symm ▸ he
        exact heU.resolve_left hnX
    subst Y
    exact hn ⟨X, (matroid_oneSeparation_iff M X).mpr ⟨h1, h2, hd, hu, hc⟩⟩

theorem matroid_twoSeparation_exact_of_connected
    (M : Matroid α) [M.Finite] (hc : MatroidCircuitConnected M) (X : Set α)
    (hs : MatroidKSeparation M 2 X) : MatroidExactKSeparation M 2 X := by
  refine ⟨hs, ?_⟩
  obtain ⟨hX, h1, h2, hl⟩ := hs
  by_contra hn
  have hz : matroidLambda M X = 0 := by omega
  exact (matroidCircuitConnected_iff_no_oneSeparation M).mp hc
    ⟨X, hX, by omega, by omega, by omega⟩

end MatroidSeparations

end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyLambdaDeletion
variable {α : Type*}
theorem whitney_natRank_restrict_eq (M : Matroid α) (R X : Set α)
    (hX : X ⊆ R) :
    matroidNatRank (M ↾ R) X = matroidNatRank M X := by
  unfold matroidNatRank
  rw [Matroid.restrict_eRk_eq M hX]

theorem whitney_lambda_delete_of_equal_lambda
    (M : Matroid α) [M.Finite] (A P : Set α)
    (hA : A ⊆ M.E) (hP : P ⊆ A)
    (heq : matroidLambda M P = matroidLambda M A)
    (hz : matroidLambda (M ↾ A) P = 0) :
    matroidLambda (M ↾ (M.E \ P)) (A \ P) = 0 := by
  classical
  have hPE := hP.trans hA
  have hAP : A \ P ⊆ M.E \ P := by
    intro x hx
    exact ⟨hA hx.1, hx.2⟩
  have hBP : M.E \ A ⊆ M.E \ P := by
    intro x hx
    exact ⟨hx.1, fun hp => hx.2 (hP hp)⟩
  have hdiff : (M.E \ P) \ (A \ P) = M.E \ A := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, fun ha => hx.2 ⟨ha, hx.1.2⟩⟩
    · intro hx
      exact ⟨hBP hx, fun ha => hx.2 ha.1⟩
  have h1 := matroidLambda_add_rank M A hA
  have h2 := matroidLambda_add_rank M P hPE
  have h3 := matroidLambda_add_rank (M ↾ A) P (by simpa only [Matroid.restrict_ground_eq] using hP)
  rw [hz, Matroid.restrict_ground_eq,
    whitney_natRank_restrict_eq M A A Set.Subset.rfl,
    whitney_natRank_restrict_eq M A P hP,
    whitney_natRank_restrict_eq M A (A \ P) Set.sdiff_subset] at h3
  have h4 := matroidLambda_add_rank (M ↾ (M.E \ P)) (A \ P)
    (by simpa only [Matroid.restrict_ground_eq] using hAP)
  rw [Matroid.restrict_ground_eq, hdiff,
    whitney_natRank_restrict_eq M (M.E \ P) (M.E \ P) Set.Subset.rfl,
    whitney_natRank_restrict_eq M (M.E \ P) (A \ P) hAP,
    whitney_natRank_restrict_eq M (M.E \ P) (M.E \ A) hBP] at h4
  omega

end WhitneyLambdaDeletion
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyComponentLambda
variable {α : Type*}
theorem whitney_lambda_zero_of_maximalConnectedRestriction
    (M : Matroid α) [M.Finite] (P : Set α)
    (hP : IsMaximalConnectedRestriction M P) :
    matroidLambda M P = 0 := by
  classical
  apply (matroidLambda_zero_iff_circuit_confined M P hP.2.1).mpr
  obtain ⟨e, he⟩ := (isMaximalConnectedRestriction_iff_componentSupport M P).mp hP
  intro C hC
  by_cases h : C ⊆ M.E \ P
  · exact Or.inr h
  · left
    obtain ⟨x, hxC, hx⟩ := Set.not_subset.mp h
    have hxE : x ∈ M.E := hC.subset_ground hxC
    have hxP : x ∈ P := by
      by_contra hn
      exact hx ⟨hxE, hn⟩
    let a : M.E := ⟨x, hxE⟩
    have hea : SameMatroidComponent M e a :=
      (mem_matroidComponentSupport_iff M e a).mp (he ▸ hxP)
    intro y hy
    let b : M.E := ⟨y, hC.subset_ground hy⟩
    have hab : SameMatroidComponent M a b := Or.inr ⟨C, hC, hxC, hy⟩
    rw [he]
    exact (mem_matroidComponentSupport_iff M e b).mpr (sameMatroidComponent_trans M hea hab)

end WhitneyComponentLambda
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyComponentDeletion
variable {α : Type*}
theorem whitney_componentDeletion_circuit_confinement
    (M : Matroid α) [M.Finite] (A P : Set α)
    (hA : A ⊆ M.E)
    (hP : IsMaximalConnectedRestriction (M ↾ A) P)
    (heq : matroidLambda M P = matroidLambda M A)
    (C : Set α) (hC : (M ↾ (M.E \ P)).IsCircuit C) :
    C ⊆ A \ P ∨ C ⊆ M.E \ A := by
  have hp : P ⊆ A := by
    simpa only [Matroid.restrict_ground_eq] using hP.2.1
  let : (M ↾ A).Finite := M.restrict_finite (M.ground_finite.subset hA)
  let : (M ↾ (M.E \ P)).Finite := M.restrict_finite (M.ground_finite.subset Set.sdiff_subset)
  have hz := whitney_lambda_zero_of_maximalConnectedRestriction (M ↾ A) P hP
  have hl := whitney_lambda_delete_of_equal_lambda M A P hA hp heq hz
  have hs : A \ P ⊆ (M ↾ (M.E \ P)).E := by
    rw [Matroid.restrict_ground_eq]
    intro x hx
    exact ⟨hA hx.1, hx.2⟩
  have hd : (M ↾ (M.E \ P)).E \ (A \ P) = M.E \ A := by
    rw [Matroid.restrict_ground_eq]
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, fun ha => hx.2 ⟨ha, hx.1.2⟩⟩
    · intro hx
      exact ⟨⟨hx.1, fun h => hx.2 (hp h)⟩, fun h => hx.2 h.1⟩
  have hc := (matroidLambda_zero_iff_circuit_confined (M ↾ (M.E \ P)) (A \ P) hs).mp hl C hC
  rw [hd] at hc
  exact hc

end WhitneyComponentDeletion
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyComponentDeletionMaximality
variable {α : Type*}
theorem whitney_componentDeletion_maximality_outside
    (M : Matroid α) [M.Finite] (A P Q : Set α)
    (hA : A ⊆ M.E)
    (hP : IsMaximalConnectedRestriction (M ↾ A) P)
    (heq : matroidLambda M P = matroidLambda M A)
    (hQ : Q ⊆ M.E \ A) :
    IsMaximalConnectedRestriction (M ↾ (M.E \ A)) Q ↔
      IsMaximalConnectedRestriction (M ↾ (M.E \ P)) Q := by
  have hp : P ⊆ A := by simpa only [Matroid.restrict_ground_eq] using hP.2.1
  let : (M ↾ (M.E \ P)).Finite := M.restrict_finite (M.ground_finite.subset Set.sdiff_subset)
  have hs : M.E \ A ⊆ M.E \ P := by
    intro x hx
    exact ⟨hx.1, fun h => hx.2 (hp h)⟩
  have hc : ∀ C : Set α, (M ↾ (M.E \ P)).IsCircuit C →
      C ⊆ M.E \ A ∨ C ⊆ (M.E \ A)ᶜ := by
    intro C hC
    rcases whitney_componentDeletion_circuit_confinement M A P hA hP heq C hC with h | h
    · right
      intro x hx hn
      exact hn.2 (h hx).1
    · exact Or.inl h
  have h := whitney_maximalConnectedRestriction_restrict_iff
    (M ↾ (M.E \ P)) (M.E \ A) Q (by simpa only [Matroid.restrict_ground_eq] using hs) hQ hc
  rw [Matroid.restrict_restrict_eq _ hs] at h
  exact h

theorem whitney_componentDeletion_maximality_inside
    (M : Matroid α) [M.Finite] (A P Q : Set α)
    (hA : A ⊆ M.E)
    (hP : IsMaximalConnectedRestriction (M ↾ A) P)
    (heq : matroidLambda M P = matroidLambda M A)
    (hQ : Q ⊆ A \ P) :
    IsMaximalConnectedRestriction (M ↾ A) Q ↔
      IsMaximalConnectedRestriction (M ↾ (M.E \ P)) Q := by
  let : (M ↾ A).Finite := M.restrict_finite (M.ground_finite.subset hA)
  let : (M ↾ (M.E \ P)).Finite := M.restrict_finite (M.ground_finite.subset Set.sdiff_subset)
  have hs : A \ P ⊆ M.E \ P := by
    intro x hx
    exact ⟨hA hx.1, hx.2⟩
  have hz := whitney_lambda_zero_of_maximalConnectedRestriction (M ↾ A) P hP
  have hp := (matroidLambda_zero_iff_circuit_confined (M ↾ A) P hP.2.1).mp hz
  have hcA : ∀ C : Set α, (M ↾ A).IsCircuit C →
      C ⊆ A \ P ∨ C ⊆ (A \ P)ᶜ := by
    intro C hC
    rcases hp C hC with h | h
    · right
      intro x hx hn
      exact hn.2 (h hx)
    · left
      simpa only [Matroid.restrict_ground_eq] using h
  have hcD : ∀ C : Set α, (M ↾ (M.E \ P)).IsCircuit C →
      C ⊆ A \ P ∨ C ⊆ (A \ P)ᶜ := by
    intro C hC
    rcases whitney_componentDeletion_circuit_confinement M A P hA hP heq C hC with h | h
    · exact Or.inl h
    · right
      intro x hx hn
      exact (h hx).2 hn.1
  have h1 := whitney_maximalConnectedRestriction_restrict_iff
    (M ↾ A) (A \ P) Q (by simpa only [Matroid.restrict_ground_eq] using (Set.sdiff_subset : A \ P
        ⊆ A)) hQ hcA
  have h2 := whitney_maximalConnectedRestriction_restrict_iff
    (M ↾ (M.E \ P)) (A \ P) Q (by simpa only [Matroid.restrict_ground_eq] using hs) hQ hcD
  rw [Matroid.restrict_restrict_eq _ Set.sdiff_subset] at h1
  rw [Matroid.restrict_restrict_eq _ hs] at h2
  exact h1.symm.trans h2

end WhitneyComponentDeletionMaximality
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyComponentDeletionExhaustive
variable {α : Type*}
theorem whitney_componentDeletion_maximality_iff
    (M : Matroid α) [M.Finite] (A P Q : Set α)
    (hA : A ⊆ M.E)
    (hP : IsMaximalConnectedRestriction (M ↾ A) P)
    (heq : matroidLambda M P = matroidLambda M A) :
    IsMaximalConnectedRestriction (M ↾ (M.E \ P)) Q ↔
      (Q ⊆ A \ P ∧ IsMaximalConnectedRestriction (M ↾ A) Q) ∨
      IsMaximalConnectedRestriction (M ↾ (M.E \ A)) Q := by
  classical
  let : (M ↾ (M.E \ P)).Finite := M.restrict_finite (M.ground_finite.subset Set.sdiff_subset)
  have hc : ∀ C : Set α, (M ↾ (M.E \ P)).IsCircuit C →
      C ⊆ A \ P ∨ C ⊆ (A \ P)ᶜ := by
    intro C hC
    rcases whitney_componentDeletion_circuit_confinement M A P hA hP heq C hC with h | h
    · exact Or.inl h
    · right
      intro x hx hn
      exact (h hx).2 hn.1
  constructor
  · intro hQ
    obtain ⟨e, he⟩ := (isMaximalConnectedRestriction_iff_componentSupport (M ↾ (M.E \ P)) Q).mp hQ
    have hs := whitney_componentSupport_partition_of_circuits (M ↾ (M.E \ P)) (A \ P) hc e
    rw [← he] at hs
    rcases hs with hL | hR
    · exact Or.inl ⟨hL, (whitney_componentDeletion_maximality_inside M A P Q hA hP heq hL).mpr hQ⟩
    · have hsub : Q ⊆ M.E \ A := by
        intro x hx
        have hg := hQ.2.1 hx
        change x ∈ M.E \ P at hg
        exact ⟨hg.1, fun ha => hR hx ⟨ha, hg.2⟩⟩
      exact Or.inr ((whitney_componentDeletion_maximality_outside M A P Q hA hP heq hsub).mpr hQ)
  · rintro (⟨hs, hQ⟩ | hQ)
    · exact (whitney_componentDeletion_maximality_inside M A P Q hA hP heq hs).mp hQ
    · have hs : Q ⊆ M.E \ A := by
        simpa only [Matroid.restrict_ground_eq] using hQ.2.1
      exact (whitney_componentDeletion_maximality_outside M A P Q hA hP heq hs).mp hQ

end WhitneyComponentDeletionExhaustive
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyComponentReferenceChange
variable {α : Type*}
theorem whitney_componentReferenceChange_iff
    (M : Matroid α) [M.Finite] (A P Q : Set α)
    (hA : A ⊆ M.E)
    (hP : IsMaximalConnectedRestriction (M ↾ A) P)
    (heq : matroidLambda M P = matroidLambda M A) :
    (IsMaximalConnectedRestriction (M ↾ A) Q ∨
      IsMaximalConnectedRestriction (M ↾ (M.E \ A)) Q) ↔
    (Q = P ∨ IsMaximalConnectedRestriction (M ↾ (M.E \ P)) Q) := by
  classical
  let : (M ↾ A).Finite := M.restrict_finite (M.ground_finite.subset hA)
  have h := whitney_componentDeletion_maximality_iff M A P Q hA hP heq
  constructor
  · rintro (hQ | hQ)
    · by_cases he : Q = P
      · exact Or.inl he
      · right
        apply h.mpr
        left
        have hd := whitney_distinct_maximalConnectedRestriction_disjoint (M ↾ A) Q P hQ hP he
        refine ⟨?_, hQ⟩
        intro x hx
        have hxA := hQ.2.1 hx
        exact ⟨hxA, fun hp => Set.disjoint_left.mp hd hx hp⟩
    · exact Or.inr (h.mpr (Or.inr hQ))
  · rintro (rfl | hQ)
    · exact Or.inl hP
    · rcases h.mp hQ with ⟨_, hm⟩ | hm
      · exact Or.inl hm
      · exact Or.inr hm

end WhitneyComponentReferenceChange
end Theorie.Matroides

namespace Theorie.Matroides
open scoped Matroid
section WhitneyIndependentPartitionCircuit
variable {α : Type*}

theorem whitney_ground_isCircuit_of_natRank_defect_one
    (M : Matroid α) [M.RankFinite]
    (hf : M.E.Finite) (hc : MatroidCircuitConnected M)
    (hr : matroidNatRank M M.E + 1 = M.E.ncard) :
    M.IsCircuit M.E := by
  have hn := matroid_eRk_ne_top_of_rankFinite M M.E
  have he := congrArg (fun n : ℕ => (n : ℕ∞)) hr
  change ((M.eRk M.E).toNat : ℕ∞) + 1 = (M.E.encard.toNat : ℕ∞) at he
  rw [ENat.natCast_toNat hn, ENat.natCast_toNat (Set.encard_ne_top_iff.mpr hf)] at he
  rw [← Matroid.eRank_def] at he
  have hd := M.eRank_add_eRank_dual
  have hfin : M✶.eRank ≠ ⊤ := by
    intro ht
    rw [ht, add_top] at hd
    exact (Set.encard_ne_top_iff.mpr hf) hd.symm
  have hrfin : M.eRank ≠ ⊤ := by simpa only [Matroid.eRank_def] using hn
  have hdN := congrArg ENat.toNat hd
  have heN := congrArg ENat.toNat he
  rw [ENat.toNat_add hrfin hfin] at hdN
  rw [ENat.toNat_add hrfin (by simp)] at heN
  have hOne : M✶.eRank.toNat = 1 := by simp at heN; omega
  apply whitney_ground_isCircuit_of_dual_rank_one M hc
  have hcast := congrArg (fun n : ℕ => (n : ℕ∞)) hOne
  simpa only [ENat.natCast_toNat hfin, Nat.cast_one] using hcast

theorem whitney_ground_isCircuit_of_independent_partition
    (M : Matroid α) [M.RankFinite]
    (hf : M.E.Finite) (hc : MatroidCircuitConnected M)
    (X : Set α) (hX : X ⊆ M.E)
    (hiX : M.Indep X) (hiY : M.Indep (M.E \ X))
    (hl : matroidLambda M X = 1) :
    M.IsCircuit M.E := by
  have h := matroidLambda_add_rank M X hX
  rw [hl, (matroid_indep_iff_natRank_eq_ncard M X (hf.subset hX)).mp hiX,
    (matroid_indep_iff_natRank_eq_ncard M (M.E \ X) (hf.subset Set.sdiff_subset)).mp hiY] at h
  have hn := Set.ncard_sdiff_add_ncard_of_subset hX hf
  apply whitney_ground_isCircuit_of_natRank_defect_one M hf hc
  omega

end WhitneyIndependentPartitionCircuit
end Theorie.Matroides
