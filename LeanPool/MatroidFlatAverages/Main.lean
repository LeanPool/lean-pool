/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MatroidFlatAverages.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Positivity

/-! # Average sizes of lines and planes in finite matroids -/

@[expose] public section

namespace CampbellGeelenKroeker2310

/-! ### Section 1: General Matroid & Finset Helpers -/

section GeneralHelpers

private lemma finset_encard_eq {α : Type*} (s : Finset α) :
    (s : Set α).encard = (s.card : ℕ∞) := by
  rw [Set.encard_coe_eq_coe_finsetCard]

private lemma sum_nat_cast_real {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, (f x : ℝ)) = ((∑ x ∈ s, f x : ℕ) : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih, Nat.cast_add]

private noncomputable def setToFinset {α : Type*} [Fintype α] (I : Set α) : Finset α :=
  letI := Classical.decPred (· ∈ I)
  Finset.univ.filter (· ∈ I)

private lemma mem_setToFinset {α : Type*} [Fintype α] {I : Set α} {x : α} :
    x ∈ setToFinset I ↔ x ∈ I := by
  simp [setToFinset]

private lemma coe_setToFinset {α : Type*} [Fintype α] (I : Set α) :
    (setToFinset I : Set α) = I := by
  ext x
  exact mem_setToFinset

private lemma setToFinset_coe {α : Type*} [Fintype α] (S : Finset α) :
    setToFinset (S : Set α) = S := by
  ext x
  exact mem_setToFinset

private lemma encard_eq_setToFinset_card {α : Type*} [Fintype α] (I : Set α) :
    I.encard = ((setToFinset I).card : ℕ∞) := by
  conv_lhs => rw [← coe_setToFinset I]
  exact finset_encard_eq (setToFinset I)

private lemma eRk_lt_top_of_fintype {α : Type*} [Finite α] (M : Matroid α) (X : Set α) :
    M.eRk X < ⊤ := by
  calc
    M.eRk X ≤ X.encard := M.eRk_le_encard X
    _ < ⊤ := (Set.toFinite X).encard_lt_top

private lemma exists_eRk_eq_nat {α : Type*} [Finite α] (M : Matroid α) (X : Set α) :
    ∃ r : ℕ, M.eRk X = (r : ℕ∞) :=
  ⟨(M.eRk X).toNat, (ENat.natCast_toNat (ne_of_lt (eRk_lt_top_of_fintype M X))).symm⟩

private lemma isFlat_iff_eRk_lt_insert {α : Type*}
    (M : Matroid α) (hE : M.E = Set.univ) (F : Finset α) :
    M.IsFlat (F : Set α) ↔ ∀ e : α, e ∉ F → M.eRk (F : Set α) < M.eRk (insert e (F : Set α)) := by
  constructor
  · intro hF e he
    have hmem : e ∈ M.E \ M.closure (F : Set α) := by
      refine ⟨by simp [hE], ?_⟩
      rw [hF.closure]
      exact he
    have heq := M.eRk_insert_eq_add_one hmem
    rw [heq]
    have hlt : M.eRk (F : Set α) < ⊤
      := (M.eRk_le_encard _).trans_lt (Set.Finite.encard_lt_top F.finite_toSet)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hlt)
    rw [← hk]
    change (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞)
    exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
  · intro hinc
    rw [Matroid.isFlat_iff_closure_eq]
    refine subset_antisymm ?_ (M.subset_closure (F : Set α) (by simp [hE]))
    intro e he
    by_contra heF
    have hlt := hinc e heF
    have heq : M.eRk (insert e (F : Set α)) = M.eRk (F : Set α) := by
      rw [← M.eRk_closure_eq (insert e _), ← M.eRk_closure_eq (F : Set α)]
      congr 1
      refine subset_antisymm ?_ (M.closure_subset_closure (Set.subset_insert _ _))
      rw [Matroid.closure_subset_closure_iff_subset_closure (hX := by simp [hE])]
      exact Set.insert_subset he (M.subset_closure (F : Set α) (by simp [hE]))
    exact (ne_of_gt hlt) heq

private lemma rankFlats_nonempty_of_le_eRank {n : ℕ} (M : Matroid (Fin n)) {k : ℕ}
    (hk : (k : ℕ∞) ≤ M.eRank) : (rankFlats M k).Nonempty := by
  obtain ⟨B, hB⟩ := M.exists_isBasis M.E Set.Subset.rfl
  have hBcard : k ≤ (setToFinset B).card := by
    have h1 : (k : ℕ∞) ≤ B.encard := by rwa [hB.encard_eq_eRk, ← Matroid.eRank_def]
    rw [encard_eq_setToFinset_card] at h1
    exact Nat.cast_le.mp h1
  obtain ⟨I, hIB, hIcard⟩ := Finset.exists_subset_card_eq hBcard
  have hIind : M.Indep (I : Set (Fin n)) :=
    hB.indep.subset fun x hx => mem_setToFinset.mp (hIB hx)
  refine ⟨setToFinset (M.closure (I : Set (Fin n))), ?_⟩
  simp only [rankFlats, Finset.mem_filter, Finset.mem_univ, true_and, coe_setToFinset]
  refine ⟨M.isFlat_closure _, ?_⟩
  rw [M.eRk_closure_eq, hIind.eRk_eq_encard, finset_encard_eq, hIcard]

end GeneralHelpers

/-! ### Section 2: Projective Space `PG(3, p)` over `ZMod p` -/

section PG3

variable (p : ℕ) [Fact p.Prime]

private def IsNorm (v : Fin 4 → ZMod p) : Prop :=
  (v 0 = 1) ∨
  (v 0 = 0 ∧ v 1 = 1) ∨
  (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1) ∨
  (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 1)

private instance (v : Fin 4 → ZMod p) : Decidable (IsNorm p v) := by
  unfold IsNorm
  infer_instance

private abbrev PG3Pt (p : ℕ) [Fact p.Prime] := {v : Fin 4 → ZMod p // IsNorm p v}

variable {p}

private lemma isNorm_ne_zero {v : Fin 4 → ZMod p} (hv : IsNorm p v) : v ≠ 0 := by
  intro h0
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  rcases hv with h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> simp [h0] at h

private lemma exists_normalizing_coordinate {v : Fin 4 → ZMod p} (hv : IsNorm p v) :
    ∃ i : Fin 4, v i = 1 ∧ ∀ j < i, v j = 0 := by
  rcases hv with h₀ | ⟨h₀, h₁⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂, h₃⟩
  · exact ⟨0, h₀, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
  · refine ⟨1, h₁, ?_⟩
    intro j hj
    fin_cases j <;> first | exact h₀ | contradiction
  · refine ⟨2, h₂, ?_⟩
    intro j hj
    fin_cases j <;> first | exact h₀ | exact h₁ | contradiction
  · refine ⟨3, h₃, ?_⟩
    intro j hj
    fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | contradiction

private lemma isNorm_eq_of_smul {u v : Fin 4 → ZMod p} (hu : IsNorm p u) (hv : IsNorm p v)
    {c : ZMod p} (h : v = c • u) : c = 1 ∧ v = u := by
  obtain ⟨i, hu₁, hu₀⟩ := exists_normalizing_coordinate hu
  obtain ⟨j, hv₁, hv₀⟩ := exists_normalizing_coordinate hv
  have hc0 : c ≠ 0 := by
    intro hc
    have hz : v = 0 := by rw [h, hc, zero_smul]
    exact isNorm_ne_zero hv hz
  have eq : ∀ k, v k = c * u k := congr_fun h
  have hi : ¬ i < j := by
    intro hij
    have hz := eq i
    rw [hv₀ _ hij, hu₁, mul_one] at hz
    exact hc0 hz.symm
  have hj : ¬ j < i := by
    intro hji
    have hz := eq j
    rw [hv₁, hu₀ _ hji, mul_zero] at hz
    exact one_ne_zero hz
  have hij : i = j := le_antisymm (le_of_not_gt hj) (le_of_not_gt hi)
  subst j
  have hc := eq i
  rw [hv₁, hu₁, mul_one] at hc
  exact ⟨hc.symm, by rw [h, ← hc, one_smul]⟩

private lemma exists_isNorm_smul {v : Fin 4 → ZMod p} (hv : v ≠ 0) :
    ∃ (c : ZMod p) (u : PG3Pt p), c ≠ 0 ∧ v = c • u.val := by
  by_cases h0 : v 0 ≠ 0
  · refine ⟨v 0, ⟨(v 0)⁻¹ • v, Or.inl (by simp [inv_mul_cancel₀ h0])⟩, h0, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
  · push Not at h0
    by_cases h1 : v 1 ≠ 0
    · refine ⟨v 1, ⟨(v 1)⁻¹ • v, Or.inr (Or.inl
      ⟨by simp [h0], by simp [inv_mul_cancel₀ h1]⟩)⟩, h1, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ h1, one_smul]
    · push Not at h1
      by_cases h2 : v 2 ≠ 0
      · refine ⟨v 2, ⟨(v 2)⁻¹ • v, Or.inr (Or.inr (Or.inl
        ⟨by simp [h0], by simp [h1], by simp [inv_mul_cancel₀ h2]⟩))⟩, h2, ?_⟩
        rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
      · push Not at h2
        have h3 : v 3 ≠ 0 := by
          intro h3
          apply hv
          funext i
          fin_cases i <;> assumption
        refine ⟨v 3, ⟨(v 3)⁻¹ • v, Or.inr (Or.inr (Or.inr
          ⟨by simp [h0], by simp [h1], by simp [h2], by simp [inv_mul_cancel₀ h3]⟩))⟩, h3, ?_⟩
        rw [smul_smul, mul_inv_cancel₀ h3, one_smul]

private def pg3BasisPt (i : Fin 4) : PG3Pt p :=
  ⟨Pi.single i (1 : ZMod p), by
    fin_cases i
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by simp, by simp, by simp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by simp, by simp, by simp, by simp⟩))⟩

private lemma pg3_card_ge_two : 2 ≤ Fintype.card (PG3Pt p) := by
  have hne : (pg3BasisPt (p := p) 0) ≠ pg3BasisPt 1 := by
    intro h
    have h0 := congr_fun (congr_arg Subtype.val h) 0
    simp [pg3BasisPt] at h0
  have hcard : ({pg3BasisPt (p := p) 0, pg3BasisPt 1} : Finset (PG3Pt p)).card = 2 :=
    Finset.card_pair hne
  rw [← hcard]
  exact Finset.card_le_univ _

private lemma pg3_pair_linear_combo {u v : PG3Pt p} (huv : u ≠ v) {a b : ZMod p}
    (h : a • u.val + b • v.val = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero] at h
    rcases smul_eq_zero.mp h with ha | hu0
    · exact ⟨ha, rfl⟩
    · exact absurd hu0 (isNorm_ne_zero u.property)
  · exfalso
    have hv : v.val = (-(b⁻¹ * a)) • u.val := by
      have h1 : b • v.val = -(a • u.val) := eq_neg_of_add_eq_zero_right h
      calc
        v.val = b⁻¹ • (b • v.val) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = b⁻¹ • (-(a • u.val)) := by rw [h1]
        _ = (-(b⁻¹ * a)) • u.val := by rw [smul_neg, smul_smul, neg_smul]
    have heq := (isNorm_eq_of_smul u.property v.property hv).2
    exact huv (Subtype.ext heq.symm)

private lemma pg3_linearIndepOn_finrank_eq_card {I : Finset (PG3Pt p)}
    (hI : LinearIndepOn (ZMod p) Subtype.val (I : Set (PG3Pt p))) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (Subtype.val '' (I : Set (PG3Pt p))))
      = I.card := by
  have hrange : Set.range (fun x : (I : Set (PG3Pt p)) => (x : PG3Pt p).val) =
      Subtype.val '' (I : Set (PG3Pt p)) := by
    ext v
    simp
  rw [← hrange]
  have hfin := finrank_span_eq_card hI
  have hcard : Fintype.card ↥(I : Set (PG3Pt p)) = I.card := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Finset.mem_coe)), Fintype.card_coe]
  exact hfin.trans hcard

private noncomputable def pg3IndepMatroid (p : ℕ) [Fact p.Prime] : IndepMatroid (PG3Pt p) :=
  IndepMatroid.ofFinset
    Set.univ
    (fun I => LinearIndepOn (ZMod p) Subtype.val (I : Set (PG3Pt p)))
    (by simp [linearIndepOn_empty])
    (fun I J hJ hIJ => hJ.mono (Finset.coe_subset.mpr hIJ))
    (by
      intro I J hI hJ hcard
      by_contra hno
      push Not at hno
      have hsub : Submodule.span (ZMod p) (Subtype.val '' (J : Set (PG3Pt p))) ≤
          Submodule.span (ZMod p) (Subtype.val '' (I : Set (PG3Pt p))) := by
        rw [Submodule.span_le]
        rintro _ ⟨e, heJ, rfl⟩
        by_cases heI : e ∈ I
        · exact Submodule.subset_span ⟨e, heI, rfl⟩
        · by_contra hnot
          have hlin : LinearIndepOn (ZMod p) Subtype.val
            ((insert e I : Finset (PG3Pt p)) : Set (PG3Pt p)) := by
            rw [Finset.coe_insert]
            exact hI.insert hnot
          exact hno e heJ heI hlin
      have hle := Submodule.finrank_mono hsub
      rw [pg3_linearIndepOn_finrank_eq_card hJ, pg3_linearIndepOn_finrank_eq_card hI] at hle
      omega)
    (fun _ _ => Set.subset_univ _)

private noncomputable def pg3 (p : ℕ) [Fact p.Prime] : Matroid (PG3Pt p) :=
  (pg3IndepMatroid p).matroid

private lemma pg3_ground : (pg3 p).E = Set.univ := rfl

private lemma pg3_indep_finset (I : Finset (PG3Pt p)) :
    (pg3 p).Indep (I : Set (PG3Pt p)) ↔
      LinearIndepOn (ZMod p) Subtype.val (I : Set (PG3Pt p)) := by
  rw [pg3, IndepMatroid.matroid_indep_iff, pg3IndepMatroid, IndepMatroid.ofFinset_indep]

private lemma pg3_indep_set (I : Set (PG3Pt p)) :
    (pg3 p).Indep I ↔ LinearIndepOn (ZMod p) Subtype.val I := by
  conv_lhs => rw [← coe_setToFinset I]
  conv_rhs => rw [← coe_setToFinset I]
  exact pg3_indep_finset (setToFinset I)

private lemma pg3_eRk (S : Finset (PG3Pt p)) :
    (pg3 p).eRk (S : Set (PG3Pt p)) =
      (Module.finrank (ZMod p) (Submodule.span (ZMod p)
        (Subtype.val '' (S : Set (PG3Pt p)))) : ℕ∞) := by
  obtain ⟨B, hB⟩ := (pg3 p).exists_isBasis (S : Set (PG3Pt p)) (by simp [pg3_ground])
  rw [← hB.encard_eq_eRk, encard_eq_setToFinset_card]
  set Bf := setToFinset B
  have hBf_coe : (Bf : Set (PG3Pt p)) = B := coe_setToFinset B
  have hBf_ind : LinearIndepOn (ZMod p) Subtype.val (Bf : Set (PG3Pt p)) := by
    rw [hBf_coe]
    exact (pg3_indep_set B).mp hB.indep
  have hBf_sub : Bf ⊆ S := by
    intro x hx
    exact hB.subset (mem_setToFinset.mp hx)
  have hspan_eq : Submodule.span (ZMod p) (Subtype.val '' (Bf : Set (PG3Pt p))) =
      Submodule.span (ZMod p) (Subtype.val '' (S : Set (PG3Pt p))) := by
    refine le_antisymm (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hBf_sub))) ?_
    rw [Submodule.span_le]
    rintro _ ⟨e, heS, rfl⟩
    by_contra hnot
    have heBf : e ∉ Bf := by
      intro hm
      exact hnot (Submodule.subset_span ⟨e, hm, rfl⟩)
    have hins_ind : (pg3 p).Indep (insert e B) := by
      rw [← hBf_coe, ← Finset.coe_insert, pg3_indep_finset, Finset.coe_insert]
      exact hBf_ind.insert hnot
    have hins_sub : insert e B ⊆ (S : Set (PG3Pt p)) := Set.insert_subset heS hB.subset
    have heq : B = insert e B := hB.eq_of_subset_indep hins_ind (Set.subset_insert e B) hins_sub
    have heB : e ∈ B := by rw [heq]; exact Set.mem_insert e B
    exact heBf (mem_setToFinset.mpr heB)
  rw [← hspan_eq, pg3_linearIndepOn_finrank_eq_card hBf_ind]

private lemma pg3_eRank : (pg3 p).eRank = 4 := by
  rw [Matroid.eRank_def, pg3_ground, ← Finset.coe_univ, pg3_eRk]
  have hspan : Submodule.span (ZMod p)
    (Subtype.val '' ((Finset.univ : Finset (PG3Pt p)) : Set (PG3Pt p))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin 4, v i • (pg3BasisPt (p := p) i).val := by
      funext j
      simp [pg3BasisPt, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨pg3BasisPt i, Finset.mem_univ _, rfl⟩
  rw [hspan, finrank_top, Module.finrank_fin_fun]
  rfl

private lemma pg3_indep_singleton (e : PG3Pt p) : (pg3 p).Indep {e} := by
  rw [pg3_indep_set]
  exact LinearIndepOn.singleton (isNorm_ne_zero e.property)

private lemma pg3_indep_pair {e f : PG3Pt p} (hne : e ≠ f) : (pg3 p).Indep {e, f} := by
  rw [pg3_indep_set, LinearIndepOn.pair_iff _ hne]
  intro c d hcd
  exact pg3_pair_linear_combo hne hcd

private lemma pg3_isFlat_iff (F : Finset (PG3Pt p)) :
    (pg3 p).IsFlat (F : Set (PG3Pt p)) ↔
      ∀ x : PG3Pt p, x.val ∈ Submodule.span (ZMod p) (Subtype.val '' (F : Set (PG3Pt p))) → x ∈ F
        := by
  rw [isFlat_iff_eRk_lt_insert (pg3 p) pg3_ground F]
  constructor
  · intro hinc x hx
    by_contra hxF
    have hlt := hinc x hxF
    rw [← Finset.coe_insert, pg3_eRk, pg3_eRk] at hlt
    have hsp : Submodule.span (ZMod p) (Subtype.val ''
      ((insert x F : Finset (PG3Pt p)) : Set (PG3Pt p))) =
        Submodule.span (ZMod p) (Subtype.val '' (F : Set (PG3Pt p))) := by
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert_eq_span hx]
    rw [hsp] at hlt
    exact lt_irrefl _ hlt
  · intro hclosed e heF
    rw [← Finset.coe_insert, pg3_eRk, pg3_eRk]
    have hnot : e.val ∉ Submodule.span (ZMod p) (Subtype.val '' (F : Set (PG3Pt p))) :=
      fun hm => heF (hclosed e hm)
    have hlt_sub : Submodule.span (ZMod p) (Subtype.val '' (F : Set (PG3Pt p))) <
        Submodule.span (ZMod p) (Subtype.val '' ((insert e F : Finset (PG3Pt p)) : Set (PG3Pt p)))
          := by
      rw [Finset.coe_insert, Set.image_insert_eq]
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) ?_
      intro heq
      apply hnot
      rw [heq]
      exact Submodule.subset_span (Set.mem_insert _ _)
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt hlt_sub

private lemma pg3_rank0_flat_iff (F : Finset (PG3Pt p)) :
    ((pg3 p).IsFlat (F : Set (PG3Pt p)) ∧ (pg3 p).eRk (F : Set (PG3Pt p)) = 0) ↔ F = ∅ := by
  constructor
  · rintro ⟨_, hrk⟩
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have h1 : (1 : ℕ∞) ≤ (pg3 p).eRk (F : Set (PG3Pt p)) := by
      have hsing := (pg3_indep_singleton x).eRk_eq_encard
      rw [Set.encard_singleton] at hsing
      rw [← hsing]
      exact (pg3 p).eRk_mono (Set.singleton_subset_iff.mpr hx)
    rw [hrk] at h1
    exact absurd h1 (by decide)
  · rintro rfl
    refine ⟨?_, by simp⟩
    rw [pg3_isFlat_iff]
    intro x hx
    simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hx
    exact absurd hx (isNorm_ne_zero x.property)

private lemma pg3_rank1_flat_iff (F : Finset (PG3Pt p)) :
    ((pg3 p).IsFlat (F : Set (PG3Pt p)) ∧ (pg3 p).eRk (F : Set (PG3Pt p)) = 1) ↔
      ∃ x : PG3Pt p, F = {x} := by
  constructor
  · rintro ⟨_, hrk⟩
    have hne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp at hrk
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => ?_⟩⟩
    by_contra hne_xy
    have h2 : (2 : ℕ∞) ≤ (pg3 p).eRk (F : Set (PG3Pt p)) := by
      have hpair := (pg3_indep_pair hne_xy).eRk_eq_encard
      rw [Set.encard_pair hne_xy] at hpair
      rw [← hpair]
      exact (pg3 p).eRk_mono (Set.pair_subset hy hx)
    rw [hrk] at h2
    exact absurd h2 (by decide)
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [pg3_isFlat_iff]
      intro y hy
      simp only [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hy
      obtain ⟨c, hc⟩ := hy
      have heq := (isNorm_eq_of_smul x.property y.property hc.symm).2
      exact Finset.mem_singleton.mpr (Subtype.ext heq)
    · rw [Finset.coe_singleton, (pg3_indep_singleton x).eRk_eq_encard, Set.encard_singleton]

private lemma pg3_rank2_flat_card {F : Finset (PG3Pt p)}
    (hF : (pg3 p).IsFlat (F : Set (PG3Pt p))) (hrk : (pg3 p).eRk (F : Set (PG3Pt p)) = 2) :
    F.card = p + 1 := by
  obtain ⟨B, hB⟩ := (pg3 p).exists_isBasis (F : Set (PG3Pt p)) (by simp [pg3_ground])
  set Bf := setToFinset B
  have hBf_card : Bf.card = 2 := by
    have h1 : (Bf.card : ℕ∞) = 2 := by
      rw [← encard_eq_setToFinset_card, hB.encard_eq_eRk, hrk]
    exact Nat.cast_injective h1
  obtain ⟨u, v, huv, hBf_eq⟩ := Finset.card_eq_two.mp hBf_card
  have huBf : u ∈ Bf := by rw [hBf_eq]; simp
  have hvBf : v ∈ Bf := by rw [hBf_eq]; simp
  have huF : u ∈ F := hB.subset (mem_setToFinset.mp huBf)
  have hvF : v ∈ F := hB.subset (mem_setToFinset.mp hvBf)
  have hspan_eq : Submodule.span (ZMod p) ({u.val, v.val} : Set (Fin 4 → ZMod p)) =
      Submodule.span (ZMod p) (Subtype.val '' (F : Set (PG3Pt p))) := by
    have hle : Submodule.span (ZMod p) ({u.val, v.val} : Set (Fin 4 → ZMod p)) ≤
        Submodule.span (ZMod p) (Subtype.val '' (F : Set (PG3Pt p))) := by
      rw [Submodule.span_le]
      rintro w (rfl | rfl)
      · exact Submodule.subset_span ⟨u, huF, rfl⟩
      · exact Submodule.subset_span ⟨v, hvF, rfl⟩
    have hfin1 : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) ({u.val, v.val} : Set (Fin 4 → ZMod p))) = 2 := by
      have hind : LinearIndepOn (ZMod p) Subtype.val (({u, v} : Finset (PG3Pt p)) : Set (PG3Pt p))
        := by
        rw [← pg3_indep_finset, Finset.coe_pair]
        exact pg3_indep_pair huv
      have h1 := pg3_linearIndepOn_finrank_eq_card hind
      rw [Finset.card_pair huv, Finset.coe_pair, Set.image_pair] at h1
      exact h1
    have hfin2 : Module.finrank (ZMod p) (Submodule.span (ZMod p)
      (Subtype.val '' (F : Set (PG3Pt p)))) = 2 := by
      rw [pg3_eRk] at hrk
      exact Nat.cast_injective hrk
    exact Submodule.eq_of_le_of_finrank_eq hle (hfin1.trans hfin2.symm)
  have hmem_F : ∀ w : PG3Pt p, w ∈ F
    ↔ w.val ∈ Submodule.span (ZMod p) ({u.val, v.val} : Set (Fin 4 → ZMod p)) := by
    intro w
    constructor
    · intro hw
      rw [hspan_eq]
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    · intro hw
      rw [hspan_eq] at hw
      exact (pg3_isFlat_iff F).mp hF w hw
  have hne_comb : ∀ t : ZMod p, u.val + t • v.val ≠ 0 := by
    intro t h0
    have h1 : (1 : ZMod p) • u.val + t • v.val = 0 := by simpa using h0
    have h10 := (pg3_pair_linear_combo huv h1).1
    exact one_ne_zero h10
  let g : ZMod p → PG3Pt p := fun t => Classical.choose
    (Classical.choose_spec (exists_isNorm_smul (hne_comb t)))
  have hg_spec : ∀ t : ZMod p, ∃ c : ZMod p, c ≠ 0 ∧ u.val + t • v.val = c • (g t).val := by
    intro t
    exact ⟨Classical.choose (exists_isNorm_smul (hne_comb t)),
      Classical.choose_spec (Classical.choose_spec (exists_isNorm_smul (hne_comb t)))⟩
  let f : Option (ZMod p) → PG3Pt p := fun
    | none => v
    | some t => g t
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some t =>
        exfalso
        obtain ⟨c, hc, hct⟩ := hg_spec t
        simp only [f] at hxy
        rw [← hxy] at hct
        have h0 : (1 : ZMod p) • u.val + (t - c) • v.val = 0 := by
          rw [one_smul, sub_smul, ← add_sub_assoc, hct, sub_self]
        exact one_ne_zero (pg3_pair_linear_combo huv h0).1
    | some t₁ =>
      cases y with
      | none =>
        exfalso
        obtain ⟨c, hc, hct⟩ := hg_spec t₁
        simp only [f] at hxy
        rw [hxy] at hct
        have h0 : (1 : ZMod p) • u.val + (t₁ - c) • v.val = 0 := by
          rw [one_smul, sub_smul, ← add_sub_assoc, hct, sub_self]
        exact one_ne_zero (pg3_pair_linear_combo huv h0).1
      | some t₂ =>
        congr 1
        simp only [f] at hxy
        obtain ⟨c₁, hc₁, hct₁⟩ := hg_spec t₁
        obtain ⟨c₂, hc₂, hct₂⟩ := hg_spec t₂
        rw [hxy] at hct₁
        have hcomb : c₂ • (u.val + t₁ • v.val) = c₁ • (u.val + t₂ • v.val) := by
          rw [hct₁, hct₂, smul_smul, smul_smul, mul_comm]
        have h0 : (c₂ - c₁) • u.val + (c₂ * t₁ - c₁ * t₂) • v.val = 0 := by
          simp only [sub_smul, mul_smul]
          have h2 : c₂ • u.val + c₂ • (t₁ • v.val) - (c₁ • u.val + c₁ • (t₂ • v.val)) = 0 := by
            rw [← smul_add, ← smul_add, hcomb, sub_self]
          rw [← h2]
          abel
        have ⟨hc_eq, ht_eq⟩ := pg3_pair_linear_combo huv h0
        have hc12 : c₂ = c₁ := sub_eq_zero.mp hc_eq
        rw [hc12] at ht_eq
        have hmul : c₁ * (t₁ - t₂) = 0 := by rw [mul_sub]; exact ht_eq
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h hc₁
        · exact sub_eq_zero.mp h
  have hF_eq : F = Finset.univ.image f := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hmem_F, Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, hab⟩
      by_cases ha : a = 0
      · subst ha
        simp only [zero_smul, zero_add] at hab
        have heq := (isNorm_eq_of_smul v.property w.property hab.symm).2
        exact ⟨none, Subtype.ext heq.symm⟩
      · refine ⟨some (a⁻¹ * b), ?_⟩
        simp only [f]
        obtain ⟨c, hc, hct⟩ := hg_spec (a⁻¹ * b)
        have h1 : u.val + (a⁻¹ * b) • v.val = a⁻¹ • w.val := by
          rw [← hab, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, smul_smul]
        have h2 : w.val = (a * c) • (g (a⁻¹ * b)).val := by
          calc
            w.val = a • (a⁻¹ • w.val) := by rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
            _ = a • (u.val + (a⁻¹ * b) • v.val) := by rw [h1]
            _ = a • (c • (g (a⁻¹ * b)).val) := by rw [hct]
            _ = (a * c) • (g (a⁻¹ * b)).val := by rw [smul_smul]
        exact Subtype.ext (isNorm_eq_of_smul (g (a⁻¹ * b)).property w.property h2).2.symm
    · rintro ⟨x, rfl⟩
      cases x with
      | none =>
        exact ⟨0, 1, by simp [f]⟩
      | some t =>
        obtain ⟨c, hc, hct⟩ := hg_spec t
        refine ⟨c⁻¹, c⁻¹ * t, ?_⟩
        simp only [f]
        calc
          c⁻¹ • u.val + (c⁻¹ * t) • v.val = c⁻¹ • (u.val + t • v.val)
            := by rw [smul_add, smul_smul]
          _ = c⁻¹ • (c • (g t).val) := by rw [hct]
          _ = (g t).val := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hF_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_option, ZMod.card]

private lemma pg3_rank3_flat_card_ge {F : Finset (PG3Pt p)}
    (hF : (pg3 p).IsFlat (F : Set (PG3Pt p))) (hrk : (pg3 p).eRk (F : Set (PG3Pt p)) = 3) :
    p + 2 ≤ F.card := by
  obtain ⟨B, hB⟩ := (pg3 p).exists_isBasis (F : Set (PG3Pt p)) (by simp [pg3_ground])
  set Bf := setToFinset B
  have hBf_card : Bf.card = 3 := by
    have h1 : (Bf.card : ℕ∞) = 3 := by
      rw [← encard_eq_setToFinset_card, hB.encard_eq_eRk, hrk]
    exact Nat.cast_injective h1
  have hBf_ne : Bf.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c, hcBf⟩ := hBf_ne
  set B' := Bf.erase c
  have hB'_card : B'.card = 2 := by
    rw [Finset.card_erase_of_mem hcBf, hBf_card]
  have hB'_sub_B : (B' : Set (PG3Pt p)) ⊆ B := by
    intro x hx
    exact mem_setToFinset.mp (Finset.erase_subset c Bf hx)
  have hB'_ind : (pg3 p).Indep (B' : Set (PG3Pt p)) := hB.indep.subset hB'_sub_B
  set L := setToFinset ((pg3 p).closure (B' : Set (PG3Pt p)))
  have hL_flat : (pg3 p).IsFlat (L : Set (PG3Pt p)) := by
    rw [coe_setToFinset]
    exact (pg3 p).isFlat_closure _
  have hL_rk : (pg3 p).eRk (L : Set (PG3Pt p)) = 2 := by
    rw [coe_setToFinset, (pg3 p).eRk_closure_eq, hB'_ind.eRk_eq_encard, finset_encard_eq, hB'_card]
    rfl
  have hL_card : L.card = p + 1 := pg3_rank2_flat_card hL_flat hL_rk
  have hL_sub_F : L ⊆ F := by
    intro x hx
    have hx' : x ∈ (pg3 p).closure (B' : Set (PG3Pt p)) := mem_setToFinset.mp hx
    have hcl : (pg3 p).closure (B' : Set (PG3Pt p)) ⊆ (pg3 p).closure (F : Set (PG3Pt p)) :=
      (pg3 p).closure_subset_closure (hB'_sub_B.trans hB.subset)
    rw [hF.closure] at hcl
    exact hcl hx'
  have hcF : c ∈ F := hB.subset (mem_setToFinset.mp hcBf)
  have hc_not_L : c ∉ L := by
    intro hcL
    have hBf_sub_L : (Bf : Set (PG3Pt p)) ⊆ (L : Set (PG3Pt p)) := by
      intro x hx
      by_cases hxc : x = c
      · rwa [hxc]
      · have hxB' : x ∈ (B' : Set (PG3Pt p)) := Finset.mem_erase.mpr ⟨hxc, hx⟩
        exact mem_setToFinset.mpr ((pg3 p).subset_closure _ (by simp [pg3_ground]) hxB')
    have h3le2 : (3 : ℕ∞) ≤ 2 := by
      calc
        (3 : ℕ∞) = (pg3 p).eRk (Bf : Set (PG3Pt p)) := by
          rw [coe_setToFinset, hB.indep.eRk_eq_encard, hB.encard_eq_eRk, hrk]
        _ ≤ (pg3 p).eRk (L : Set (PG3Pt p)) := (pg3 p).eRk_mono hBf_sub_L
        _ = 2 := hL_rk
    exact absurd h3le2 (by decide)
  have hins_sub : insert c L ⊆ F := Finset.insert_subset hcF hL_sub_F
  have hle := Finset.card_le_card hins_sub
  rw [Finset.card_insert_of_notMem hc_not_L, hL_card] at hle
  omega

end PG3

/-! ### Section 3: Uniform Matroid `U_{2, m}` on `Fin m` -/

section Unif2

private noncomputable def unif2IndepMatroid (m : ℕ) : IndepMatroid (Fin m) :=
  IndepMatroid.ofFinset
    Set.univ
    (fun I => I.card ≤ 2)
    (by simp)
    (fun I J hJ hIJ => (Finset.card_le_card hIJ).trans hJ)
    (by
      intro I J hI hJ hcard
      obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨e, heJ, heI, ?_⟩
      rw [Finset.card_insert_of_notMem heI]
      omega)
    (fun _ _ => Set.subset_univ _)

private noncomputable def unif2 (m : ℕ) : Matroid (Fin m) :=
  (unif2IndepMatroid m).matroid

private lemma unif2_ground (m : ℕ) : (unif2 m).E = Set.univ := rfl

private lemma unif2_indep_finset (m : ℕ) (I : Finset (Fin m)) :
    (unif2 m).Indep (I : Set (Fin m)) ↔ I.card ≤ 2 := by
  unfold unif2 unif2IndepMatroid
  rw [IndepMatroid.matroid_indep_iff]
  exact IndepMatroid.ofFinset_indep ..

private lemma unif2_indep_set (m : ℕ) (I : Set (Fin m)) :
    (unif2 m).Indep I ↔ (setToFinset I).card ≤ 2 := by
  conv_lhs => rw [← coe_setToFinset I]
  exact unif2_indep_finset m (setToFinset I)

private lemma unif2_indep_singleton (m : ℕ) (y : Fin m) : (unif2 m).Indep {y} := by
  rw [← Finset.coe_singleton, unif2_indep_finset]
  simp

private lemma unif2_indep_pair (m : ℕ) (y z : Fin m) : (unif2 m).Indep {y, z} := by
  rw [← Finset.coe_pair, unif2_indep_finset]
  exact Finset.card_le_two

private lemma unif2_eRk (m : ℕ) (S : Finset (Fin m)) :
    (unif2 m).eRk (S : Set (Fin m)) = ((min 2 S.card : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := (unif2 m).exists_isBasis (S : Set (Fin m)) (by simp [unif2_ground])
  rw [← hB.encard_eq_eRk, encard_eq_setToFinset_card]
  have hB_ind : (setToFinset B).card ≤ 2 := (unif2_indep_set m B).mp hB.indep
  have hB_sub : setToFinset B ⊆ S := fun x hx => hB.subset (mem_setToFinset.mp hx)
  have hle : (setToFinset B).card ≤ min 2 S.card :=
    le_min hB_ind (Finset.card_le_card hB_sub)
  obtain ⟨J, hJS, hJcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right 2 S.card)
  have hJind : (unif2 m).Indep (J : Set (Fin m)) := by
    rw [unif2_indep_finset, hJcard]
    exact Nat.min_le_left 2 S.card
  have hge : ((min 2 S.card : ℕ) : ℕ∞) ≤ ((setToFinset B).card : ℕ∞) := by
    have h1 : (J : Set (Fin m)).encard ≤ (unif2 m).eRk (S : Set (Fin m)) := by
      rw [← hJind.eRk_eq_encard]
      exact (unif2 m).eRk_mono (Finset.coe_subset.mpr hJS)
    rw [finset_encard_eq, hJcard, ← hB.encard_eq_eRk, encard_eq_setToFinset_card] at h1
    exact h1
  exact le_antisymm (Nat.cast_le.mpr hle) hge

private lemma unif2_eRank {m : ℕ} (hm : 2 ≤ m) : (unif2 m).eRank = 2 := by
  rw [Matroid.eRank_def, unif2_ground, ← Finset.coe_univ, unif2_eRk, Finset.card_univ,
    Fintype.card_fin, Nat.min_eq_left hm]
  rfl

private lemma unif2_isFlat_iff (m : ℕ) (F : Finset (Fin m)) :
    (unif2 m).IsFlat (F : Set (Fin m)) ↔ (2 ≤ F.card → F = Finset.univ) := by
  rw [isFlat_iff_eRk_lt_insert (unif2 m) (unif2_ground m) F]
  constructor
  · intro hinc h2
    ext y
    simp only [Finset.mem_univ, iff_true]
    by_contra hyF
    have hlt := hinc y hyF
    rw [← Finset.coe_insert, unif2_eRk, unif2_eRk] at hlt
    have hcard : (insert y F).card = F.card + 1 := Finset.card_insert_of_notMem hyF
    have h1 : min 2 F.card = 2 := Nat.min_eq_left h2
    have h2' : min 2 (insert y F).card = 2 := Nat.min_eq_left (by omega)
    rw [h1, h2'] at hlt
    exact lt_irrefl _ hlt
  · intro hfull y hyF
    have hlt2 : F.card < 2 := by
      by_contra hge
      push Not at hge
      rw [hfull hge] at hyF
      exact hyF (Finset.mem_univ y)
    rw [← Finset.coe_insert, unif2_eRk, unif2_eRk]
    have hcard : (insert y F).card = F.card + 1 := Finset.card_insert_of_notMem hyF
    have hlt_nat : min 2 F.card < min 2 (insert y F).card := by omega
    exact_mod_cast hlt_nat

private lemma unif2_rank0_flat_iff (m : ℕ) (F : Finset (Fin m)) :
    ((unif2 m).IsFlat (F : Set (Fin m)) ∧ (unif2 m).eRk (F : Set (Fin m)) = 0) ↔ F = ∅ := by
  rw [unif2_isFlat_iff, unif2_eRk]
  constructor
  · rintro ⟨_, hrk⟩
    have h0 : min 2 F.card = 0 := Nat.cast_injective hrk
    exact Finset.card_eq_zero.mp (by omega)
  · rintro rfl
    simp

private lemma unif2_rank1_flat_iff (m : ℕ) (F : Finset (Fin m)) :
    ((unif2 m).IsFlat (F : Set (Fin m)) ∧ (unif2 m).eRk (F : Set (Fin m)) = 1) ↔
      ∃ y : Fin m, F = {y} := by
  rw [unif2_isFlat_iff, unif2_eRk]
  constructor
  · rintro ⟨_, hrk⟩
    have h1 : min 2 F.card = 1 := Nat.cast_injective hrk
    exact Finset.card_eq_one.mp (by omega)
  · rintro ⟨y, rfl⟩
    simp

private lemma unif2_rank2_flat_iff {m : ℕ} (hm : 2 ≤ m) (F : Finset (Fin m)) :
    ((unif2 m).IsFlat (F : Set (Fin m)) ∧ (unif2 m).eRk (F : Set (Fin m)) = 2) ↔
      F = Finset.univ := by
  rw [unif2_isFlat_iff, unif2_eRk]
  constructor
  · rintro ⟨hfl, hrk⟩
    have h2 : min 2 F.card = 2 := Nat.cast_injective hrk
    exact hfl (by omega)
  · rintro rfl
    simp [Nat.min_eq_left hm]

end Unif2

/-! ### Section 4: Direct Sum & `mapEquiv` Transfer Lemmas -/

section SumAndMap

private lemma encard_sum_decomp {α β : Type*} (S : Set (α ⊕ β)) :
    S.encard = (Sum.inl ⁻¹' S).encard + (Sum.inr ⁻¹' S).encard := by
  have hunion : S = (Sum.inl '' (Sum.inl ⁻¹' S)) ∪ (Sum.inr '' (Sum.inr ⁻¹' S)) := by
    ext x
    cases x with
    | inl a => simp
    | inr b => simp
  have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S)) (Sum.inr '' (Sum.inr ⁻¹' S)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    cases h
  conv_lhs => rw [hunion]
  rw [Set.encard_union_eq hdisj, Set.InjOn.encard_image (Sum.inl_injective.injOn),
    Set.InjOn.encard_image (Sum.inr_injective.injOn)]

private lemma sum_eRk {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β)
    (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ) (S : Set (α ⊕ β)) :
    (M₁.sum M₂).eRk S = M₁.eRk (Sum.inl ⁻¹' S) + M₂.eRk (Sum.inr ⁻¹' S) := by
  have hE : (M₁.sum M₂).E = Set.univ := by
    rw [Matroid.sum_ground, hE₁, hE₂]
    ext x; cases x <;> simp
  obtain ⟨I, hI⟩ := (M₁.sum M₂).exists_isBasis S (by rw [hE]; exact Set.subset_univ S)
  have ⟨hI₁, hI₂⟩ := Matroid.sum_isBasis_iff.mp hI
  rw [← hI.encard_eq_eRk, encard_sum_decomp I, hI₁.encard_eq_eRk, hI₂.encard_eq_eRk]

private lemma sum_eRank {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β)
    (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ) :
    (M₁.sum M₂).eRank = M₁.eRank + M₂.eRank := by
  have hE : (M₁.sum M₂).E = Set.univ := by
    rw [Matroid.sum_ground, hE₁, hE₂]
    ext x; cases x <;> simp
  rw [Matroid.eRank_def, hE, sum_eRk M₁ M₂ hE₁ hE₂ Set.univ, Set.preimage_univ, Set.preimage_univ,
    ← hE₁, ← hE₂, Matroid.eRank_def, Matroid.eRank_def]

private lemma sum_isFlat_iff {α β : Type*} [Finite α] [Finite β]
    (M₁ : Matroid α) (M₂ : Matroid β) (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ)
    (F : Finset (α ⊕ β)) :
    (M₁.sum M₂).IsFlat (F : Set (α ⊕ β)) ↔
      M₁.IsFlat (Sum.inl ⁻¹' (F : Set (α ⊕ β))) ∧ M₂.IsFlat (Sum.inr ⁻¹' (F : Set (α ⊕ β))) := by
  have hE : (M₁.sum M₂).E = Set.univ := by
    rw [Matroid.sum_ground, hE₁, hE₂]
    ext x; cases x <;> simp
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let F₁ := setToFinset (Sum.inl ⁻¹' (F : Set (α ⊕ β)))
  let F₂ := setToFinset (Sum.inr ⁻¹' (F : Set (α ⊕ β)))
  have hF₁_coe : (F₁ : Set α) = Sum.inl ⁻¹' (F : Set (α ⊕ β)) := coe_setToFinset _
  have hF₂_coe : (F₂ : Set β) = Sum.inr ⁻¹' (F : Set (α ⊕ β)) := coe_setToFinset _
  rw [← hF₁_coe, ← hF₂_coe, isFlat_iff_eRk_lt_insert (M₁.sum M₂) hE F,
    isFlat_iff_eRk_lt_insert M₁ hE₁ F₁, isFlat_iff_eRk_lt_insert M₂ hE₂ F₂]
  obtain ⟨r₁, hr₁⟩ := exists_eRk_eq_nat M₁ (F₁ : Set α)
  obtain ⟨r₂, hr₂⟩ := exists_eRk_eq_nat M₂ (F₂ : Set β)
  constructor
  · intro hall
    constructor
    · intro a ha
      have haF : Sum.inl a ∉ F := fun hm => ha (mem_setToFinset.mpr hm)
      have hlt := hall (Sum.inl a) haF
      rw [sum_eRk M₁ M₂ hE₁ hE₂, sum_eRk M₁ M₂ hE₁ hE₂] at hlt
      have hpre1 : Sum.inl ⁻¹' insert (Sum.inl a) (F : Set (α ⊕ β)) = insert a (F₁ : Set α) := by
        ext x; simp [hF₁_coe]
      have hpre2 : Sum.inr ⁻¹' insert (Sum.inl a) (F : Set (α ⊕ β)) = (F₂ : Set β) := by
        ext y; simp [hF₂_coe]
      rw [hpre1, hpre2, ← hF₁_coe, ← hF₂_coe] at hlt
      obtain ⟨r₁', hr₁'⟩ := exists_eRk_eq_nat M₁ (insert a (F₁ : Set α))
      rw [hr₁, hr₂, hr₁', ← Nat.cast_add, ← Nat.cast_add, Nat.cast_lt] at hlt
      rw [hr₁, hr₁', Nat.cast_lt]
      omega
    · intro b hb
      have hbF : Sum.inr b ∉ F := fun hm => hb (mem_setToFinset.mpr hm)
      have hlt := hall (Sum.inr b) hbF
      rw [sum_eRk M₁ M₂ hE₁ hE₂, sum_eRk M₁ M₂ hE₁ hE₂] at hlt
      have hpre1 : Sum.inl ⁻¹' insert (Sum.inr b) (F : Set (α ⊕ β)) = (F₁ : Set α) := by
        ext x; simp [hF₁_coe]
      have hpre2 : Sum.inr ⁻¹' insert (Sum.inr b) (F : Set (α ⊕ β)) = insert b (F₂ : Set β) := by
        ext y; simp [hF₂_coe]
      rw [hpre1, hpre2, ← hF₁_coe, ← hF₂_coe] at hlt
      obtain ⟨r₂', hr₂'⟩ := exists_eRk_eq_nat M₂ (insert b (F₂ : Set β))
      rw [hr₁, hr₂, hr₂', ← Nat.cast_add, ← Nat.cast_add, Nat.cast_lt] at hlt
      rw [hr₂, hr₂', Nat.cast_lt]
      omega
  · rintro ⟨h1, h2⟩ e heF
    rw [sum_eRk M₁ M₂ hE₁ hE₂, sum_eRk M₁ M₂ hE₁ hE₂]
    cases e with
    | inl a =>
      have ha : a ∉ F₁ := by intro hm; exact heF (by simpa [F₁, mem_setToFinset] using hm)
      have hlt := h1 a ha
      have hpre1 : Sum.inl ⁻¹' insert (Sum.inl a) (F : Set (α ⊕ β)) = insert a (F₁ : Set α) := by
        ext x; simp [hF₁_coe]
      have hpre2 : Sum.inr ⁻¹' insert (Sum.inl a) (F : Set (α ⊕ β)) = (F₂ : Set β) := by
        ext y; simp [hF₂_coe]
      rw [hpre1, hpre2, ← hF₁_coe, ← hF₂_coe]
      obtain ⟨r₁', hr₁'⟩ := exists_eRk_eq_nat M₁ (insert a (F₁ : Set α))
      rw [hr₁, hr₁', Nat.cast_lt] at hlt
      rw [hr₁, hr₂, hr₁', ← Nat.cast_add, ← Nat.cast_add, Nat.cast_lt]
      omega
    | inr b =>
      have hb : b ∉ F₂ := by intro hm; exact heF (by simpa [F₂, mem_setToFinset] using hm)
      have hlt := h2 b hb
      have hpre1 : Sum.inl ⁻¹' insert (Sum.inr b) (F : Set (α ⊕ β)) = (F₁ : Set α) := by
        ext x; simp [hF₁_coe]
      have hpre2 : Sum.inr ⁻¹' insert (Sum.inr b) (F : Set (α ⊕ β)) = insert b (F₂ : Set β) := by
        ext y; simp [hF₂_coe]
      rw [hpre1, hpre2, ← hF₁_coe, ← hF₂_coe]
      obtain ⟨r₂', hr₂'⟩ := exists_eRk_eq_nat M₂ (insert b (F₂ : Set β))
      rw [hr₂, hr₂', Nat.cast_lt] at hlt
      rw [hr₁, hr₂, hr₂', ← Nat.cast_add, ← Nat.cast_add, Nat.cast_lt]
      omega

private lemma mapEquiv_eRk {α β : Type*} (M : Matroid α) (hE : M.E = Set.univ)
    (e : α ≃ β) (X : Set β) :
    (M.mapEquiv e).eRk X = M.eRk (e.symm '' X) := by
  have hE' : (M.mapEquiv e).E = Set.univ := by
    rw [Matroid.mapEquiv_ground_eq, hE, Set.image_univ, e.range_eq_univ]
  obtain ⟨I, hI⟩ := (M.mapEquiv e).exists_isBasis X (by rw [hE']; exact Set.subset_univ X)
  have hI' : M.IsBasis (e.symm '' I) (e.symm '' X) := (Matroid.mapEquiv_isBasis_iff e).mp hI
  rw [← hI.encard_eq_eRk, ← hI'.encard_eq_eRk, Set.InjOn.encard_image e.symm.injective.injOn]

private lemma mapEquiv_eRank {α β : Type*} (M : Matroid α) (hE : M.E = Set.univ) (e : α ≃ β) :
    (M.mapEquiv e).eRank = M.eRank := by
  have hE' : (M.mapEquiv e).E = Set.univ := by
    rw [Matroid.mapEquiv_ground_eq, hE, Set.image_univ, e.range_eq_univ]
  rw [Matroid.eRank_def, hE', mapEquiv_eRk M hE e Set.univ, Set.image_univ, e.symm.range_eq_univ,
    ← hE, Matroid.eRank_def]

private lemma mapEquiv_isFlat_iff {α β : Type*}
    (M : Matroid α) (hE : M.E = Set.univ) (e : α ≃ β) (F : Finset β) :
    (M.mapEquiv e).IsFlat (F : Set β) ↔ M.IsFlat ((F.map e.symm.toEmbedding : Finset α) : Set α)
      := by
  have hE' : (M.mapEquiv e).E = Set.univ := by
    rw [Matroid.mapEquiv_ground_eq, hE, Set.image_univ, e.range_eq_univ]
  rw [isFlat_iff_eRk_lt_insert (M.mapEquiv e) hE' F,
    isFlat_iff_eRk_lt_insert M hE (F.map e.symm.toEmbedding)]
  constructor
  · intro hall a ha
    have hea : e a ∉ F := by
      intro hm
      exact ha (Finset.mem_map.mpr ⟨e a, hm, by simp⟩)
    have hlt := hall (e a) hea
    rw [mapEquiv_eRk M hE e, mapEquiv_eRk M hE e] at hlt
    simpa [Set.image_insert_eq, Finset.coe_map] using hlt
  · intro hall b hb
    have hsb : e.symm b ∉ F.map e.symm.toEmbedding := by
      intro hm
      obtain ⟨y, hyF, hy⟩ := Finset.mem_map.mp hm
      exact hb (e.symm.injective hy ▸ hyF)
    have hlt := hall (e.symm b) hsb
    rw [mapEquiv_eRk M hE e, mapEquiv_eRk M hE e]
    simpa [Set.image_insert_eq, Finset.coe_map] using hlt

end SumAndMap

/-! ### Section 5: Disproof of `ConjectureTwoSix` via `PG(3, p) ⊕ U_{2, m}` -/

section Disproof

private def pairToSumFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S₁ : Finset α) (S₂ : Finset β) : Finset (α ⊕ β) :=
  S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩

private lemma pairToSumFinset_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S₁ : Finset α) (S₂ : Finset β) :
    (pairToSumFinset S₁ S₂).card = S₁.card + S₂.card := by
  have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
    (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨b, _, h⟩ := Finset.mem_map.mp hx₂
    cases h
  rw [pairToSumFinset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma preimage_inl_pairToSumFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S₁ : Finset α) (S₂ : Finset β) :
    Sum.inl ⁻¹' ((pairToSumFinset S₁ S₂ : Finset (α ⊕ β)) : Set (α ⊕ β)) = (S₁ : Set α) := by
  ext a
  simp [pairToSumFinset]

private lemma preimage_inr_pairToSumFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S₁ : Finset α) (S₂ : Finset β) :
    Sum.inr ⁻¹' ((pairToSumFinset S₁ S₂ : Finset (α ⊕ β)) : Set (α ⊕ β)) = (S₂ : Set β) := by
  ext b
  simp [pairToSumFinset]

private lemma sumFinset_eq_pairToSumFinset {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (S : Finset (α ⊕ β)) :
    S = pairToSumFinset (setToFinset (Sum.inl ⁻¹' (S : Set (α ⊕ β))))
                        (setToFinset (Sum.inr ⁻¹' (S : Set (α ⊕ β)))) := by
  ext x
  cases x with
  | inl a => simp [pairToSumFinset, mem_setToFinset]
  | inr b => simp [pairToSumFinset, mem_setToFinset]

private lemma avgLineLength_sum_le_three (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (hm2 : 2 ≤ m) (e : PG3Pt p ⊕ Fin m ≃ Fin n) (M : Matroid (Fin n))
    (hpack_card : ∀ S₁ S₂, ((pairToSumFinset S₁ S₂).map e.toEmbedding).card =
      S₁.card + S₂.card)
    (hpack_mem_rankFlats : ∀ {k : ℕ} {S₁ : Finset (PG3Pt p)} {S₂ : Finset (Fin m)},
      (pairToSumFinset S₁ S₂).map e.toEmbedding ∈ rankFlats M k ↔
        ((pg3 p).IsFlat (S₁ : Set (PG3Pt p)) ∧ (unif2 m).IsFlat (S₂ : Set (Fin m))) ∧
          (pg3 p).eRk (S₁ : Set (PG3Pt p)) + (unif2 m).eRk (S₂ : Set (Fin m)) = k)
    (hdecomp : ∀ F : Finset (Fin n), ∃ S₁ S₂, F = (pairToSumFinset S₁ S₂).map e.toEmbedding)
    (hm : (rankFlats (pg3 p) 2).card * p ≤ m) :
    avgLineLength M ≤ 3 := by
  let M₁ := pg3 p
  let M₂ := unif2 m
  let L₀ := (rankFlats M₁ 2).card
  let pack (S₁ : Finset (PG3Pt p)) (S₂ : Finset (Fin m)) :=
    (pairToSumFinset S₁ S₂).map e.toEmbedding
  change ∀ S₁ S₂, (pack S₁ S₂).card = S₁.card + S₂.card at hpack_card
  change ∀ F : Finset (Fin n), ∃ S₁ S₂, F = pack S₁ S₂ at hdecomp
  change ∀ {k : ℕ} {S₁ : Finset (PG3Pt p)} {S₂ : Finset (Fin m)},
    pack S₁ S₂ ∈ rankFlats M k ↔
      (M₁.IsFlat (S₁ : Set (PG3Pt p)) ∧ M₂.IsFlat (S₂ : Set (Fin m))) ∧
        M₁.eRk (S₁ : Set (PG3Pt p)) + M₂.eRk (S₂ : Set (Fin m)) = k at hpack_mem_rankFlats
  let L20 : Finset (Finset (Fin n)) := (rankFlats M₁ 2).image (fun F₁ => pack F₁ ∅)
  let L11 : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (PG3Pt p × Fin m)).image (fun xy => pack {xy.1} {xy.2})
  let L02 : Finset (Finset (Fin n)) := {pack ∅ Finset.univ}
  have hpack_inj : ∀ {S₁ S₁' S₂ S₂'}, pack S₁ S₂ = pack S₁' S₂' → S₁ = S₁' ∧ S₂ = S₂' := by
    intro S₁ S₁' S₂ S₂' heq
    have hpair : pairToSumFinset S₁ S₂ = pairToSumFinset S₁' S₂' := by
      apply Finset.map_injective e.toEmbedding heq
    constructor
    · ext a
      have := congr_arg (fun T : Finset (PG3Pt p ⊕ Fin m) => Sum.inl a ∈ T) hpair
      simpa [pairToSumFinset] using this
    · ext b
      have := congr_arg (fun T : Finset (PG3Pt p ⊕ Fin m) => Sum.inr b ∈ T) hpair
      simpa [pairToSumFinset] using this
  have hL20_card : L20.card = L₀ := by
    refine Finset.card_image_of_injective _ ?_
    intro A B hAB
    exact (hpack_inj hAB).1
  have hL11_card : L11.card = Fintype.card (PG3Pt p) * m := by
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_prod]
    · intro x y hxy
      have ⟨h1, h2⟩ := hpack_inj hxy
      exact Prod.ext (Finset.singleton_injective h1) (Finset.singleton_injective h2)
  have hL02_card : L02.card = 1 := Finset.card_singleton _
  have hDisj_20_11 : Disjoint L20 L11 := by
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    obtain ⟨F₁, _, rfl⟩ := Finset.mem_image.mp hL1
    obtain ⟨⟨x, y⟩, _, hxy⟩ := Finset.mem_image.mp hL2
    have h2 := (hpack_inj hxy).2
    have hcard := congr_arg Finset.card h2
    simp at hcard
  have hDisj_20_02 : Disjoint L20 L02 := by
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    obtain ⟨F₁, _, rfl⟩ := Finset.mem_image.mp hL1
    have hxy := Finset.mem_singleton.mp hL2
    have h2 := (hpack_inj hxy).2
    have hcard := congr_arg Finset.card h2
    simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hDisj_11_02 : Disjoint L11 L02 := by
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hL1
    have hxy := Finset.mem_singleton.mp hL2
    have h1 := (hpack_inj hxy).1
    have hcard := congr_arg Finset.card h1
    simp at hcard
  have hLines_eq : rankFlats M 2 = L20 ∪ L11 ∪ L02 := by
    ext L
    constructor
    · intro hL
      obtain ⟨S₁, S₂, rfl⟩ := hdecomp L
      rw [hpack_mem_rankFlats] at hL
      rcases hL with ⟨⟨hF₁, hF₂⟩, hrk⟩
      obtain ⟨r₁, hr₁⟩ := exists_eRk_eq_nat M₁ (S₁ : Set (PG3Pt p))
      have hr₂_eq : M₂.eRk (S₂ : Set (Fin m)) = ((min 2 S₂.card : ℕ) : ℕ∞) := unif2_eRk m S₂
      set r₂ := min 2 S₂.card
      have hsum2 : r₁ + r₂ = 2 := by
        have h1 : ((r₁ + r₂ : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞) := by
          rw [Nat.cast_add, ← hr₁, ← hr₂_eq]
          exact hrk
        exact Nat.cast_injective h1
      have hcases : (r₁ = 2 ∧ r₂ = 0) ∨ (r₁ = 1 ∧ r₂ = 1) ∨ (r₁ = 0 ∧ r₂ = 2) := by omega
      rcases hcases with ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩
      · have hS2 : S₂ = ∅ := (unif2_rank0_flat_iff m S₂).mp ⟨hF₂, by rw [hr₂_eq, hr2]; rfl⟩
        subst hS2
        refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨S₁, ?_, rfl⟩))
        simp only [rankFlats, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hF₁, hr₁⟩
      · obtain ⟨x, rfl⟩ := (pg3_rank1_flat_iff S₁).mp ⟨hF₁, hr₁⟩
        obtain ⟨y, rfl⟩ := (unif2_rank1_flat_iff m S₂).mp ⟨hF₂, by rw [hr₂_eq, hr2]; rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩))
      · have hS1 : S₁ = ∅ := (pg3_rank0_flat_iff S₁).mp ⟨hF₁, hr₁⟩
        have hS2 : S₂ = Finset.univ := (unif2_rank2_flat_iff hm2 S₂).mp
          ⟨hF₂, by rw [hr₂_eq, hr2]; rfl⟩
        subst hS1; subst hS2
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · intro hL
      rcases Finset.mem_union.mp hL with hL12 | hL3
      · rcases Finset.mem_union.mp hL12 with hL1 | hL2
        · obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hL1
          simp only [rankFlats, Finset.mem_filter, Finset.mem_univ, true_and] at hF₁
          rw [hpack_mem_rankFlats]
          have h0 := (unif2_rank0_flat_iff m ∅).mpr rfl
          exact ⟨⟨hF₁.1, h0.1⟩, by rw [hF₁.2, h0.2]; rfl⟩
        · obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hL2
          rw [hpack_mem_rankFlats]
          have h1 := (pg3_rank1_flat_iff {x}).mpr ⟨x, rfl⟩
          have h2 := (unif2_rank1_flat_iff m {y}).mpr ⟨y, rfl⟩
          exact ⟨⟨h1.1, h2.1⟩, by rw [h1.2, h2.2]; rfl⟩
      · rw [Finset.mem_singleton.mp hL3, hpack_mem_rankFlats]
        have h0 := (pg3_rank0_flat_iff (p := p) ∅).mpr rfl
        have h2 := (unif2_rank2_flat_iff hm2 Finset.univ).mpr rfl
        exact ⟨⟨h0.1, h2.1⟩, by rw [h0.2, h2.2]; rfl⟩
  have hDisj_2011_02 : Disjoint (L20 ∪ L11) L02
    := Finset.disjoint_union_left.mpr ⟨hDisj_20_02, hDisj_11_02⟩
  have hLines_card : (rankFlats M 2).card = L₀ + Fintype.card (PG3Pt p) * m + 1 := by
    rw [hLines_eq, Finset.card_union_of_disjoint hDisj_2011_02,
      Finset.card_union_of_disjoint hDisj_20_11,
      hL20_card, hL11_card, hL02_card]
  have hSum_L20 : ∑ L ∈ L20, L.card = L₀ * (p + 1) := by
    have hconst : ∀ L ∈ L20, L.card = p + 1 := by
      intro L hL
      obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hL
      simp only [rankFlats, Finset.mem_filter, Finset.mem_univ, true_and] at hF₁
      rw [hpack_card, Finset.card_empty, add_zero]
      exact pg3_rank2_flat_card hF₁.1 hF₁.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hL20_card]
  have hSum_L11 : ∑ L ∈ L11, L.card = Fintype.card (PG3Pt p) * m * 2 := by
    have hconst : ∀ L ∈ L11, L.card = 2 := by
      intro L hL
      obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hL
      rw [hpack_card, Finset.card_singleton, Finset.card_singleton]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hL11_card]
  have hSum_L02 : ∑ L ∈ L02, L.card = m := by
    simp [L02, hpack_card]
  have hLines_sum : ∑ L ∈ rankFlats M 2, L.card =
      L₀ * (p + 1) + Fintype.card (PG3Pt p) * m * 2 + m := by
    rw [hLines_eq, Finset.sum_union hDisj_2011_02, Finset.sum_union hDisj_20_11,
      hSum_L20, hSum_L11, hSum_L02]
  rw [avgLineLength, sum_nat_cast_real, hLines_sum, hLines_card]
  have hpos : (0 : ℝ) < ((L₀ + Fintype.card (PG3Pt p) * m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hN2 : 2 ≤ Fintype.card (PG3Pt p) := pg3_card_ge_two (p := p)
  have hnat : L₀ * (p + 1) + Fintype.card (PG3Pt p) * m * 2 + m ≤
      3 * (L₀ + Fintype.card (PG3Pt p) * m + 1) := by
    have h2m : 2 * m ≤ Fintype.card (PG3Pt p) * m := Nat.mul_le_mul_right m hN2
    have hL0p : L₀ * p ≤ m := hm
    have hmul : L₀ * (p + 1) = L₀ * p + L₀ := by ring
    linarith
  have hcast : ((L₀ * (p + 1) + Fintype.card (PG3Pt p) * m * 2 + m : ℕ) : ℝ) ≤
      ((3 * (L₀ + Fintype.card (PG3Pt p) * m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  simpa [Nat.cast_mul] using hcast

/-- Rank-six simple matroids with bounded average line-length and large average plane-size. -/
theorem counterexample_for_prime (p : ℕ) [Fact p.Prime] :
    ∃ (n : ℕ) (M : Matroid (Fin n)),
      IsSimple M ∧ M.eRank = 6 ∧ avgLineLength M ≤ 3 ∧ ((p : ℝ) + 2) ≤ avgPlaneSize M := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set M₁ : Matroid (PG3Pt p) := pg3 p
  set L₀ : ℕ := (rankFlats M₁ 2).card
  set m : ℕ := L₀ * p + p + 1
  have hm_ge : p + 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  set M₂ : Matroid (Fin m) := unif2 m
  set Msum : Matroid (PG3Pt p ⊕ Fin m) := M₁.sum M₂
  set n : ℕ := Fintype.card (PG3Pt p ⊕ Fin m)
  let e : PG3Pt p ⊕ Fin m ≃ Fin n := Fintype.equivFin (PG3Pt p ⊕ Fin m)
  set M : Matroid (Fin n) := Msum.mapEquiv e
  have hE₁ : M₁.E = Set.univ := pg3_ground
  have hE₂ : M₂.E = Set.univ := unif2_ground m
  have hEsum : Msum.E = Set.univ := by
    rw [Matroid.sum_ground, hE₁, hE₂]
    ext x; cases x <;> simp
  have hEM : M.E = Set.univ := by
    rw [Matroid.mapEquiv_ground_eq, hEsum, Set.image_univ, e.range_eq_univ]
  -- 1. IsSimple M
  have hSimple : IsSimple M := by
    constructor
    · intro x _
      rw [Matroid.mapEquiv_indep_iff, Set.image_singleton, Matroid.sum_indep_iff]
      cases hx : e.symm x with
      | inl a =>
        have h1 : Sum.inl ⁻¹' ({Sum.inl a} : Set (PG3Pt p ⊕ Fin m)) = {a} := by
            ext z
            simp
        have h2 : Sum.inr ⁻¹' ({Sum.inl a} : Set (PG3Pt p ⊕ Fin m)) = ∅ := by
            ext z
            simp
        rw [h1, h2]
        exact ⟨pg3_indep_singleton a, M₂.empty_indep⟩
      | inr b =>
        have h1 : Sum.inl ⁻¹' ({Sum.inr b} : Set (PG3Pt p ⊕ Fin m)) = ∅ := by
            ext z
            simp
        have h2 : Sum.inr ⁻¹' ({Sum.inr b} : Set (PG3Pt p ⊕ Fin m)) = {b} := by
            ext z
            simp
        rw [h1, h2]
        exact ⟨M₁.empty_indep, unif2_indep_singleton m b⟩
    · intro x _ y _ hxy
      have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      rw [Matroid.mapEquiv_indep_iff, Set.image_pair, Matroid.sum_indep_iff]
      cases hx : e.symm x with
      | inl a =>
        cases hy : e.symm y with
        | inl a' =>
          have ha : a ≠ a' := by intro h; apply hne; rw [hx, hy, h]
          have h1 : Sum.inl ⁻¹' ({Sum.inl a, Sum.inl a'} : Set (PG3Pt p ⊕ Fin m)) = {a, a'} := by
            ext z
            simp
          have h2 : Sum.inr ⁻¹' ({Sum.inl a, Sum.inl a'} : Set (PG3Pt p ⊕ Fin m)) = ∅ := by
            ext z
            simp
          rw [h1, h2]
          exact ⟨pg3_indep_pair ha, M₂.empty_indep⟩
        | inr b =>
          have h1 : Sum.inl ⁻¹' ({Sum.inl a, Sum.inr b} : Set (PG3Pt p ⊕ Fin m)) = {a} := by
            ext z
            simp
          have h2 : Sum.inr ⁻¹' ({Sum.inl a, Sum.inr b} : Set (PG3Pt p ⊕ Fin m)) = {b} := by
            ext z
            simp
          rw [h1, h2]
          exact ⟨pg3_indep_singleton a, unif2_indep_singleton m b⟩
      | inr b =>
        cases hy : e.symm y with
        | inl a =>
          have h1 : Sum.inl ⁻¹' ({Sum.inr b, Sum.inl a} : Set (PG3Pt p ⊕ Fin m)) = {a} := by
            ext z
            simp
          have h2 : Sum.inr ⁻¹' ({Sum.inr b, Sum.inl a} : Set (PG3Pt p ⊕ Fin m)) = {b} := by
            ext z
            simp
          rw [h1, h2]
          exact ⟨pg3_indep_singleton a, unif2_indep_singleton m b⟩
        | inr b' =>
          have h1 : Sum.inl ⁻¹' ({Sum.inr b, Sum.inr b'} : Set (PG3Pt p ⊕ Fin m)) = ∅ := by
            ext z
            simp
          have h2 : Sum.inr ⁻¹' ({Sum.inr b, Sum.inr b'} : Set (PG3Pt p ⊕ Fin m)) = {b, b'} := by
            ext z
            simp
          rw [h1, h2]
          exact ⟨M₁.empty_indep, unif2_indep_pair m b b'⟩
  -- 2. Rank = 6
  have hRank : M.eRank = 6 := by
    rw [mapEquiv_eRank Msum hEsum e, sum_eRank M₁ M₂ hE₁ hE₂, pg3_eRank, unif2_eRank hm2]
    rfl
  -- Helper: flat & rank characterization on M
  let pack : Finset (PG3Pt p) → Finset (Fin m) → Finset (Fin n) :=
    fun S₁ S₂ => (pairToSumFinset S₁ S₂).map e.toEmbedding
  have hpack_card : ∀ S₁ S₂, (pack S₁ S₂).card = S₁.card + S₂.card := by
    intro S₁ S₂
    simp [pack, pairToSumFinset_card]
  have hpack_mem_rankFlats : ∀ {k : ℕ} {S₁ : Finset (PG3Pt p)} {S₂ : Finset (Fin m)},
      pack S₁ S₂ ∈ rankFlats M k ↔
        (M₁.IsFlat (S₁ : Set (PG3Pt p)) ∧ M₂.IsFlat (S₂ : Set (Fin m))) ∧
        M₁.eRk (S₁ : Set (PG3Pt p)) + M₂.eRk (S₂ : Set (Fin m)) = k := by
    intro k S₁ S₂
    simp only [rankFlats, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mapEquiv_isFlat_iff Msum hEsum e, mapEquiv_eRk Msum hEsum e]
    have hmap_back : (pack S₁ S₂).map e.symm.toEmbedding = pairToSumFinset S₁ S₂ := by
      ext x
      simp [pack]
    have himg_back : e.symm '' ((pack S₁ S₂ : Finset (Fin n)) : Set (Fin n)) =
        ((pairToSumFinset S₁ S₂ : Finset (PG3Pt p ⊕ Fin m)) : Set (PG3Pt p ⊕ Fin m)) := by
      ext x
      simp [pack]
    rw [hmap_back, himg_back, sum_isFlat_iff M₁ M₂ hE₁ hE₂, sum_eRk M₁ M₂ hE₁ hE₂,
      preimage_inl_pairToSumFinset, preimage_inr_pairToSumFinset]
  have hdecomp : ∀ F : Finset (Fin n), ∃ S₁ S₂,
      F = pack S₁ S₂ := by
    intro F
    set S := F.map e.symm.toEmbedding
    set S₁ := setToFinset (Sum.inl ⁻¹' (S : Set (PG3Pt p ⊕ Fin m)))
    set S₂ := setToFinset (Sum.inr ⁻¹' (S : Set (PG3Pt p ⊕ Fin m)))
    refine ⟨S₁, S₂, ?_⟩
    have hS : S = pairToSumFinset S₁ S₂ := sumFinset_eq_pairToSumFinset S
    ext x
    simp only [pack, ← hS, S, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      have : y = x := by simpa using hxy
      rwa [← this]
  -- 3. Plane lower bound: every plane has size ≥ p + 2
  have hPlane_ge : ∀ P ∈ rankFlats M 3, p + 2 ≤ P.card := by
    intro P hP
    obtain ⟨S₁, S₂, rfl⟩ := hdecomp P
    rw [hpack_mem_rankFlats] at hP
    rcases hP with ⟨⟨hF₁, hF₂⟩, hrk⟩
    rw [hpack_card]
    obtain ⟨r₁, hr₁⟩ := exists_eRk_eq_nat M₁ (S₁ : Set (PG3Pt p))
    have hr₂_eq : M₂.eRk (S₂ : Set (Fin m)) = ((min 2 S₂.card : ℕ) : ℕ∞) := unif2_eRk m S₂
    set r₂ := min 2 S₂.card
    have hsum3 : r₁ + r₂ = 3 := by
      have h1 : ((r₁ + r₂ : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, ← hr₁, ← hr₂_eq]
        exact hrk
      exact Nat.cast_injective h1
    have hr₂_le : r₂ ≤ 2 := Nat.min_le_left 2 S₂.card
    have hcases : (r₁ = 3 ∧ r₂ = 0) ∨ (r₁ = 2 ∧ r₂ = 1) ∨ (r₁ = 1 ∧ r₂ = 2) := by omega
    rcases hcases with ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩ | ⟨rfl, hr2⟩
    · have hS1_ge : p + 2 ≤ S₁.card := pg3_rank3_flat_card_ge hF₁ hr₁
      omega
    · have hS1_eq : S₁.card = p + 1 := pg3_rank2_flat_card hF₁ hr₁
      have hS2_ge : 1 ≤ S₂.card := by omega
      omega
    · have hS1_eq : ∃ x, S₁ = {x} := (pg3_rank1_flat_iff S₁).mp ⟨hF₁, hr₁⟩
      obtain ⟨x, rfl⟩ := hS1_eq
      have hS2_eq : S₂ = Finset.univ := (unif2_rank2_flat_iff hm2 S₂).mp
        ⟨hF₂, by rw [hr₂_eq, hr2]; rfl⟩
      rw [hS2_eq, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
      omega
  have hAvgPlane : ((p : ℝ) + 2) ≤ avgPlaneSize M := by
    have h3le : ((3 : ℕ) : ℕ∞) ≤ M.eRank := by rw [hRank]; decide
    have hne : (rankFlats M 3).Nonempty := rankFlats_nonempty_of_le_eRank M h3le
    have hpos : (0 : ℝ) < ((rankFlats M 3).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    rw [avgPlaneSize, le_div_iff₀ hpos]
    calc
      ((p : ℝ) + 2) * ((rankFlats M 3).card : ℝ)
          = ∑ _P ∈ rankFlats M 3, ((p : ℝ) + 2)
            := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ P ∈ rankFlats M 3, (P.card : ℝ) := by
          refine Finset.sum_le_sum fun P hP => ?_
          have h := hPlane_ge P hP
          exact_mod_cast h
  have hAvgLine : avgLineLength M ≤ 3 :=
    avgLineLength_sum_le_three p hm2 e M hpack_card hpack_mem_rankFlats hdecomp (by
      change L₀ * p ≤ L₀ * p + p + 1
      omega)
  exact ⟨n, M, hSimple, hRank, hAvgLine, hAvgPlane⟩

end Disproof

/-- Bounded average line-length does not force bounded average plane-size. -/
theorem not_conjecture_two_six : ¬ ConjectureTwoSix := by
  intro hconj
  obtain ⟨α₃, hα₃⟩ := hconj 3
  obtain ⟨K, hK⟩ := exists_nat_gt α₃
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 2 K)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨n, M, hSimple, hRank, hLine, hPlane⟩ := counterexample_for_prime p
  have hle : avgPlaneSize M ≤ α₃ := hα₃ n M hSimple hRank.ge hLine
  have hp_gt : (K : ℝ) ≤ (p : ℝ) := by
    have : K ≤ p := le_trans (le_max_right _ _) hp_ge
    exact_mod_cast this
  linarith

end CampbellGeelenKroeker2310
