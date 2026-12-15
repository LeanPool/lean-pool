/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.AtMostOneCNF.Defs

/-! # Reducing on an auxiliary literal with few opposite occurrences -/

@[expose] public section

namespace KPS2603

private lemma eval_update_eq_of_not_inr {n m : ℕ} (τ : Fin n → Bool) (σ : Fin m → Bool)
    (y : Fin m) (v : Bool) {l : Lit n m}
    (hl : ∀ pol : Bool, l ≠ (Sum.inr y, pol)) :
    Sum.elim τ (Function.update σ y v) l.1 = Sum.elim τ σ l.1 := by
  rcases l with ⟨w, pol⟩
  cases w with
  | inl i => rfl
  | inr z =>
    simp only [Sum.elim_inr]
    have hzy : z ≠ y := fun h ↦ hl pol (by rw [h])
    exact Function.update_of_ne hzy v σ

/-- The clause-occurrence condition used in Step 1 of Le's proof: if an auxiliary literal `(Sum.inr y, b)` occurs in a 2-CNF `φ`
and its
negation `(Sum.inr y, !b)` occurs in at most one clause of `φ`, there is a strictly smaller 2-CNF
`φ'` equisatisfiable with `φ` for every input assignment `τ`. -/
theorem few_neg_smaller {n m : ℕ} (φ : Formula n m) (h2 : IsTwoCNF φ) (y : Fin m) (b : Bool)
    (hocc : ∃ C ∈ φ, ((Sum.inr y, b) : Lit n m) ∈ C)
    (hN : (φ.filter (fun C => ((Sum.inr y, !b) : Lit n m) ∈ C)).card ≤ 1) :
    ∃ φ' : Formula n m, IsTwoCNF φ' ∧ φ'.card < φ.card ∧
      (∀ (τ : Fin n → Bool) (σ : Fin m → Bool), Satisfies (Sum.elim τ σ) φ →
          ∃ σ' : Fin m → Bool, Satisfies (Sum.elim τ σ') φ') ∧
      (∀ (τ : Fin n → Bool) (σ : Fin m → Bool), Satisfies (Sum.elim τ σ) φ' →
          ∃ σ' : Fin m → Bool, Satisfies (Sum.elim τ σ') φ) := by
  let lp : Lit n m := (Sum.inr y, b)
  let ln : Lit n m := (Sum.inr y, !b)
  by_cases htaut : ∃ C₀ ∈ φ, lp ∈ C₀ ∧ ln ∈ C₀
  · obtain ⟨C₀, hC₀, hlp₀, hln₀⟩ := htaut
    refine ⟨φ.erase C₀, ?_, Finset.card_erase_lt_of_mem hC₀, ?_, ?_⟩
    · intro C hC
      exact h2 C (Finset.mem_of_mem_erase hC)
    · intro τ σ hsat
      exact ⟨σ, fun C hC ↦ hsat C (Finset.mem_of_mem_erase hC)⟩
    · intro τ σ hsat
      refine ⟨σ, fun C hC ↦ ?_⟩
      by_cases hCC₀ : C = C₀
      · subst hCC₀
        by_cases hσy : σ y = b
        · exact ⟨lp, hlp₀, hσy⟩
        · refine ⟨ln, hln₀, ?_⟩
          cases h1 : σ y <;> cases b <;> simp_all [ln]
      · exact hsat C (Finset.mem_erase.mpr ⟨hCC₀, hC⟩)
  · have htaut' : ∀ C ∈ φ, lp ∈ C → ln ∉ C :=
      fun C hC hlp hln ↦ htaut ⟨C, hC, hlp, hln⟩
    set N : Formula n m := φ.filter (fun C => ln ∈ C)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with hN0 | hN1
    · have hN_empty : N = ∅ := Finset.card_eq_zero.mp hN0
      have hno_ln : ∀ C ∈ φ, ln ∉ C := by
        intro C hC hln
        have hmem : C ∈ N := Finset.mem_filter.mpr ⟨hC, hln⟩
        rw [hN_empty] at hmem
        exact Finset.notMem_empty C hmem
      let φ' : Formula n m := φ.filter (fun C ↦ lp ∉ C)
      obtain ⟨C₁, hC₁, hlp₁⟩ := hocc
      have hcard_lt : φ'.card < φ.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
        have hmem : C₁ ∈ φ' := heq ▸ hC₁
        exact (Finset.mem_filter.mp hmem).2 hlp₁
      refine ⟨φ', ?_, hcard_lt, ?_, ?_⟩
      · intro C hC
        exact h2 C (Finset.mem_of_mem_filter C hC)
      · intro τ σ hsat
        exact ⟨σ, fun C hC ↦ hsat C (Finset.mem_of_mem_filter C hC)⟩
      · intro τ σ hsat
        refine ⟨Function.update σ y b, fun C hC ↦ ?_⟩
        by_cases hlpC : lp ∈ C
        · exact ⟨lp, hlpC, by simp [lp]⟩
        · obtain ⟨l, hlC, hval⟩ := hsat C (Finset.mem_filter.mpr ⟨hC, hlpC⟩)
          refine ⟨l, hlC, ?_⟩
          rw [eval_update_eq_of_not_inr τ σ y b]
          · exact hval
          · intro pol hlep
            subst hlep
            cases pol <;> cases b <;> simp_all [lp, ln]
    · obtain ⟨C₀, hN_eq⟩ := Finset.card_eq_one.mp hN1
      have hC₀_in_N : C₀ ∈ N := by rw [hN_eq]; exact Finset.mem_singleton_self C₀
      have hC₀_mem : C₀ ∈ φ := (Finset.mem_filter.mp hC₀_in_N).1
      have hln_C₀ : ln ∈ C₀ := (Finset.mem_filter.mp hC₀_in_N).2
      have hlp_not_C₀ : lp ∉ C₀ := fun hlp ↦ htaut' C₀ hC₀_mem hlp hln_C₀
      have hno_ln_other : ∀ C ∈ φ.erase C₀, ln ∉ C := by
        intro C hC hln
        have hmem : C ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hC, hln⟩
        rw [hN_eq, Finset.mem_singleton] at hmem
        exact (Finset.mem_erase.mp hC).1 hmem
      let rest : Clause n m := C₀.erase ln
      have hrest_card : rest.card ≤ 1 := by
        dsimp only [rest]
        rw [Finset.card_erase_of_mem hln_C₀]
        have hle2 := h2 C₀ hC₀_mem
        omega
      have hrest_no_y : ∀ l ∈ rest, ∀ pol : Bool, l ≠ (Sum.inr y, pol) := by
        intro l hl pol heq
        subst heq
        have hne : ((Sum.inr y, pol) : Lit n m) ≠ ln := (Finset.mem_erase.mp hl).1
        have hin : ((Sum.inr y, pol) : Lit n m) ∈ C₀ := (Finset.mem_erase.mp hl).2
        cases pol <;> cases b <;> simp_all [lp, ln]
      let substClause : Clause n m → Clause n m :=
        fun C ↦ if lp ∈ C then (C.erase lp) ∪ rest else C
      let φ' : Formula n m := (φ.erase C₀).image substClause
      have hφ'_no_y : ∀ C' ∈ φ', ∀ l ∈ C', ∀ pol : Bool, l ≠ (Sum.inr y, pol) := by
        intro C' hC' l hl pol heq
        obtain ⟨C, hC_er, rfl⟩ := Finset.mem_image.mp hC'
        have hln_not : ln ∉ C := hno_ln_other C hC_er
        dsimp only [substClause] at hl
        split_ifs at hl with hlpC
        · rcases Finset.mem_union.mp hl with hl_er | hl_rest
          · subst heq
            have hne_lp : ((Sum.inr y, pol) : Lit n m) ≠ lp := (Finset.mem_erase.mp hl_er).1
            have hin_C : ((Sum.inr y, pol) : Lit n m) ∈ C := (Finset.mem_erase.mp hl_er).2
            cases pol <;> cases b <;> simp_all [lp, ln]
          · exact hrest_no_y l hl_rest pol heq
        · subst heq
          cases pol <;> cases b <;> simp_all [lp, ln]
      refine ⟨φ', ?_, ?_, ?_, ?_⟩
      · intro C' hC'
        obtain ⟨C, hC_er, rfl⟩ := Finset.mem_image.mp hC'
        have hC : C ∈ φ := Finset.mem_of_mem_erase hC_er
        dsimp only [substClause]
        split_ifs with hlpC
        · have hc1 : (C.erase lp).card ≤ 1 := by
            have hle2 := h2 C hC
            have her := Finset.card_erase_of_mem hlpC
            omega
          have hcu := Finset.card_union_le (C.erase lp) rest
          omega
        · exact h2 C hC
      · calc φ'.card ≤ (φ.erase C₀).card := Finset.card_image_le
          _ < φ.card := Finset.card_erase_lt_of_mem hC₀_mem
      · intro τ σ hsat
        refine ⟨σ, fun C' hC' ↦ ?_⟩
        obtain ⟨C, hC_er, rfl⟩ := Finset.mem_image.mp hC'
        have hC : C ∈ φ := Finset.mem_of_mem_erase hC_er
        dsimp only [substClause]
        split_ifs with hlpC
        · by_cases hσy : σ y = b
          · obtain ⟨l, hl₀, hval₀⟩ := hsat C₀ hC₀_mem
            have hne_ln : l ≠ ln := by
              rintro rfl
              simp only [ln, Sum.elim_inr] at hval₀
              rw [hσy] at hval₀
              cases b <;> cases hval₀
            exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne_ln, hl₀⟩), hval₀⟩
          · obtain ⟨l, hlC, hvalC⟩ := hsat C hC
            have hne_lp : l ≠ lp := by
              rintro rfl
              exact hσy hvalC
            exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_lp, hlC⟩), hvalC⟩
        · exact hsat C hC
      · intro τ σ hsat
        let val : Bool := decide (∃ l ∈ rest, Sum.elim τ σ l.1 = l.2)
        let v : Bool := if val then b else !b
        refine ⟨Function.update σ y v, fun C hC ↦ ?_⟩
        by_cases hCC₀ : C = C₀
        · subst hCC₀
          by_cases hval : val = true
          · have hex : ∃ l ∈ rest, Sum.elim τ σ l.1 = l.2 := of_decide_eq_true hval
            obtain ⟨l, hl_rest, hlv⟩ := hex
            refine ⟨l, Finset.mem_of_mem_erase hl_rest, ?_⟩
            rw [eval_update_eq_of_not_inr τ σ y v (hrest_no_y l hl_rest)]
            exact hlv
          · have hv : v = !b := by simp [v, hval]
            refine ⟨ln, hln_C₀, ?_⟩
            simp [ln, hv]
        · have hC_er : C ∈ φ.erase C₀ := Finset.mem_erase.mpr ⟨hCC₀, hC⟩
          have hsub_mem : substClause C ∈ φ' := Finset.mem_image_of_mem substClause hC_er
          obtain ⟨l, hl_sub, hlv⟩ := hsat (substClause C) hsub_mem
          have hlv' : Sum.elim τ (Function.update σ y v) l.1 = l.2 := by
            rw [eval_update_eq_of_not_inr τ σ y v (hφ'_no_y (substClause C) hsub_mem l hl_sub)]
            exact hlv
          dsimp only [substClause] at hl_sub
          split_ifs at hl_sub with hlpC
          · rcases Finset.mem_union.mp hl_sub with hl_er | hl_rest
            · exact ⟨l, Finset.mem_of_mem_erase hl_er, hlv'⟩
            · have hval : val = true := decide_eq_true ⟨l, hl_rest, hlv⟩
              have hv : v = b := by simp [v, hval]
              refine ⟨lp, hlpC, ?_⟩
              simp [lp, hv]
          · exact ⟨l, hl_sub, hlv'⟩

end KPS2603

end
