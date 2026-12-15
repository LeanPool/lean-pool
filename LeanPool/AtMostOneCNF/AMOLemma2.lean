/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.AtMostOneCNF.Defs

/-! # Removing clauses with positive input literals -/

@[expose] public section

namespace KPS2603

private def majBool (b₁ b₂ b₃ : Bool) : Bool :=
  (b₁ && b₂) || (b₁ && b₃) || (b₂ && b₃)

private def maj3 {α : Type*} (f₁ f₂ f₃ : α → Bool) : α → Bool :=
  fun v ↦ majBool (f₁ v) (f₂ v) (f₃ v)

private lemma majBool_eq₁₂ {b₁ b₂ b₃ v : Bool} (h₁ : b₁ = v) (h₂ : b₂ = v) :
    majBool b₁ b₂ b₃ = v := by
  rw [h₁, h₂]
  cases v <;> cases b₃ <;> rfl

private lemma majBool_eq₁₃ {b₁ b₂ b₃ v : Bool} (h₁ : b₁ = v) (h₃ : b₃ = v) :
    majBool b₁ b₂ b₃ = v := by
  rw [h₁, h₃]
  cases v <;> cases b₂ <;> rfl

private lemma majBool_eq₂₃ {b₁ b₂ b₃ v : Bool} (h₂ : b₂ = v) (h₃ : b₃ = v) :
    majBool b₁ b₂ b₃ = v := by
  rw [h₂, h₃]
  cases v <;> cases b₁ <;> rfl

private lemma clause_maj3 {n m : ℕ} {C : Clause n m} (hC : C.card ≤ 2)
    {a₁ a₂ a₃ : Var n m → Bool}
    (h₁ : ∃ l ∈ C, a₁ l.1 = l.2)
    (h₂ : ∃ l ∈ C, a₂ l.1 = l.2)
    (h₃ : ∃ l ∈ C, a₃ l.1 = l.2) :
    ∃ l ∈ C, maj3 a₁ a₂ a₃ l.1 = l.2 := by
  obtain ⟨l₁, hl₁, hv₁⟩ := h₁
  obtain ⟨l₂, hl₂, hv₂⟩ := h₂
  obtain ⟨l₃, hl₃, hv₃⟩ := h₃
  by_cases h12 : l₁ = l₂
  · subst h12
    exact ⟨l₁, hl₁, majBool_eq₁₂ hv₁ hv₂⟩
  · by_cases h13 : l₁ = l₃
    · subst h13
      exact ⟨l₁, hl₁, majBool_eq₁₃ hv₁ hv₃⟩
    · by_cases h23 : l₂ = l₃
      · subst h23
        exact ⟨l₂, hl₂, majBool_eq₂₃ hv₂ hv₃⟩
      · exfalso
        have hsub : ({l₁, l₂, l₃} : Clause n m) ⊆ C := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({l₁, l₂, l₃} : Clause n m).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h23]
          · simp [h12, h13]
        have hle := Finset.card_le_card hsub
        omega

/-- The positive-input reduction used by Le, also proved by Kučera, Savický and Vorel
(arXiv:1704.08934v3, Lemma 6.5): deleting all clauses with positive input literals preserves the
pairwise at-most-one property of satisfying extensions on `S`. -/
theorem pos_two {n m : ℕ} (φ : Formula n m) (S : Finset (Fin n)) (h2 : IsTwoCNF φ)
    (hone : ∀ j ∈ S, ∃ σ : Fin m → Bool, Satisfies (Sum.elim (fun i => decide (i = j)) σ) φ)
    (htwo : ∀ (τ : Fin n → Bool) (σ : Fin m → Bool), (∀ i, i ∉ S → τ i = false) →
        Satisfies (Sum.elim τ σ) φ → ∀ i j, τ i = true → τ j = true → i = j) :
    ∀ (τ : Fin n → Bool) (σ : Fin m → Bool), (∀ i, i ∉ S → τ i = false) →
      Satisfies (Sum.elim τ σ)
        (φ.filter (fun C => ∀ i : Fin n, ((Sum.inl i, true) : Lit n m) ∉ C)) →
      ∀ i j, τ i = true → τ j = true → i = j := by
  intro τ σ hsupp hsat i j hi hj
  by_contra hij
  have hiS : i ∈ S := by
    by_contra h
    rw [hsupp i h] at hi
    cases hi
  have hjS : j ∈ S := by
    by_contra h
    rw [hsupp j h] at hj
    cases hj
  obtain ⟨σ_i, hσ_i⟩ := hone i hiS
  obtain ⟨σ_j, hσ_j⟩ := hone j hjS
  let τ' : Fin n → Bool := fun k ↦ decide (k = i ∨ k = j)
  let τ_i : Fin n → Bool := fun k ↦ decide (k = i)
  let τ_j : Fin n → Bool := fun k ↦ decide (k = j)
  let φ_neg : Formula n m := φ.filter (fun C => ∀ k : Fin n, ((Sum.inl k, true) : Lit n m) ∉ C)
  have hsat' : Satisfies (Sum.elim τ' σ) φ_neg := by
    intro C hC
    obtain ⟨⟨v, b⟩, hlC, hval⟩ := hsat C hC
    refine ⟨(v, b), hlC, ?_⟩
    cases v with
    | inl k =>
      have hno_pos : ((Sum.inl k, true) : Lit n m) ∉ C := (Finset.mem_filter.mp hC).2 k
      cases b with
      | false =>
        simp only [Sum.elim_inl] at hval ⊢
        have hki : k ≠ i := fun h ↦ by subst h; rw [hi] at hval; cases hval
        have hkj : k ≠ j := fun h ↦ by subst h; rw [hj] at hval; cases hval
        simp [τ', hki, hkj]
      | true => exact absurd hlC hno_pos
    | inr y => exact hval
  let σ_μ : Fin m → Bool := maj3 σ σ_i σ_j
  have hmaj_eq : Sum.elim τ' σ_μ =
      maj3 (Sum.elim τ' σ) (Sum.elim τ_i σ_i) (Sum.elim τ_j σ_j) := by
    funext v
    cases v with
    | inl k =>
      simp only [Sum.elim_inl, maj3]
      by_cases hki : k = i
      · subst hki
        have : τ' k = true := by simp [τ']
        have : τ_i k = true := by simp [τ_i]
        rw [‹τ' k = true›, ‹τ_i k = true›]
        exact (majBool_eq₁₂ rfl rfl).symm
      · by_cases hkj : k = j
        · subst hkj
          have : τ' k = true := by simp [τ']
          have : τ_j k = true := by simp [τ_j]
          rw [‹τ' k = true›, ‹τ_j k = true›]
          exact (majBool_eq₁₃ rfl rfl).symm
        · simp [τ', τ_i, τ_j, hki, hkj, majBool]
    | inr y => rfl
  have hsat_μ : Satisfies (Sum.elim τ' σ_μ) φ := by
    rw [hmaj_eq]
    intro C hC
    by_cases hC_neg : ∀ k : Fin n, ((Sum.inl k, true) : Lit n m) ∉ C
    · exact clause_maj3 (h2 C hC)
        (hsat' C (Finset.mem_filter.mpr ⟨hC, hC_neg⟩)) (hσ_i C hC) (hσ_j C hC)
    · have hex_pos : ∃ k : Fin n, ((Sum.inl k, true) : Lit n m) ∈ C := by
        by_contra hnone
        exact hC_neg fun k hk ↦ hnone ⟨k, hk⟩
      obtain ⟨k, hkC⟩ := hex_pos
      by_cases hkij : k = i ∨ k = j
      · refine ⟨(Sum.inl k, true), hkC, ?_⟩
        rw [← hmaj_eq]
        simp [τ', hkij]
      · have hki : k ≠ i := fun h ↦ hkij (Or.inl h)
        have hkj : k ≠ j := fun h ↦ hkij (Or.inr h)
        obtain ⟨l₁, hl₁, hv₁⟩ := hσ_i C hC
        obtain ⟨l₂, hl₂, hv₂⟩ := hσ_j C hC
        have hl₁_ne : l₁ ≠ (Sum.inl k, true) := by
          rintro rfl
          simp [hki] at hv₁
        have hl₂_ne : l₂ ≠ (Sum.inl k, true) := by
          rintro rfl
          simp [hkj] at hv₂
        have her_card : (C.erase (Sum.inl k, true)).card ≤ 1 := by
          have hle2 := h2 C hC
          have her := Finset.card_erase_of_mem hkC
          omega
        have hl₁_er : l₁ ∈ C.erase (Sum.inl k, true) := Finset.mem_erase.mpr ⟨hl₁_ne, hl₁⟩
        have hl₂_er : l₂ ∈ C.erase (Sum.inl k, true) := Finset.mem_erase.mpr ⟨hl₂_ne, hl₂⟩
        have hl_eq : l₁ = l₂ := Finset.card_le_one.mp her_card l₁ hl₁_er l₂ hl₂_er
        subst hl_eq
        exact ⟨l₁, hl₁, majBool_eq₂₃ hv₁ hv₂⟩
  have hsupp' : ∀ k : Fin n, k ∉ S → τ' k = false := by
    intro k hk
    have hki : k ≠ i := fun h ↦ hk (h ▸ hiS)
    have hkj : k ≠ j := fun h ↦ hk (h ▸ hjS)
    simp [τ', hki, hkj]
  exact hij (htwo τ' σ_μ hsupp' hsat_μ i j (by simp [τ']) (by simp [τ']))

end KPS2603

end
