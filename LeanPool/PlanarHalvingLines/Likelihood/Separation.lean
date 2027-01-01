/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Likelihood.Ratio

/-! # Separation exceptions and the chain rule -/

@[expose] public section

namespace Halving.Likelihood

open Finset

variable {Ω : Type*} [Fintype Ω]

section Separation

/--
The existence condition `∃ m, α ≤ cavg μ gF (ind (cand m)) ω ∧ ∃ j ≤ N, cavg μ (g j) (ind
(cand m)) ω < ω₀`.
-/
def SepExc {γ δ : Type*} (μ : Ω → ℝ) (g : ℕ → Ω → γ) (gF : Ω → δ) (N M : ℕ)
    (cand : Fin M → Ω → Prop) (α ω₀ : ℝ) (ω : Ω) : Prop :=
  ∃ m, α ≤ cavg μ gF (ind (cand m)) ω ∧ ∃ j ≤ N, cavg μ (g j) (ind (cand m)) ω < ω₀

theorem mass_sepExc_le {γ δ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (g : ℕ → Ω → γ)
    (hnest : ∀ j, Meas (g (j + 1)) (g j)) (gF : Ω → δ) (N : ℕ) (hF : ∀ j ≤ N, Meas gF (g j))
    (M : ℕ) (cand : Fin M → Ω → Prop) {α ω₀ : ℝ} (hα : 0 < α) (hω₀ : 0 ≤ ω₀) :
    mass μ (SepExc μ g gF N M cand α ω₀) ≤ M * (ω₀ / α) * mass μ (fun _ => True) := by
  have hpt : ∀ ω, ind (SepExc μ g gF N M cand α ω₀) ω ≤ ∑ m : Fin M,
      ind (fun ω => α ≤ cavg μ gF (ind (cand m)) ω ∧
        ∃ j ≤ N, cavg μ (g j) (ind (cand m)) ω < ω₀) ω := by
    intro ω
    by_cases h : SepExc μ g gF N M cand α ω₀ ω
    · obtain ⟨m, hm⟩ := h
      calc ind (SepExc μ g gF N M cand α ω₀) ω ≤ 1 := ind_le_one _ _
        _ = ind (fun ω => α ≤ cavg μ gF (ind (cand m)) ω ∧
              ∃ j ≤ N, cavg μ (g j) (ind (cand m)) ω < ω₀) ω := (ind_pos hm).symm
        _ ≤ _ := Finset.single_le_sum (f := fun m => ind (fun ω => α ≤ cavg μ gF (ind (cand m)) ω ∧
              ∃ j ≤ N, cavg μ (g j) (ind (cand m)) ω < ω₀) ω)
              (fun m _ => ind_nonneg _ _) (Finset.mem_univ m)
    · rw [ind_neg h]
      exact Finset.sum_nonneg fun m _ => ind_nonneg _ _
  calc mass μ (SepExc μ g gF N M cand α ω₀)
      ≤ ex μ (fun ω => ∑ m : Fin M, ind (fun ω => α ≤ cavg μ gF (ind (cand m)) ω ∧
          ∃ j ≤ N, cavg μ (g j) (ind (cand m)) ω < ω₀) ω) := ex_mono hμ hpt
    _ = ∑ m : Fin M, mass μ (fun ω => α ≤ cavg μ gF (ind (cand m)) ω ∧
          ∃ j ≤ N, cavg μ (g j) (ind (cand m)) ω < ω₀) := ex_sum _ _ _
    _ ≤ ∑ _m : Fin M, ω₀ / α * mass μ (fun _ => True) :=
        Finset.sum_le_sum fun m _ =>
          mass_low_le hμ (ind_nonneg (cand m)) g hnest gF N hF hα hω₀
    _ = M * (ω₀ / α) * mass μ (fun _ => True) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Separation

section Chain

theorem pv_step {ρ κ : Type*} {μ : Ω → ℝ} (P : Ω → ρ) (S : ℕ → Ω → κ)
    (hS : ∀ t, Meas (S (t + 1)) (S t)) {t t' : ℕ} (htt' : t ≤ t') (ω : Ω) :
    pv μ (fun x => (P x, S t x)) (S t') (S t' ω) ω =
      amass μ (fun x => (P x, S t' x)) ω / amass μ (fun x => (P x, S t x)) ω := by
  unfold pv cavg
  congr 1
  unfold amass mass
  apply ex_congr
  intro x
  by_cases h1 : P x = P ω
  · by_cases h2 : S t' x = S t' ω
    · have h3 : S t x = S t ω := meas_nest hS htt' x ω h2
      rw [ind_pos (E := fun y => (P y, S t y) = (P ω, S t ω)) (by simp [h1, h3]),
        ind_pos (E := fun x => S t' x = S t' ω) h2,
        ind_pos (E := fun y => (P y, S t' y) = (P ω, S t' ω)) (by simp [h1, h2]), one_mul]
    · rw [ind_neg (E := fun x => S t' x = S t' ω) h2,
        ind_neg (E := fun y => (P y, S t' y) = (P ω, S t' ω)) (by simp [h2]), mul_zero]
  · rw [ind_neg (E := fun y => (P y, S t y) = (P ω, S t ω)) (by simp [h1]),
      ind_neg (E := fun y => (P y, S t' y) = (P ω, S t' ω)) (by simp [h1]), zero_mul]

theorem chain_prod {ρ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (P : Ω → ρ)
    (S : ℕ → Ω → κ) (hS : ∀ t, Meas (S (t + 1)) (S t)) {ω : Ω} (hω : 0 < μ ω) (k : ℕ) :
    ∀ n : ℕ, pv μ (fun x => (P x, S k x)) (S (k+n)) (S (k+n) ω) ω =
      ∏ t ∈ range n, pv μ (fun x => (P x, S (k+t) x)) (S (k+t+1)) (S (k+t+1) ω) ω := by
  have hA : ∀ t, 0 < amass μ (fun x => (P x, S t x)) ω := fun t => amass_pos hμ _ hω
  intro n
  induction n with
  | zero =>
      rw [Nat.add_zero, Finset.prod_range_zero, pv_step P S hS (le_refl k) ω]
      exact div_self (hA _).ne'
  | succ n ih =>
      rw [show k + (n + 1) = k + n + 1 from rfl, Finset.prod_range_succ, ← ih,
        pv_step P S hS (Nat.le_add_right k n) ω,
        pv_step P S hS (Nat.le_add_right (k+n) 1) ω,
        pv_step P S hS (show k ≤ k + n + 1 by omega) ω]
      field_simp [(hA (k+n)).ne', (hA k).ne']

theorem info_chain {ρ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (P : Ω → ρ)
    (S : ℕ → Ω → κ) (hS : ∀ t, Meas (S (t + 1)) (S t)) {ω : Ω} (hω : 0 < μ ω) (k n : ℕ) :
    -Real.logb 2 (pv μ (fun x => (P x, S k x)) (S (k+n)) (S (k+n) ω) ω) =
      ∑ t ∈ range n,
        -Real.logb 2 (pv μ (fun x => (P x, S (k+t) x)) (S (k+t+1)) (S (k+t+1) ω) ω) := by
  rw [chain_prod hμ P S hS hω k n, Real.logb_prod, Finset.sum_neg_distrib]
  intro t _
  exact (pv_own_pos hμ _ (S (k+t+1)) hω).ne'

theorem pv_le_of_sep {β κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (G : Ω → β) (s : Ω → κ)
    {V₁ V₂ : Ω → Prop} {h₁ h₂ : κ} (hne : h₁ ≠ h₂) (hV₁ : ∀ x, V₁ x → s x = h₁)
    (hV₂ : ∀ x, V₂ x → s x = h₂) {α : ℝ} (ω : Ω) (hα₁ : α ≤ cavg μ G (ind V₁) ω)
    (hα₂ : α ≤ cavg μ G (ind V₂) ω) : pv μ G s (s ω) ω ≤ 1 - α := by
  have one_side : ∀ (V : Ω → Prop) (h : κ), (∀ x, V x → s x = h) → s ω ≠ h →
      α ≤ cavg μ G (ind V) ω → pv μ G s (s ω) ω ≤ 1 - α := by
    intro V h hV hsω hα
    have hsum : cavg μ G (fun x => ind (fun x => s x = s ω) x + ind V x) ω ≤ 1 := by
      apply cavg_le hμ zero_le_one _ G ω
      intro x
      by_cases hx : V x
      · have : ¬ s x = s ω := fun e => hsω (e ▸ hV x hx)
        rw [ind_neg (E := fun x => s x = s ω) this, ind_pos hx]; norm_num
      · rw [ind_neg hx, add_zero]; exact ind_le_one _ _
    rw [cavg_add] at hsum
    unfold pv
    linarith
  by_cases h : s ω = h₁
  · exact one_side V₂ h₂ hV₂ (fun e => hne (h.symm.trans e)) hα₂
  · exact one_side V₁ h₁ hV₁ h hα₁

theorem info_chain_ge {ρ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (P : Ω → ρ)
    (S : ℕ → Ω → κ) (hS : ∀ t, Meas (S (t + 1)) (S t)) {ω : Ω} (hω : 0 < μ ω) {k i : ℕ}
    (hki : k ≤ i) (goods : Finset ℕ) {α : ℝ}
    (hsep : ∀ t ∈ goods, k ≤ t → t < i →
      pv μ (fun x => (P x, S t x)) (S (t + 1)) (S (t + 1) ω) ω ≤ 1 - α) :
    -Real.logb 2 (1 - α) * ((Ico k i ∩ goods).card : ℝ) ≤
      -Real.logb 2 (pv μ (fun x => (P x, S k x)) (S i) (S i ω) ω) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = k + n := ⟨i - k, (Nat.add_sub_cancel' hki).symm⟩
  set φ : ℕ → ℝ := fun t => -Real.logb 2 (pv μ (fun x => (P x, S t x)) (S (t+1)) (S (t+1) ω) ω)
    with hφ
  have hφ_nn : ∀ t, 0 ≤ φ t := by
    intro t
    simp only [hφ, neg_nonneg]
    exact Real.logb_nonpos (by norm_num) (pv_nonneg hμ _ _ _ _) (pv_le_one hμ _ _ _ _)
  have hφ_good : ∀ t ∈ Ico k (k+n) ∩ goods, -Real.logb 2 (1 - α) ≤ φ t := by
    intro t ht
    rw [Finset.mem_inter, Finset.mem_Ico] at ht
    simp only [hφ, neg_le_neg_iff]
    exact Real.logb_le_logb_of_le (by norm_num) (pv_own_pos hμ _ (S (t+1)) hω)
      (hsep t ht.2 ht.1.1 ht.1.2)
  have hsum : -Real.logb 2 (pv μ (fun x => (P x, S k x)) (S (k+n)) (S (k+n) ω) ω) =
      ∑ t ∈ Ico k (k+n), φ t := by
    rw [info_chain hμ P S hS hω k n, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [hsum]
  calc -Real.logb 2 (1 - α) * ((Ico k (k+n) ∩ goods).card : ℝ)
      = ∑ _t ∈ Ico k (k+n) ∩ goods, -Real.logb 2 (1 - α) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ Ico k (k+n) ∩ goods, φ t := Finset.sum_le_sum hφ_good
    _ ≤ ∑ t ∈ Ico k (k+n), φ t :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          (fun t _ _ => hφ_nn t)

end Chain

section Eq7_14

theorem eq7_14 {γ ρ κ : Type*} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (P : Ω → ρ) (S : ℕ → Ω → κ)
    (hS : ∀ t, Meas (S (t + 1)) (S t)) (g : ℕ → Ω → γ) (N B k i : ℕ) (hki : k ≤ i)
    {ω : Ω} (hω : 0 < μ ω)
    (hne : ¬ RatioExc μ (S i) g (fun x => (P x, S k x)) N (10 * Real.logb 2 B) ω)
    {j : ℕ} (hj : j ≤ N) (goods : Finset ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hsep : ∀ t ∈ goods, k ≤ t → t < i →
      pv μ (fun x => (P x, S t x)) (S (t + 1)) (S (t + 1) ω) ω ≤ 1 - α)
    (hfirst : ∀ t ∈ goods, i - B ≤ t → t < i → k ≤ t)
    {fi fiB C₁₂ : ℝ}
    (h39 : (B : ℝ) - Real.logb 2 C₁₂ - Real.logb 2 (pv μ (g j) (S i) (S i ω) ω) ≤ fi - fiB) :
    (B:ℝ) - Real.logb 2 C₁₂ - 10 * Real.logb 2 B +
        -Real.logb 2 (1 - α) * ((Ico (i - B) i ∩ goods).card : ℝ) ≤ fi - fiB := by
  have h46 := info_of_not_ratioExc hμ (S i) g (fun x => (P x, S k x)) N
    (10 * Real.logb 2 B) hω hne hj
  have hch := info_chain_ge hμ P S hS hω hki goods hsep
  have hc : 0 ≤ -Real.logb 2 (1 - α) := by
    rw [neg_nonneg]; exact Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
  have hcard : ((Ico (i - B) i ∩ goods).card : ℝ) ≤ ((Ico k i ∩ goods).card : ℝ) := by
    norm_cast
    apply Finset.card_le_card
    intro t ht
    rw [Finset.mem_inter, Finset.mem_Ico] at ht ⊢
    exact ⟨⟨hfirst t ht.2 ht.1.1 ht.1.2, ht.1.2⟩, ht.2⟩
  have := mul_le_mul_of_nonneg_left hcard hc
  linarith

theorem eq7_14_noBalanced (B i : ℕ) (hB : 1 ≤ B) (goods : Finset ℕ)
    (hnone : Ico (i - B) i ∩ goods = ∅) (α : ℝ) {fi fiB C₁₂ : ℝ}
    (h39 : (B : ℝ) - Real.logb 2 C₁₂ ≤ fi - fiB) :
    (B:ℝ) - Real.logb 2 C₁₂ - 10 * Real.logb 2 B +
        -Real.logb 2 (1 - α) * ((Ico (i - B) i ∩ goods).card : ℝ) ≤ fi - fiB := by
  rw [hnone, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
  have := tenLog_nonneg B hB
  linarith

end Eq7_14

end Halving.Likelihood
