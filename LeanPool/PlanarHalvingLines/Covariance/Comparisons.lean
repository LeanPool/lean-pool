/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Covariance.TestFunction

/-! # Entropy and coordinate comparisons for local covariance -/

@[expose] public section

namespace Halving.Covariance

open Finset

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}

theorem kl_nonneg' (hμ : ∀ ω, 0 ≤ μ ω) {α : Type*} (X : Ω → α) {E F : Set Ω} (hEF : E ⊆ F) :
    0 ≤ kl μ X E F := by
  by_cases hE : mass μ E = 0
  · unfold kl avg
    rw [hE, div_zero]
  · exact kl_nonneg hμ X hEF (lt_of_le_of_ne (mass_nonneg hμ E) (Ne.symm hE))

theorem abs_avg_sub_le_kl_of_near' (hμ : ∀ ω, 0 ≤ μ ω) {α : Type*} (X : Ω → α) {E F : Set Ω}
    (hEF : E ⊆ F) (hE : 0 < mass μ E) (Φ : Ω → ℝ) {M : ℝ} (hM : 0 < M)
    (hΦ : ∀ ω ∈ F, |Φ ω| ≤ M) {η : ℝ}
    (hη : ∀ ω ∈ F, ∀ ω' ∈ F, X ω = X ω' → |Φ ω - Φ ω'| ≤ η) :
    |avg μ E Φ - avg μ F Φ| ≤ 2 * M * √(kl μ X E F) + η := by
  have h := abs_avg_sub_le_kl_of_near hμ X hEF hE (fun ω => Φ ω * M⁻¹)
    (fun ω hω => by
      show |Φ ω * M⁻¹| ≤ 1
      rw [abs_mul, abs_inv, abs_of_pos hM, ← div_eq_mul_inv, div_le_one hM]
      exact hΦ ω hω)
    (η := η * M⁻¹) (fun ω hω ω' hω' hX => by
      show |Φ ω * M⁻¹ - Φ ω' * M⁻¹| ≤ η * M⁻¹
      rw [← sub_mul, abs_mul, abs_inv, abs_of_pos hM]
      exact mul_le_mul_of_nonneg_right (hη ω hω ω' hω' hX) (inv_nonneg.2 hM.le))
  rw [avg_mul_const, avg_mul_const, ← sub_mul, abs_mul, abs_inv, abs_of_pos hM] at h
  have h2 := mul_le_mul_of_nonneg_right h hM.le
  rw [mul_assoc, inv_mul_cancel₀ hM.ne', mul_one, add_mul, mul_assoc η, inv_mul_cancel₀ hM.ne',
    mul_one] at h2
  linarith

omit [Fintype Ω] in
theorem abs_z_sub_w_le {a b w z : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1)
    (hb : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) (hwz : ∀ ω, w ω = z ω - a ω * b ω) (ω : Ω) :
    |z ω - w ω| ≤ 1 := by
  rw [hwz ω, show z ω - (z ω - a ω * b ω) = a ω * b ω by ring,
    abs_of_nonneg (mul_nonneg (ha ω).1 (hb ω).1)]
  nlinarith [(ha ω).1, (ha ω).2, (hb ω).1, (hb ω).2]

theorem step_one (hμ : ∀ ω, 0 ≤ μ ω) {a w : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1)
    {ā κ R ρ χ w₀ b₁ : ℝ} (hā : 0 ≤ ā ∧ ā ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 < R)
    (hb₁ : 0 ≤ b₁ ∧ b₁ ≤ 1) {α γ' : Type*} {ah : Ω → α} {wh : Ω → γ'}
    (hah : ∀ ω ω', ah ω = ah ω' → |a ω - a ω'| ≤ ρ)
    (hwh : ∀ ω ω', wh ω = wh ω' → |w ω - w ω'| ≤ ρ)
    {E H : Set Ω} (hEH : E ⊆ H) (hE : 0 < mass μ E)
    (hkl : kl μ (fun ω => (ah ω, wh ω)) E H ≤ χ) :
    |avg μ H (fun ω => (a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁)) -
      avg μ E (fun ω => (a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁))| ≤
      2 * R * √χ + (R + 2) * ρ := by
  rw [abs_sub_comm]
  have h := abs_avg_sub_le_kl_of_near' hμ (fun ω => (ah ω, wh ω)) hEH hE
    (fun ω => (a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁)) hR
    (fun ω _ => by
      show |(a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁)| ≤ R
      rw [abs_mul]
      have h1 := abs_sub_le_one_of (ha ω) hā
      have h2 := phi_abs_le hκ0 hκ1 hR.le (w ω - w₀ + a ω * b₁)
      have h3 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      linarith)
    (η := (R + 2) * ρ)
    (fun ω _ ω' _ hX => by
      simp only [Prod.mk.injEq] at hX
      show |(a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁) -
        (a ω' - ā) * phi κ R (w ω' - w₀ + a ω' * b₁)| ≤ (R + 2) * ρ
      have h1 := abs_mul_phi_sub hκ0 hκ1 hR.le (a ω - ā) (a ω' - ā) (w ω - w₀ + a ω * b₁)
        (w ω' - w₀ + a ω' * b₁) (abs_sub_le_one_of (ha ω') hā)
      have h2 := hah ω ω' hX.1
      have h3 := hwh ω ω' hX.2
      have h4 : |w ω - w₀ + a ω * b₁ - (w ω' - w₀ + a ω' * b₁)| ≤ 2 * ρ := by
        rw [show w ω - w₀ + a ω * b₁ - (w ω' - w₀ + a ω' * b₁) =
          (w ω - w ω') + (a ω - a ω') * b₁ by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hb₁.1]
        have h5 := mul_le_mul h2 hb₁.2 hb₁.1 (by linarith [abs_nonneg (a ω - a ω')])
        linarith
      rw [show a ω - ā - (a ω' - ā) = a ω - a ω' by ring] at h1
      have h5 := mul_le_mul_of_nonneg_left h2 hR.le
      linarith)
  have h5 : √(kl μ (fun ω => (ah ω, wh ω)) E H) ≤ √χ := Real.sqrt_le_sqrt hkl
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * R)
  linarith

theorem step_vert (hμ : ∀ ω, 0 ≤ μ ω) {a b w z : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1)
    (hwz : ∀ ω, w ω = z ω - a ω * b ω) {ā κ R ρ w₀ b₁ bν : ℝ} (hā : 0 ≤ ā ∧ ā ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hρ0 : 0 ≤ ρ) {E : Set Ω} (hbE : ∀ ω ∈ E, |b ω - bν| ≤ ρ) :
    |avg μ E (fun ω => (a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁)) -
      avg μ E (fun ω => (a ω - ā) * phi κ R (z ω - w₀ + a ω * (b₁ - bν)))| ≤ ρ := by
  apply abs_avg_sub_avg_le hμ hρ0
  intro ω hω _
  show |(a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁) -
    (a ω - ā) * phi κ R (z ω - w₀ + a ω * (b₁ - bν))| ≤ ρ
  rw [← mul_sub, abs_mul]
  have h1 := abs_sub_le_one_of (ha ω) hā
  have h2 := phi_lip (R := R) hκ0 hκ1 (w ω - w₀ + a ω * b₁) (z ω - w₀ + a ω * (b₁ - bν))
  have h5 : |w ω - w₀ + a ω * b₁ - (z ω - w₀ + a ω * (b₁ - bν))| ≤ ρ := by
    rw [hwz ω, show z ω - a ω * b ω - w₀ + a ω * b₁ - (z ω - w₀ + a ω * (b₁ - bν)) =
      a ω * (bν - b ω) by ring, abs_mul, abs_of_nonneg (ha ω).1, abs_sub_comm]
    have := mul_le_mul (ha ω).2 (hbE ω hω) (abs_nonneg _) zero_le_one
    linarith
  have h4 := mul_le_mul h1 (h2.trans h5) (abs_nonneg _) zero_le_one
  linarith

theorem cell_bound (hμ : ∀ ω, 0 ≤ μ ω) {a z : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1)
    {ā κ R ρ w₀ Δ z₀ : ℝ} (hā : 0 ≤ ā ∧ ā ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 < R)
    (hρ0 : 0 ≤ ρ) (hΔ : |Δ| ≤ 1) {α : Type*} {ah : Ω → α}
    (hah : ∀ ω ω', ah ω = ah ω' → |a ω - a ω'| ≤ ρ) {S T : Set Ω} (hST : S ⊆ T)
    (hS : 0 < mass μ S) (hz : ∀ ω ∈ S, |z ω - z₀| ≤ ρ) :
    |avg μ S (fun ω => (a ω - ā) * phi κ R (z ω - w₀ + a ω * Δ)) -
      covf μ T a ā κ R Δ (z₀ - w₀)| ≤ 2 * R * √(kl μ ah S T) + (R + 2) * ρ := by
  have h1 : |avg μ S (fun ω => (a ω - ā) * phi κ R (z ω - w₀ + a ω * Δ)) -
      avg μ S (fun ω => (a ω - ā) * phi κ R (z₀ - w₀ + a ω * Δ))| ≤ ρ := by
    apply abs_avg_sub_avg_le hμ hρ0
    intro ω hω _
    show |(a ω - ā) * phi κ R (z ω - w₀ + a ω * Δ) - (a ω - ā) * phi κ R (z₀ - w₀ + a ω * Δ)| ≤ ρ
    rw [← mul_sub, abs_mul]
    have h2 := phi_lip (R := R) hκ0 hκ1 (z ω - w₀ + a ω * Δ) (z₀ - w₀ + a ω * Δ)
    rw [show z ω - w₀ + a ω * Δ - (z₀ - w₀ + a ω * Δ) = z ω - z₀ by ring] at h2
    have h4 := mul_le_mul (abs_sub_le_one_of (ha ω) hā) (h2.trans (hz ω hω)) (abs_nonneg _)
      zero_le_one
    linarith
  have h2 := abs_avg_sub_le_kl_of_near' hμ ah hST hS
    (fun ω => (a ω - ā) * phi κ R (z₀ - w₀ + a ω * Δ)) hR
    (fun ω _ => by
      show |(a ω - ā) * phi κ R (z₀ - w₀ + a ω * Δ)| ≤ R
      rw [abs_mul]
      have h3 := phi_abs_le hκ0 hκ1 hR.le (z₀ - w₀ + a ω * Δ)
      have h4 := mul_le_mul (abs_sub_le_one_of (ha ω) hā) h3 (abs_nonneg _) zero_le_one
      linarith)
    (η := (R + 1) * ρ)
    (fun ω _ ω' _ hX => by
      show |(a ω - ā) * phi κ R (z₀ - w₀ + a ω * Δ) - (a ω' - ā) * phi κ R (z₀ - w₀ + a ω' * Δ)|
        ≤ (R + 1) * ρ
      have h5 := abs_mul_phi_sub hκ0 hκ1 hR.le (a ω - ā) (a ω' - ā) (z₀ - w₀ + a ω * Δ)
        (z₀ - w₀ + a ω' * Δ) (abs_sub_le_one_of (ha ω') hā)
      rw [show a ω - ā - (a ω' - ā) = a ω - a ω' by ring,
        show z₀ - w₀ + a ω * Δ - (z₀ - w₀ + a ω' * Δ) = (a ω - a ω') * Δ by ring,
        abs_mul (a ω - a ω') Δ] at h5
      have h6 := hah ω ω' hX
      have h7 := mul_le_mul h6 hΔ (abs_nonneg _) hρ0
      have h8 := mul_le_mul_of_nonneg_left h6 hR.le
      linarith)
  have h9 := abs_sub_le (avg μ S (fun ω => (a ω - ā) * phi κ R (z ω - w₀ + a ω * Δ)))
    (avg μ S (fun ω => (a ω - ā) * phi κ R (z₀ - w₀ + a ω * Δ))) (covf μ T a ā κ R Δ (z₀ - w₀))
  have h10 : avg μ T (fun ω => (a ω - ā) * phi κ R (z₀ - w₀ + a ω * Δ)) =
      covf μ T a ā κ R Δ (z₀ - w₀) := rfl
  rw [h10] at h2
  linarith

theorem step_two (hμ : ∀ ω, 0 ≤ μ ω) {a z : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1)
    {ā κ R ρ χ w₀ Δ : ℝ} (hā : 0 ≤ ā ∧ ā ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 < R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hΔ : |Δ| ≤ 1)
    {α β δ : Type*} {ah : Ω → α} {bh : Ω → β} {zh : Ω → δ}
    (hah : ∀ ω ω', ah ω = ah ω' → |a ω - a ω'| ≤ ρ)
    (hzh : ∀ ω ω', zh ω = zh ω' → |z ω - z ω'| ≤ ρ)
    {E T : Set Ω} (hE : 0 < mass μ E)
    (hcell : ∀ ω ∈ E, |z ω - w₀| ≤ R + 2 →
      ∀ ω', bh ω' = bh ω → zh ω' = zh ω → ω' ∈ E ∧ ω' ∈ T)
    (hkl : avg μ E (T.indicator fun ω => kl μ ah (T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) T)
      ≤ χ) :
    |avg μ E (fun ω => (a ω - ā) * phi κ R (z ω - w₀ + a ω * Δ)) -
      avg μ E (fun ω => covf μ T a ā κ R Δ (z ω - w₀))| ≤ 2 * R * √χ + (R + 2) * ρ := by
  have hv : ∀ ω, 0 ≤ (T.indicator fun ω =>
      kl μ ah (T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) T) ω :=
    fun ω => Set.indicator_nonneg (fun ω _ => kl_nonneg' hμ ah Set.inter_subset_left) ω
  rw [← avg_tower hμ (fun ω => (bh ω, zh ω)) E
    (fun ω => (a ω - ā) * phi κ R (z ω - w₀ + a ω * Δ))]
  refine (abs_avg_sub_avg_le_avg hμ (e := fun ω => 2 * R *
    √((T.indicator fun ω => kl μ ah (T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) T) ω) +
      (R + 2) * ρ) ?_).trans ?_
  · intro ω hω hμω
    by_cases hnear : |z ω - w₀| ≤ R + 2
    · have hωT : ω ∈ T := (hcell ω hω hnear ω rfl rfl).2
      have hset : E ∩ (fun ω => (bh ω, zh ω)) ⁻¹' {(bh ω, zh ω)} =
          T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω} := by
        ext ω'
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨(hcell ω hω hnear ω' h1 h2).2, h1, h2⟩
        · rintro ⟨_, h1, h2⟩
          exact ⟨(hcell ω hω hnear ω' h1 h2).1, h1, h2⟩
      rw [hset, Set.indicator_of_mem hωT]
      exact cell_bound hμ ha hā hκ0 hκ1 hR hρ0 hΔ hah Set.inter_subset_left
        (mass_pos_of_mem hμ (E := T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) ⟨hωT, rfl, rfl⟩ hμω)
        (fun ω' hω' => hzh ω' ω hω'.2.2)
    · push Not at hnear
      have h0 : avg μ (E ∩ (fun ω => (bh ω, zh ω)) ⁻¹' {(bh ω, zh ω)})
          (fun ω' => (a ω' - ā) * phi κ R (z ω' - w₀ + a ω' * Δ)) =
          avg μ (E ∩ (fun ω => (bh ω, zh ω)) ⁻¹' {(bh ω, zh ω)}) (fun _ => 0) := by
        apply avg_congr
        intro ω' hω' _
        have hp : (bh ω', zh ω') = (bh ω, zh ω) := hω'.2
        have h1 := hzh ω' ω (Prod.mk.inj hp).2
        have h2 : R + 1 ≤ |z ω' - w₀| := by
          have := abs_sub_le (z ω) (z ω') w₀
          rw [abs_sub_comm (z ω) (z ω')] at this
          linarith
        change (a ω' - ā) * phi κ R (z ω' - w₀ + a ω' * Δ) = 0
        rw [phi_eq_zero_of_far hκ0 (abs_mul_le_one_of (abs_le_one_of (ha ω')) hΔ) h2,
          mul_zero]
      rw [h0, avg_zero, covf_far (t := z ω - w₀) ha hκ0 hΔ (by linarith), sub_zero,
        abs_zero]
      positivity
  · rw [avg_add, avg_const_mul, avg_const hE.ne']
    have h1 := avg_sqrt_le hμ (E := E)
      (T.indicator fun ω => kl μ ah (T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) T)
      (fun ω _ => hv ω)
    have h2 := Real.sqrt_le_sqrt hkl
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ 2 * R)
    linarith

theorem step_all (hμ : ∀ ω, 0 ≤ μ ω) {a b w z : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1)
    (hwz : ∀ ω, w ω = z ω - a ω * b ω) {ā κ R ρ χ w₀ b₁ bν : ℝ} (hā : 0 ≤ ā ∧ ā ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR : 0 < R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb₁ : 0 ≤ b₁ ∧ b₁ ≤ 1) (hΔ : |b₁ - bν| ≤ 1)
    {α β γ' δ : Type*} {ah : Ω → α} {bh : Ω → β} {wh : Ω → γ'} {zh : Ω → δ}
    (hah : ∀ ω ω', ah ω = ah ω' → |a ω - a ω'| ≤ ρ)
    (hwh : ∀ ω ω', wh ω = wh ω' → |w ω - w ω'| ≤ ρ)
    (hzh : ∀ ω ω', zh ω = zh ω' → |z ω - z ω'| ≤ ρ)
    {E H T : Set Ω} (hEH : E ⊆ H) (hE : 0 < mass μ E) (hbE : ∀ ω ∈ E, |b ω - bν| ≤ ρ)
    (hcell : ∀ ω ∈ E, |z ω - w₀| ≤ R + 2 →
      ∀ ω', bh ω' = bh ω → zh ω' = zh ω → ω' ∈ E ∧ ω' ∈ T)
    (hkl : kl μ (fun ω => (ah ω, wh ω)) E H ≤ χ)
    (hkl' : avg μ E (T.indicator fun ω => kl μ ah (T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) T)
      ≤ χ) :
    |avg μ H (fun ω => (a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁)) -
      avg μ E (fun ω => covf μ T a ā κ R (b₁ - bν) (z ω - w₀))| ≤
      4 * R * √χ + (2 * R + 5) * ρ := by
  have h1 := step_one (w₀ := w₀) hμ ha hā hκ0 hκ1 hR hb₁ hah hwh hEH hE hkl
  have h2 := step_vert (R := R) (w₀ := w₀) (b₁ := b₁) hμ ha hwz hā hκ0 hκ1 hρ0 hbE
  have h3 := step_two (w₀ := w₀) hμ ha hā hκ0 hκ1 hR hρ0 hρ1 hΔ hah hzh hE hcell hkl'
  have h4 := abs_sub_le (avg μ H (fun ω => (a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁)))
    (avg μ E (fun ω => (a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁)))
    (avg μ E (fun ω => covf μ T a ā κ R (b₁ - bν) (z ω - w₀)))
  have h5 := abs_sub_le (avg μ E (fun ω => (a ω - ā) * phi κ R (w ω - w₀ + a ω * b₁)))
    (avg μ E (fun ω => (a ω - ā) * phi κ R (z ω - w₀ + a ω * (b₁ - bν))))
    (avg μ E (fun ω => covf μ T a ā κ R (b₁ - bν) (z ω - w₀)))
  linarith

theorem lemma7_2_final (hμ : ∀ ω, 0 ≤ μ ω) {a b w z : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1)
    (hb : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) (hwz : ∀ ω, w ω = z ω - a ω * b ω) {α γ' : Type*}
    {ah : Ω → α} {wh : Ω → γ'} {ρ χ w₀ : ℝ} (hρ1 : ρ ≤ 1)
    (hwh : ∀ ω ω', wh ω = wh ω' → |w ω - w ω'| ≤ ρ)
    {H S : Set Ω} (hSH : S ⊆ H) (hS : 0 < mass μ S)
    (hkl : kl μ (fun ω => (ah ω, wh ω)) S H ≤ χ) (c : ℕ) :
    mass μ (H ∩ {ω | |w ω - w₀| ≤ 2 ^ c}) ≤
      (mass μ (S ∩ {ω | |z ω - w₀| ≤ 2 ^ c + 2}) / mass μ S + 2 * √χ) * mass μ H := by
  have hH : 0 < mass μ H := lt_of_lt_of_le hS (mass_mono hμ hSH)
  have h1 : mass μ (H ∩ {ω | |w ω - w₀| ≤ 2 ^ c}) / mass μ H ≤
      avg μ H ({ω | ∃ ω', wh ω' = wh ω ∧ |w ω' - w₀| ≤ 2 ^ c}.indicator fun _ => 1) := by
    rw [avg_indicator_one]
    apply div_le_div_of_nonneg_right _ hH.le
    apply mass_mono hμ
    rintro ω ⟨hωH, hω⟩
    exact ⟨hωH, ω, rfl, hω⟩
  have h2 := abs_avg_sub_le_kl_of_near hμ (fun ω => (ah ω, wh ω)) hSH hS
    ({ω | ∃ ω', wh ω' = wh ω ∧ |w ω' - w₀| ≤ 2 ^ c}.indicator fun _ => 1)
    (fun ω _ => by
      by_cases h : ω ∈ {ω | ∃ ω', wh ω' = wh ω ∧ |w ω' - w₀| ≤ 2 ^ c}
      · rw [Set.indicator_of_mem h]
        simp
      · rw [Set.indicator_of_notMem h]
        simp)
    (η := 0)
    (fun ω _ ω' _ hX => by
      simp only [Prod.mk.injEq] at hX
      have hiff : ω ∈ {ω | ∃ ω', wh ω' = wh ω ∧ |w ω' - w₀| ≤ 2 ^ c} ↔
          ω' ∈ {ω | ∃ ω', wh ω' = wh ω ∧ |w ω' - w₀| ≤ 2 ^ c} := by
        simp only [Set.mem_ofPred_eq, hX.2]
      by_cases h : ω ∈ {ω | ∃ ω', wh ω' = wh ω ∧ |w ω' - w₀| ≤ 2 ^ c}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
        simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.2 h'))]
        simp)
  have h3 : avg μ S ({ω | ∃ ω', wh ω' = wh ω ∧ |w ω' - w₀| ≤ 2 ^ c}.indicator fun _ => 1) ≤
      mass μ (S ∩ {ω | |z ω - w₀| ≤ 2 ^ c + 2}) / mass μ S := by
    rw [avg_indicator_one]
    apply div_le_div_of_nonneg_right _ hS.le
    apply mass_mono hμ
    rintro ω ⟨hωS, ω', h4, h5⟩
    refine ⟨hωS, ?_⟩
    change |z ω - w₀| ≤ 2 ^ c + 2
    have h6 := hwh ω ω' h4.symm
    have h7 := abs_z_sub_w_le ha hb hwz ω
    have h8 := abs_sub_le (z ω) (w ω) w₀
    have h9 := abs_sub_le (w ω) (w ω') w₀
    linarith
  have h4 : √(kl μ (fun ω => (ah ω, wh ω)) S H) ≤ √χ := Real.sqrt_le_sqrt hkl
  rw [abs_sub_comm, abs_le] at h2
  have h5 : mass μ (H ∩ {ω | |w ω - w₀| ≤ 2 ^ c}) / mass μ H ≤
      mass μ (S ∩ {ω | |z ω - w₀| ≤ 2 ^ c + 2}) / mass μ S + 2 * √χ := by
    linarith [h2.2]
  rwa [div_le_iff₀ hH] at h5

theorem core_arith {X Y₂ D P κ e u : ℝ} (h1 : |X - 0| ≤ e) (h2 : |X - Y₂| ≤ e)
    (hlow : D * P - κ * D ≤ Y₂) (hD : u ≤ D) (hu : 0 < u) :
    P ≤ κ + 2 * e / u := by
  have hD0 : 0 < D := lt_of_lt_of_le hu hD
  rw [sub_zero, abs_le] at h1
  rw [abs_le] at h2
  have h3 : (P - κ) * D ≤ 2 * e := by linarith
  have h4 : P - κ ≤ 2 * e / D := by rw [le_div_iff₀ hD0]; exact h3
  have h5 : 2 * e / D ≤ 2 * e / u :=
    div_le_div_of_nonneg_left (by linarith [abs_nonneg X]) hu hD
  linarith

theorem lemma7_2_core (hμ : ∀ ω, 0 ≤ μ ω) {a b w z : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω ∧ a ω ≤ 1)
    (hb : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) (hwz : ∀ ω, w ω = z ω - a ω * b ω)
    {α β γ' δ : Type*} {ah : Ω → α} {bh : Ω → β} {wh : Ω → γ'} {zh : Ω → δ}
    {ρ χ R h κ w₀ ā b₁ b₂ v₀ κ₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hah : ∀ ω ω', ah ω = ah ω' → |a ω - a ω'| ≤ ρ)
    (hwh : ∀ ω ω', wh ω = wh ω' → |w ω - w ω'| ≤ ρ)
    (hzh : ∀ ω ω', zh ω = zh ω' → |z ω - z ω'| ≤ ρ)
    {H T : Set Ω} (hzone : ∀ ω, |z ω - w₀| ≤ R + 3 → ω ∈ H ∧ ω ∈ T)
    (hcent : avg μ T (fun ω => a ω - ā) = 0) (hā : 0 ≤ ā ∧ ā ≤ 1)
    (hR : 0 < R) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκR : κ * (R - h) = h)
    (hv₀ : 0 < v₀) (hV : v₀ ≤ avg μ T (fun ω => (a ω - ā) * a ω))
    {β₁ β₂ : β} (hb₁ : ∀ ω, bh ω = β₁ → |b ω - b₁| ≤ ρ)
    (hb₂ : ∀ ω, bh ω = β₂ → |b ω - b₂| ≤ ρ) (hb₁01 : 0 ≤ b₁ ∧ b₁ ≤ 1)
    (hκ₀ : 0 < κ₀) (hΔ : κ₀ ≤ b₁ - b₂) (hΔ1 : b₁ - b₂ ≤ 1)
    (hpos₁ : 0 < mass μ (H ∩ {ω | bh ω = β₁})) (hpos₂ : 0 < mass μ (H ∩ {ω | bh ω = β₂}))
    (hkl₁ : kl μ (fun ω => (ah ω, wh ω)) (H ∩ {ω | bh ω = β₁}) H ≤ χ)
    (hkl₂ : kl μ (fun ω => (ah ω, wh ω)) (H ∩ {ω | bh ω = β₂}) H ≤ χ)
    (hkl₁' : avg μ (H ∩ {ω | bh ω = β₁})
      (T.indicator fun ω => kl μ ah (T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) T) ≤ χ)
    (hkl₂' : avg μ (H ∩ {ω | bh ω = β₂})
      (T.indicator fun ω => kl μ ah (T ∩ {ω' | bh ω' = bh ω ∧ zh ω' = zh ω}) T) ≤ χ)
    (c : ℕ) (hh : h = 2 ^ c + 3) :
    mass μ (H ∩ {ω | |w ω - w₀| ≤ 2 ^ c}) ≤
      (κ + 2 * (4 * R * √χ + (2 * R + 5) * ρ) / (κ₀ * v₀) + 2 * √χ) * mass μ H := by
  have hcell : ∀ β' : β, ∀ ω ∈ H ∩ {ω | bh ω = β'}, |z ω - w₀| ≤ R + 2 →
      ∀ ω', bh ω' = bh ω → zh ω' = zh ω → ω' ∈ H ∩ {ω | bh ω = β'} ∧ ω' ∈ T := by
    intro β' ω hω hnear ω' h1 h2
    have h3 := hzh ω' ω h2
    have h4 : |z ω' - w₀| ≤ R + 3 := by
      have := abs_sub_le (z ω') (z ω) w₀
      linarith
    obtain ⟨hH, hT⟩ := hzone ω' h4
    exact ⟨⟨hH, h1.trans hω.2⟩, hT⟩
  have hΔa : |b₁ - b₂| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    exact hΔ1
  have hE₁ := step_all (bν := b₁) (w₀ := w₀) (T := T) hμ ha hwz hā hκ0 hκ1 hR hρ0 hρ1 hb₁01
    (by rw [sub_self, abs_zero]; exact zero_le_one) hah hwh hzh Set.inter_subset_left hpos₁
    (fun ω hω => hb₁ ω hω.2) (hcell β₁) hkl₁ hkl₁'
  have hE₂ := step_all (bν := b₂) (w₀ := w₀) (T := T) hμ ha hwz hā hκ0 hκ1 hR hρ0 hρ1 hb₁01
    hΔa hah hwh hzh Set.inter_subset_left hpos₂ (fun ω hω => hb₂ ω hω.2) (hcell β₂) hkl₂ hkl₂'
  have hz₁ : avg μ (H ∩ {ω | bh ω = β₁})
      (fun ω => covf μ T a ā κ R (b₁ - b₁) (z ω - w₀)) = 0 := by
    simp only [sub_self, covf_zero hcent]
    exact avg_zero _
  rw [hz₁] at hE₁
  obtain ⟨V, hVdef⟩ : ∃ V, V = avg μ T (fun ω => (a ω - ā) * a ω) := ⟨_, rfl⟩
  rw [← hVdef] at hV
  have hlow : (b₁ - b₂) * V *
      (mass μ ((H ∩ {ω | bh ω = β₂}) ∩ {ω | |z ω - w₀| ≤ 2 ^ c + 2}) /
        mass μ (H ∩ {ω | bh ω = β₂})) - κ * ((b₁ - b₂) * V) ≤
      avg μ (H ∩ {ω | bh ω = β₂}) (fun ω => covf μ T a ā κ R (b₁ - b₂) (z ω - w₀)) := by
    have e : avg μ (H ∩ {ω | bh ω = β₂}) (fun ω => (b₁ - b₂) * V *
        {ω | |z ω - w₀| ≤ 2 ^ c + 2}.indicator (fun _ => (1 : ℝ)) ω - κ * ((b₁ - b₂) * V)) =
        (b₁ - b₂) * V * (mass μ ((H ∩ {ω | bh ω = β₂}) ∩ {ω | |z ω - w₀| ≤ 2 ^ c + 2}) /
          mass μ (H ∩ {ω | bh ω = β₂})) - κ * ((b₁ - b₂) * V) := by
      rw [avg_sub, avg_const_mul, avg_indicator_one, avg_const hpos₂.ne']
    rw [← e]
    apply avg_mono hμ
    intro ω _ _
    have hVnn : 0 ≤ κ * ((b₁ - b₂) * V) := mul_nonneg hκ0 (mul_nonneg (by linarith) (by linarith))
    by_cases hω : ω ∈ {ω | |z ω - w₀| ≤ 2 ^ c + 2}
    · have hω' : |z ω - w₀| ≤ h - 1 := by
        have : |z ω - w₀| ≤ 2 ^ c + 2 := hω
        rw [hh]
        linarith
      rw [Set.indicator_of_mem hω, mul_one,
        covf_center hcent ha hκ0 hκR (by linarith) hΔ1 hω', ← hVdef]
      linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, zero_sub]
      have := covf_lower (R := R) hμ hcent hκ0 (by linarith : 0 ≤ b₁ - b₂) (z ω - w₀)
      rw [← hVdef] at this
      linarith
  have hD : κ₀ * v₀ ≤ (b₁ - b₂) * V := mul_le_mul hΔ hV hv₀.le (by linarith)
  have hP := core_arith hE₁ hE₂ hlow hD (mul_pos hκ₀ hv₀)
  have hfin := lemma7_2_final (w₀ := w₀) hμ ha hb hwz hρ1 hwh Set.inter_subset_left hpos₂ hkl₂ c
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg hμ H))
  linarith

end Halving.Covariance
