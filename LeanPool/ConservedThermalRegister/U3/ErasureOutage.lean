/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.IndependentThinning

/-! # U3 Erasure Outage -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d : ℕ} {M : Type*} [Fintype M] [Nonempty M]
/-- The report-block mass at a fixed write address, averaged over the single write-noise draw
shared by all reports. -/
def givenWrite (p : G d → ℝ) (g : G d) {j : ℕ} (v : Fin j → G d) : ℝ :=
  ∑ z, p z * like p (g + z) v
/-- Average decoding score under a uniform message, weighting the decoder's score for that message
by its report law. -/
def codeScore (p : G d → ℝ) (code : M → G d) {j : ℕ}
    (D : (Fin j → G d) → M → ℝ) : ℝ :=
  (∑ m, ∑ v, givenWrite p (code m) v * D v m) / Fintype.card M

theorem code_score_le_one (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    (code : M → G d) {j : ℕ} (D : (Fin j → G d) → M → ℝ) (hD : ∀ v m, D v m ≤ 1) :
    codeScore p code D ≤ 1 := by
  have hP (g : G d) : (∑ v : Fin j → G d, givenWrite p g v) = 1 := by
    unfold givenWrite; rw [sum_comm]; simp only [← mul_sum, like_normalized p hn, mul_one, hn]
  have h0 (g : G d) (v : Fin j → G d) : 0 ≤ givenWrite p g v := sum_nonneg fun z _ =>
    mul_nonneg (hp z) (prod_nonneg fun _ _ => hp _)
  unfold codeScore; apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := M))).mpr
  calc
    _ ≤ ∑ m : M, ∑ v : Fin j → G d, givenWrite p (code m) v := sum_le_sum fun m _ =>
      sum_le_sum fun v _ => mul_le_of_le_one_right (h0 _ _) (hD _ _)
    _ = _ := by simp [hP]

theorem coded_no_report (p : G d → ℝ) (hn : ∑ z, p z = 1) (code : M → G d)
    (D : (Fin 0 → G d) → M → ℝ) (hm : ∀ y, ∑ m, D y m ≤ 1) :
    codeScore p code D ≤ (Fintype.card M : ℝ)⁻¹ := by
  unfold codeScore
  simp only [givenWrite, like, Finset.univ_eq_empty, prod_empty, mul_one, hn, one_mul,
    Fintype.sum_unique]
  rw [← one_div]
  exact div_le_div_of_nonneg_right (hm _) (by positivity)

/-- The number of true labels in an indexed report mask. -/
def surviveCount {k : ℕ} (b : Fin k → Bool) := kept (List.ofFn b)
theorem zero_survivors (k : ℕ) : surviveCount (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [surviveCount, List.ofFn_succ, kept] using ih

/-- One shared specimen, arbitrary fixed encoder and label-dependent randomized decision. -/
theorem coded_outage_floor (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    (code : M → G d) (k : ℕ) (q : ℝ) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (D : ∀ b : Fin k → Bool, (Fin (surviveCount b) → G d) → M → ℝ)
    (hD : ∀ b y m, D b y m ≤ 1) (hm : ∀ b y, ∑ m, D b y m ≤ 1) :
    (∑ b, flagWeight q b * codeScore p code (D b)) ≤ 1 - (1 - q) ^ k * (1 - (Fintype.card M :
      ℝ)⁻¹) := by
  classical
  let z := fun _ : Fin k => false
  have none (n : ℕ) (hn0 : n = 0) (E : (Fin n → G d) → M → ℝ) (he : ∀ y, ∑ m, E y m ≤ 1) :
      codeScore p code E ≤ (Fintype.card M : ℝ)⁻¹ := by
        subst n; exact coded_no_report p hn code E he
  have hz := none (surviveCount z) (zero_survivors k) (D z) (hm z)
  have hzq : flagWeight q z = (1 - q) ^ k := by simp [flagWeight, z]
  calc
    _ ≤ ∑ b, (flagWeight q b - if b = z then flagWeight q z * (1 - (Fintype.card M : ℝ)⁻¹) else 0)
      := by
      apply sum_le_sum; intro b _
      have pw : 0 ≤ flagWeight q b := prod_nonneg fun i _ => by split <;> linarith
      by_cases he : b = z
      · subst b; rw [ite_eq_left rfl]; nlinarith [mul_le_mul_of_nonneg_left hz pw]
      · rw [ite_eq_right he, sub_zero]; exact mul_le_of_le_one_right pw (code_score_le_one p hp hn
        code (D b) (hD b))
    _ = _ := by simp [sum_sub_distrib, flag_total, hzq]
end
end U3
