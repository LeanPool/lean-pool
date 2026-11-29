/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/

/- Modified by Lean Pool contributors for integration. -/
module

public import LeanPool.Zarankiewicz.Incidence

/-! # Equality in Roman's inequality

The two sources of slack are the supporting line at each column degree and the
upper bound on the common-column count at each row set.
-/

public section

open Finset

namespace Zarankiewicz

private theorem choose_strict {a b r : ℕ} (hab : a < b) (hr : 0 < r) (hb : r ≤ b) :
    a.choose r < b.choose r := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm := Nat.choose_le_choose (r + 1) (show a ≤ b by omega)
  have hp := Nat.choose_pos (show r ≤ b by omega)
  rw [Nat.choose_succ_succ']
  change a.choose (r + 1) < b.choose r + b.choose (r + 1)
  omega

/-- For positive slope index and base degree at least that index, the binomial
supporting line meets the sequence at exactly two consecutive integers. -/
theorem choose_support_eq_iff (x k r : ℕ) (hr : 0 < r) (hk : r ≤ k) :
    x * k.choose r + k.choose (r + 1) = x.choose (r + 1) + k * k.choose r ↔
      x = k ∨ x = k + 1 := by
  constructor
  · intro h
    by_cases hx : x < k
    · have hs := choose_support (x + 1) k r
      rw [Nat.succ_mul, Nat.choose_succ_succ'] at hs
      have := choose_strict hx hr hk
      omega
    · by_contra! hn
      obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      have hs := choose_support y k r
      rw [Nat.succ_mul, Nat.choose_succ_succ'] at h
      have := choose_strict (show k < y by omega) hr (show r ≤ y by omega)
      omega
  · rintro (rfl | rfl)
    · omega
    · rw [Nat.succ_mul, Nat.choose_succ_succ']
      omega

variable {V I : Type*} [Fintype I] [DecidableEq V]

variable [Fintype V] in
/-- Equality before rounding holds exactly when all column sizes are adjacent
to the supporting degree and all row sets of the prescribed size are saturated. -/
theorem roman_eq_iff (B : I → Finset V) (k r l : ℕ) (hr : 0 < r) (hk : r ≤ k)
    (cap : ∀ A : Finset V, A.card = r + 1 → (univ.filter fun i => A ⊆ B i).card ≤ l) :
    (∑ i, (B i).card) * k.choose r + Fintype.card I * k.choose (r + 1) =
        (Fintype.card V).choose (r + 1) * l + Fintype.card I * (k * k.choose r) ↔
      (∀ i, (B i).card = k ∨ (B i).card = k + 1) ∧
        ∀ A : Finset V, A.card = r + 1 → (univ.filter fun i => A ⊆ B i).card = l := by
  let S := (univ : Finset V).powersetCard (r + 1)
  have hcol := sum_eq_sum_iff_of_le (s := (univ : Finset I))
    (fun i _ => choose_support (B i).card k r)
  simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, Nat.nsmul_eq_mul,
    Nat.mul_assoc, mem_univ, forall_const, choose_support_eq_iff _ _ _ hr hk] at hcol
  have hrow := sum_eq_sum_iff_of_le (s := S) (fun A hA => cap A (mem_powersetCard.mp hA).2)
  simp only [S, sum_const, card_powersetCard, card_univ, Nat.nsmul_eq_mul,
    mem_powersetCard, subset_univ, true_and, ← sum_choose_eq_sum_codegrees] at hrow
  have h₁ := sum_le_sum (s := (univ : Finset I)) (fun i _ => choose_support (B i).card k r)
  simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, Nat.nsmul_eq_mul,
    Nat.mul_assoc] at h₁
  have h₂ := sum_le_sum (s := S) (fun A hA => cap A (mem_powersetCard.mp hA).2)
  simp only [S, sum_const, card_powersetCard, card_univ, Nat.nsmul_eq_mul,
    ← sum_choose_eq_sum_codegrees] at h₂
  rw [← hcol, ← hrow]
  omega

variable [Finite V]

/-- A uniform indexed design with constant row-set multiplicity maximizes the
total size among all systems with the same types and the same multiplicity cap. -/
theorem sum_card_le_of_design (B D : I → Finset V) (k r l : ℕ) (hk : r ≤ k)
    (cap : ∀ A : Finset V, A.card = r + 1 → (univ.filter fun i => A ⊆ B i).card ≤ l)
    (uniform : ∀ i, (D i).card = k)
    (balanced : ∀ A : Finset V, A.card = r + 1 → (univ.filter fun i => A ⊆ D i).card = l) :
    ∑ i, (B i).card ≤ ∑ i, (D i).card := by
  let : Fintype V := Fintype.ofFinite V
  have weight : ∑ i, (D i).card = Fintype.card I * k := by
    simp only [uniform, sum_const, card_univ, Nat.nsmul_eq_mul]
  have saturation : Fintype.card I * k.choose (r + 1) =
      (Fintype.card V).choose (r + 1) * l := by
    have count := sum_choose_eq_sum_codegrees D (r + 1)
    rw [sum_congr rfl (fun A hA => balanced A (mem_powersetCard.mp hA).2)] at count
    simpa only [uniform, sum_const, card_univ, card_powersetCard, Nat.nsmul_eq_mul] using count
  have bound := roman B k r l cap
  rw [← saturation, add_comm (Fintype.card I * k.choose (r + 1)), ← Nat.mul_assoc,
    ← weight] at bound
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right bound) (Nat.choose_pos hk)

/-- At the parameters of a uniform design, every maximizing competitor is
itself uniform and balanced, with the same parameters. -/
theorem sum_card_eq_design_iff (B D : I → Finset V) (k r l : ℕ) (hr : 0 < r) (hk : r ≤ k)
    (cap : ∀ A : Finset V, A.card = r + 1 → (univ.filter fun i => A ⊆ B i).card ≤ l)
    (uniform : ∀ i, (D i).card = k)
    (balanced : ∀ A : Finset V, A.card = r + 1 → (univ.filter fun i => A ⊆ D i).card = l) :
    (∑ i, (B i).card) = (∑ i, (D i).card) ↔
      (∀ i, (B i).card = k) ∧
        ∀ A : Finset V, A.card = r + 1 → (univ.filter fun i => A ⊆ B i).card = l := by
  let : Fintype V := Fintype.ofFinite V
  constructor
  · intro h
    have he := (roman_eq_iff D k r l hr hk (fun A hA => (balanced A hA).le)).2
      ⟨fun i => Or.inl (uniform i), balanced⟩
    rw [← h] at he
    obtain ⟨hdeg, hbal⟩ := (roman_eq_iff B k r l hr hk cap).1 he
    refine ⟨fun i => ?_, hbal⟩
    have hle (j : I) (_ : j ∈ (univ : Finset I)) : (D j).card ≤ (B j).card := by
      rw [uniform]
      rcases hdeg j with h | h <;> omega
    exact ((sum_eq_sum_iff_of_le hle).1 h.symm i (mem_univ i)).symm.trans (uniform i)
  · rintro ⟨hdeg, _⟩
    simp only [hdeg, uniform]

end Zarankiewicz
