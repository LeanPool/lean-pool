/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Systems
public import LeanPool.FactorComparisons.ZeroHistory

/-!
# The scaled minimum as a function of the base and exponent

Combine the transfer identities with the zero-length history count. The arithmetic in this
module is independent of the language-to-matrix reduction.
-/

@[expose] public section

namespace MarkerExact

/-- Six times the predicted number of residuals, including the constant
word and all small exponents. -/
def sixTimes (k s : ℕ) : ℤ :=
  let x : ℤ := s
  if s = 0 then 6
  else if s = 1 then 18
  else if k = 2 then
    if s = 2 then 72
    else if s = 3 then 306
    else if s = 4 then 924
    else 2*x^4 + 20*x^3 - 71*x^2 + 61*x + 12
  else if k = 3 then 2*x^4 + 26*x^3 + 7*x^2 - 65*x + 30
  else 2*x^4 + 26*x^3 + 7*x^2 - 41*x + 24

/-- Select the transfer matrix for the given radix. -/
def rowsFor (k : ℕ) : Matrix :=
  if k = 2 then Base2.rows
  else if k = 3 then Base3.rows
  else if k = 4 then Base4.rows
  else Base5.rows

/-- Select the terminal counts for the given radix. -/
def betaFor (k : ℕ) : List ℤ :=
  if k = 2 then Base2.beta
  else if k = 3 then Base3.beta
  else if k = 4 then Base4.beta
  else Base5.beta

theorem sixTimes_zero (k : ℕ) : sixTimes k 0 = 6 := by simp [sixTimes]
theorem sixTimes_one (k : ℕ) : sixTimes k 1 = 18 := by simp [sixTimes]

private theorem binary {s : ℕ} (hs : 2 ≤ s) :
    6 * (positive Base2.rows Base2.beta s + (singleCount 2 s : ℤ) ^ 2) =
    sixTimes 2 s := by
  rcases (show s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s by omega) with rfl|rfl|rfl|h
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hc : (singleCount 2 s : ℤ) = 2*(s : ℤ)-3 := by
      simp only [singleCount, ite_true, ite_eq_right (show ¬ s ≤ 2 by omega)]
      omega
    rw [hc]
    simpa only [sixTimes, ite_eq_right (show s ≠ 0 by omega), ite_eq_right (show s ≠ 1 by omega),
      ite_true, ite_eq_right (show s ≠ 2 by omega), ite_eq_right (show s ≠ 3 by omega),
      ite_eq_right (show s ≠ 4 by omega)] using Base2.formula s h

theorem all_systems {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) :
    6 * (positive (rowsFor k) (betaFor k) s + (singleCount k s : ℤ) ^ 2) =
      sixTimes k s := by
  rcases eq_or_lt_of_le hk with he|hlt
  · subst k
    exact binary hs
  have h₂ : k ≠ 2 := by omega
  have hc : (singleCount k s : ℤ) = 2*(s : ℤ)-1 := by
    rw [singleCount, ite_eq_right h₂]
    omega
  rw [hc]
  simp only [rowsFor, betaFor, sixTimes, ite_eq_right (show s ≠ 0 by omega),
    ite_eq_right (show s ≠ 1 by omega), ite_eq_right h₂]
  by_cases h₃ : k = 3
  · simp only [ite_eq_left h₃]
    exact Base3.formula s hs
  simp only [ite_eq_right h₃]
  by_cases h₄ : k = 4
  · simp only [ite_eq_left h₄]
    exact Base4.formula s hs
  simp only [ite_eq_right h₄]
  exact Base5.formula s hs

private theorem coord_nonneg {v : List ℤ} (hv : ∀ x ∈ v, 0 ≤ x) (i : ℕ) :
    0 ≤ v[i]?.getD 0 := by
  cases h : v[i]? with
  | none => exact le_rfl
  | some x => exact hv x (List.mem_of_getElem? h)

private theorem row_nonneg {v : List ℤ} (hv : ∀ x ∈ v, 0 ≤ x) (t : Row) :
    0 ≤ applyRow v t := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    obtain ⟨j, m⟩ := a
    rw [applyRow]
    exact add_nonneg (Int.mul_nonneg (Int.natCast_nonneg m) (coord_nonneg hv j)) ih

private theorem vector_nonneg (M : Matrix) (b : List ℤ) (hb : ∀ x ∈ b, 0 ≤ x)
    (n : ℕ) : ∀ x ∈ run M b n, 0 ≤ x := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    intro x hx
    rw [run, push] at hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact row_nonneg ih t

theorem positive_nonneg (k s : ℕ) : 0 ≤ positive (rowsFor k) (betaFor k) s := by
  have hb : (betaFor k).all (fun x => decide (0 ≤ x)) = true := by
    unfold betaFor
    split_ifs <;> decide +kernel
  have h : ∀ x ∈ betaFor k, 0 ≤ x := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  exact coord_nonneg (vector_nonneg (rowsFor k) (betaFor k) h (s-2)) 0

private theorem sixTimes_factor {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    ∃ n : ℤ, 0 < n ∧ sixTimes k s = 6 * n := by
  rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl|rfl|hs
  · exact ⟨1, by decide, sixTimes_zero k⟩
  · exact ⟨3, by decide, sixTimes_one k⟩
  refine ⟨_, ?_, (all_systems hk hs).symm⟩
  have hc : 0 < (singleCount k s : ℤ) := by
    unfold singleCount
    split_ifs <;> omega
  rw [pow_two]
  exact add_pos_of_nonneg_of_pos (positive_nonneg k s) (Int.mul_pos hc hc)

theorem sixTimes_pos {k : ℕ} (hk : 2 ≤ k) (s : ℕ) : 0 < sixTimes k s := by
  obtain ⟨_, _, e⟩ := sixTimes_factor hk s
  omega

theorem sixTimes_dvd {k : ℕ} (hk : 2 ≤ k) (s : ℕ) : 6 ∣ sixTimes k s := by
  obtain ⟨n, _, e⟩ := sixTimes_factor hk s
  exact ⟨n, e⟩

theorem sixTimes_div_iff {k s : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    sixTimes k s / 6 = (n : ℤ) ↔ sixTimes k s = 6 * (n : ℤ) := by
  obtain ⟨_, _, e⟩ := sixTimes_factor hk s
  omega

theorem sixTimes_toNat_iff {k s : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (sixTimes k s / 6).toNat = n ↔ sixTimes k s = 6 * (n : ℤ) := by
  obtain ⟨_, _, e⟩ := sixTimes_factor hk s
  omega

end MarkerExact
