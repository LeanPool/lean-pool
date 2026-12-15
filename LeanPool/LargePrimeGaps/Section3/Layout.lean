/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section3.Expansion

/-!
# Theorem 3.3, Steps 1 and 3: the exponent set `E₀`

The columns of the main term `D₀` are laid out by `mainExponent κ r0 j = κ + j` for `j < r₀` and `j
- r₀` otherwise, so `E₀ = {0, …, r₁ - 1} ∪ {κ, …, κ + r₀ - 1}`; `Π = ∏_{α < r₀, γ < r₁} (κ + α - γ)`
(`piProd`).

* `sigma_mainExponentSet`: `σ(E₀) sf(N - 1) = G Π` with `G = sf(r₀ - 1) sf(r₁ - 1)` (Step 1).
* `muSize_mainExponentSet`: `|μ₀| = r₀ (κ - r₁)`; `muSize_reflect`: `|μ(F)| = r₁ (κ - r₁)` for the
  reflected set `F = (κ + r₀ - 1) - E₀` (Step 1).
* `sigma_compl_le`: `σ(E_S) ≤ σ₀ ((N - 1) ^ (r₁ - 1)) ^ |S|` (Step 3).
* `exp_compl_le`: `Σ S + |μ(E_S)| ≤ |μ₀| + |S| (N - 1)` (Step 2).
-/

@[expose] public section

namespace LargePrimeGaps

open Finset

/-- `Π = ∏_{α < r₀, γ < r₁} (κ + α - γ)`. -/
def piProd (κ r0 r1 : ℕ) : ℕ := ∏ α ∈ range r0, ∏ γ ∈ range r1, (κ + α - γ)

/-- The exponent of column `j` of the main term `U`: `κ + j` for `j < r₀`, `j - r₀` after. -/
def mainExponent (κ r0 : ℕ) {N : ℕ} (j : Fin N) : ℕ := if (j : ℕ) < r0 then κ + j else j - r0

/-- The second block of columns, `r₀ ≤ j`. -/
def secondBlock (r0 : ℕ) (N : ℕ) : Finset (Fin N) := univ.filter fun j => r0 ≤ (j : ℕ)

variable {κ r0 r1 : ℕ}

/-- The second block has `r₁` columns. -/
theorem card_secondBlock : (secondBlock r0 (r0 + r1)).card = r1 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (r0 + r1))))
    (fun j => (j : ℕ) < r0)
  rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h
  have : secondBlock r0 (r0 + r1) = univ.filter fun j : Fin (r0 + r1) => ¬ (j : ℕ) < r0 := by
    ext j; simp [secondBlock]
  rw [this]
  omega

/-- Distinct columns of the main term have distinct exponents. -/
theorem mainExponent_injective (hκ : r1 ≤ κ) :
    Function.Injective (mainExponent κ r0 (N := r0 + r1)) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  unfold mainExponent at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- The exponents of the second block are `< r₁`. -/
theorem mainExponent_lt_of_mem_secondBlock {j : Fin (r0 + r1)} (hj : j ∈ secondBlock r0 (r0 + r1)) :
    mainExponent κ r0 j < r1 := by
  have := j.isLt
  rw [secondBlock, mem_filter] at hj
  unfold mainExponent
  have h : ¬ (j : ℕ) < r0 := by omega
  simp only [h, ↓reduceIte]
  omega

/-- Every exponent of `E₀` is at most `κ + r₀ - 1`. -/
theorem mainExponent_le (hr0 : 1 ≤ r0) (hκ : r1 ≤ κ) (j : Fin (r0 + r1)) :
    mainExponent κ r0 j ≤ κ + r0 - 1 := by
  have := j.isLt
  unfold mainExponent
  split_ifs <;> omega

/-- The exponent set `E₀` of the paper, `{0, …, r₁ - 1} ∪ {κ, …, κ + r₀ - 1}`. -/
def mainExponentSet (κ r0 r1 : ℕ) : Finset ℕ := univ.image (mainExponent κ r0 (N := r0 + r1))

/-- `E₀ = {0, …, r₁ - 1} ∪ {κ, …, κ + r₀ - 1}`. -/
theorem mainExponentSet_eq : mainExponentSet κ r0 r1 = range r1 ∪ (range r0).image (κ + ·) := by
  ext e
  simp only [mainExponentSet, mem_image, mem_univ, true_and, mem_union, mem_range, mainExponent]
  constructor
  · rintro ⟨j, rfl⟩
    have := j.isLt
    split_ifs with h
    · exact Or.inr ⟨j, h, rfl⟩
    · exact Or.inl (by omega)
  · rintro (h | ⟨α, hα, rfl⟩)
    · exact ⟨⟨r0 + e, by omega⟩, by simp⟩
    · exact ⟨⟨α, by omega⟩, by simp [hα]⟩

/-- `|E₀| = N`. -/
theorem card_mainExponentSet (hκ : r1 ≤ κ) : (mainExponentSet κ r0 r1).card = r0 + r1 := by
  rw [mainExponentSet, card_image_of_injective _ (mainExponent_injective hκ),
      card_univ, Fintype.card_fin]

/-- `∏_{e < e' ∈ E₀} (e' - e) = sf(r₁ - 1) sf(r₀ - 1) Π`. -/
theorem gapProd_mainExponentSet (hκ : r1 ≤ κ) :
    gapProd (mainExponentSet κ r0 r1) = superfactorial (r1 - 1) * superfactorial (r0 - 1) *
        piProd κ r0 r1 := by
  rw [mainExponentSet_eq, gapProd_union, gapProd_range, gapProd_image_add, gapProd_range]
  · rw [piProd, prod_comm, prod_image fun a _ b _ h => by simpa using h]
  · intro a ha b hb
    obtain ⟨α, -, rfl⟩ := mem_image.1 hb
    rw [mem_range] at ha
    omega

/-- `σ₀ · sf(N - 1) = G · Π`. -/
theorem sigma_mainExponentSet (hκ : r1 ≤ κ) :
    sigma (mainExponentSet κ r0 r1) * superfactorial (r0 + r1 - 1) = superfactorial (r0 - 1) *
        superfactorial (r1 - 1) * piProd κ r0 r1 := by
  have h := superfactorial_pos (r0 + r1 - 1)
  rw [sigma, card_mainExponentSet hκ, gapProd_mainExponentSet hκ, div_mul_cancel₀ _ (by positivity)]
  push_cast
  ring

/-- `σ(E₀) > 0`. -/
theorem sigma_mainExponentSet_pos : 0 < sigma (mainExponentSet κ r0 r1) :=
  div_pos (by exact_mod_cast gapProd_pos _) (by exact_mod_cast superfactorial_pos _)

/-- `C(a + b, 2) = C(a, 2) + C(b, 2) + a b`. -/
theorem add_choose_two (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := Nat.choose_succ_succ (a + b) 1
    have h2 := Nat.choose_succ_succ b 1
    rw [Nat.choose_one_right] at h1 h2
    norm_num at h1 h2
    rw [← add_assoc, h1, ih, h2]
    ring

/-- `Σ E₀ = C(r₁, 2) + r₀ κ + C(r₀, 2)`. -/
theorem sum_mainExponentSet (hκ : r1 ≤ κ) :
    ∑ e ∈ mainExponentSet κ r0 r1, e = r1.choose 2 + (r0 * κ + r0.choose 2) := by
  rw [mainExponentSet_eq, sum_union, sum_range_id, ← Nat.choose_two_right,
      sum_image fun a _ b _ h => by
    simpa using h, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id,
    ← Nat.choose_two_right]
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨α, -, rfl⟩ := mem_image.1 hb
  rw [mem_range] at ha
  omega

/-- `|μ₀| = r₀ (κ - r₁)`. -/
theorem muSize_mainExponentSet (hκ : r1 ≤ κ) :
    muSize (mainExponentSet κ r0 r1) = r0 * (κ - r1) := by
  rw [muSize, sum_mainExponentSet hκ, card_mainExponentSet hκ, add_choose_two, Nat.mul_sub]
  have : r0 * r1 ≤ r0 * κ := Nat.mul_le_mul_left _ hκ
  omega

/-- `2 C(n, 2) = n (n - 1)`. -/
theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- `|μ(F)| = r₁ (κ - r₁)` for `F = (κ + r₀ - 1) - E₀`. -/
theorem muSize_reflect (hr0 : 1 ≤ r0) (hr1 : 1 ≤ r1) (hκ : r1 ≤ κ) :
    muSize ((mainExponentSet κ r0 r1).image (κ + r0 - 1 - ·)) = r1 * (κ - r1) := by
  have hle : ∀ e ∈ mainExponentSet κ r0 r1, e ≤ κ + r0 - 1 := by
    intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    exact mainExponent_le hr0 hκ j
  have hinj : Set.InjOn (κ + r0 - 1 - ·) (mainExponentSet κ r0 r1) := fun a ha b hb h => by
    have := hle a ha
    have := hle b hb
    simp only at h
    omega
  have hsum : (∑ e ∈ (mainExponentSet κ r0 r1).image (κ + r0 - 1 - ·), e) +
      ∑ e ∈ mainExponentSet κ r0 r1, e =
      (r0 + r1) * (κ + r0 - 1) := by
    rw [sum_image hinj, ← sum_add_distrib, sum_congr rfl fun e he => Nat.sub_add_cancel
      (hle e he), sum_const, card_mainExponentSet hκ, smul_eq_mul]
  rw [muSize, card_image_of_injOn hinj, card_mainExponentSet hκ, add_choose_two]
  rw [sum_mainExponentSet hκ] at hsum
  obtain ⟨t, rfl⟩ : ∃ t, κ = r1 + t := ⟨κ - r1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, r0 = a + 1 := ⟨r0 - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r1 = b + 1 := ⟨r1 - 1, by omega⟩
  set X := ∑ e ∈ (mainExponentSet (b + 1 + t) (a + 1) (b + 1)).image
      (b + 1 + t + (a + 1) - 1 - ·), e
    with hX
  have h2 := two_mul_choose_two (b + 1)
  have h3 := two_mul_choose_two (a + 1)
  have e2 : b + 1 + t + (a + 1) - 1 = a + b + t + 1 := by omega
  rw [e2] at hsum
  rw [show b + 1 + t - (b + 1) = t by omega]
  simp only [Nat.add_sub_cancel] at h2 h3
  have h4 : 2 * X =
      2 * ((a + 1).choose 2 + (b + 1).choose 2 + (a + 1) * (b + 1) + (b + 1) * t) := by
    zify at hsum h2 h3 ⊢
    linear_combination 2 * hsum - 2 * h2 - 2 * h3
  omega

/-- Step 3: removing one exponent `e < r₁` from a set containing `κ, …, κ + r₀ - 1` multiplies
`σ` by at most `(N - 1)! / r₀! ≤ (N - 1) ^ (r₁ - 1)`. -/
theorem sigma_erase_le {E : Finset ℕ} {e : ℕ} (he : e ∈ E) (her : e < r1) (hκ : r1 ≤ κ)
    (hsub : ∀ α < r0, κ + α ∈ E) (hcard : E.card ≤ r0 + r1) (hr1 : 1 ≤ r1) :
    sigma (E.erase e) ≤ sigma E * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) := by
  have hins := sigma_insert (notMem_erase e E)
  rw [insert_erase he] at hins
  have hG : r0.factorial ≤ ∏ b ∈ E.erase e, gap e b := by
    calc r0.factorial = ∏ α ∈ range r0, (α + 1) := (prod_range_add_one_eq_factorial r0).symm
      _ ≤ ∏ α ∈ range r0, gap e (κ + α) := by
          refine prod_le_prod fun α _ => ?_
          unfold gap
          split_ifs <;> omega
      _ = ∏ b ∈ (range r0).image (κ + ·), gap e b := by
          rw [prod_image fun a _ b _ h => by simpa using h]
      _ ≤ ∏ b ∈ E.erase e, gap e b := by
          refine prod_le_prod_of_subset_of_one_le ?_ fun b hb _ => gap_pos ?_
          · intro b hb
            obtain ⟨α, hα, rfl⟩ := mem_image.1 hb
            rw [mem_range] at hα
            exact mem_erase.2 ⟨by omega, hsub α hα⟩
          · exact fun h => (mem_erase.1 hb).1 h.symm
  have hfact : (E.erase e).card.factorial ≤ r0.factorial * (r0 + r1 - 1) ^ (r1 - 1) := by
    have h1 : (E.erase e).card ≤ r0 + r1 - 1 := by
      rw [card_erase_of_mem he]
      omega
    have h2 := Nat.factorial_mul_descFactorial (show r1 - 1 ≤ r0 + r1 - 1 by omega)
    rw [show r0 + r1 - 1 - (r1 - 1) = r0 by omega] at h2
    calc (E.erase e).card.factorial ≤ (r0 + r1 - 1).factorial := Nat.factorial_le h1
      _ = r0.factorial * (r0 + r1 - 1).descFactorial (r1 - 1) := h2.symm
      _ ≤ r0.factorial * (r0 + r1 - 1) ^ (r1 - 1) :=
          Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hGpos : (0 : ℝ) < ∏ b ∈ E.erase e, (gap e b : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast lt_of_lt_of_le (Nat.factorial_pos r0) hG
  have hGr : (r0.factorial : ℝ) ≤ ∏ b ∈ E.erase e, (gap e b : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hG
  have hfr : ((E.erase e).card.factorial : ℝ) ≤
      r0.factorial * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) := by
    exact_mod_cast hfact
  have hs0 := sigma_nonneg E
  have hc0 : (0 : ℝ) ≤ ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hGpos
  rw [← hins]
  calc sigma E * ((E.erase e).card.factorial : ℝ)
      ≤ sigma E * (r0.factorial * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1)) :=
        mul_le_mul_of_nonneg_left hfr hs0
    _ ≤ sigma E * ((∏ b ∈ E.erase e, (gap e b : ℝ)) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGr hc0) hs0
    _ = _ := by ring

/-- Step 3, iterated: `σ(E_S) ≤ σ₀ ((N - 1) ^ (r₁ - 1)) ^ |S|` for `S` in the second block. -/
theorem sigma_compl_le (hr1 : 1 ≤ r1) (hκ : r1 ≤ κ) (T : Finset (Fin (r0 + r1)))
    (hT : T ⊆ secondBlock r0 (r0 + r1)) :
    sigma (Tᶜ.image (mainExponent κ r0)) ≤
      sigma (mainExponentSet κ r0 r1) * (((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1)) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [mainExponentSet]
  | insert t T ht ih =>
    have htb := hT (mem_insert_self t T)
    have hTb : T ⊆ secondBlock r0 (r0 + r1) := (subset_insert t T).trans hT
    rw [compl_insert, image_erase (mainExponent_injective hκ), card_insert_of_notMem ht, pow_succ]
    have hc0 : (0 : ℝ) ≤ ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) := by positivity
    refine (sigma_erase_le (r0 := r0) (mem_image_of_mem _ (mem_compl.2 ht))
      (mainExponent_lt_of_mem_secondBlock htb) hκ ?_ ?_ hr1).trans ?_
    · intro α hα
      refine mem_image.2 ⟨⟨α, by omega⟩, mem_compl.2 fun h => ?_, by simp [mainExponent, hα]⟩
      have := hTb h
      rw [secondBlock, mem_filter] at this
      exact absurd this.2 (by simp; omega)
    · calc (Tᶜ.image (mainExponent κ r0)).card ≤ Tᶜ.card := card_image_le
        _ ≤ (univ : Finset (Fin (r0 + r1))).card := card_le_univ _
        _ = r0 + r1 := by simp
    · calc sigma (Tᶜ.image (mainExponent κ r0)) * ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1)
          ≤ sigma (mainExponentSet κ r0 r1) * (((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1)) ^ T.card *
            ((r0 + r1 - 1 : ℕ) : ℝ) ^ (r1 - 1) := mul_le_mul_of_nonneg_right (ih hTb) hc0
        _ = _ := by ring

/-- `Σ S + |μ(E_S)| ≤ |μ₀| + |S| (N - 1)`. -/
theorem exp_compl_le (hκ : r1 ≤ κ) (T : Finset (Fin (r0 + r1))) :
    (∑ t ∈ T, mainExponent κ r0 t) + muSize (Tᶜ.image (mainExponent κ r0)) ≤
      muSize (mainExponentSet κ r0 r1) + T.card * (r0 + r1 - 1) := by
  have hinj := mainExponent_injective (κ := κ) (r0 := r0) (r1 := r1) hκ
  have h1 : (∑ t ∈ T, mainExponent κ r0 t) + ∑ e ∈ Tᶜ.image (mainExponent κ r0), e =
      ∑ e ∈ mainExponentSet κ r0 r1, e := by
    rw [sum_image fun a _ b _ h => hinj h, sum_add_sum_compl, mainExponentSet,
      sum_image fun a _ b _ h => hinj h]
  have hc : (Tᶜ.image (mainExponent κ r0)).card = r0 + r1 - T.card := by
    rw [card_image_of_injective _ hinj, card_compl, Fintype.card_fin]
  have hT : T.card ≤ r0 + r1 := by
    simpa using card_le_univ T
  have h2 := choose_two_le_sum (Tᶜ.image (mainExponent κ r0))
  have h3 := choose_two_le_sum (mainExponentSet κ r0 r1)
  have h4 := choose_two_le_sub_add (r0 + r1) T.card hT
  rw [hc] at h2
  rw [card_mainExponentSet hκ] at h3
  unfold muSize
  rw [hc, card_mainExponentSet hκ]
  omega

end LargePrimeGaps
