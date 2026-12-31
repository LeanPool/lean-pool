/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MarmorPathFamilies.Moments
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

/-!
# Hypermetric: Elimination of the Indefinite Regime (`2|d| > a`)

Using Lemma 2 (`hypermetric_bound`), this module rules out every extremal family
with `n ≥ 3`, `n ≠ 5`, and `2|d| > a` (where `a = k - l₂` and `d = l₁ - l₂`):

1. `two_d_le_a`: evaluating Lemma 2 at `c = 0` and `(1, -1, 1, 0, …)` gives `2d ≤ a`,
   forcing `d = -e` with `e ≥ 1` and `2e ≥ a + 1`.
2. `three_a_sub_two_d_le_n`: evaluating Lemma 2 at `c = 1` and `(1, 1, 1, 0, …)`
   yields `3a - 2d ≤ n` (i.e. `n ≥ 3a + 2e` when `d = -e`).
3. `block_inequality`: evaluating Lemma 2 at `c = 0` and the separated block vector
   `w^(r) = (1, …, 1, 0, -1, …, -1, 0, …)` (`r + 1` ones, one zero, `r` minus-ones)
   yields `r a ≥ (2r - 1) e` whenever `1 ≤ r` and `2r + 2 ≤ n`.
4. `no_exceptional_large_ratio`: setting `r = a` forces `a = e = 1`, hence `n ≥ 5`;
   since `n ≠ 5`, we have `n ≥ 6`, and setting `r = 2` gives `2 ≥ 3`, contradiction.
-/

@[expose] public section

namespace MarmorQ51

/-! ## Finite-Support and Interval Summation Helpers -/

private lemma sum_eq_add_three {m : ℕ} (hm : 3 ≤ m) (g : Fin m → ℤ)
    (h0 : ∀ i : Fin m, 3 ≤ i.val → g i = 0) :
    ∑ i : Fin m, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ := by
  let s : Finset (Fin m) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  have hsub : ∑ i ∈ s, g i = ∑ i : Fin m, g i := by
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_
    apply h0 i
    by_contra hlt
    have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
      rcases i with ⟨v, hv⟩
      simp only at hlt
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    exact hi (by simp [s, this])
  rw [← hsub]
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  simp [s, h01, h02, h12, add_assoc]

private lemma sum_eq_add_two {m : ℕ} (hm : 2 ≤ m) (g : Fin m → ℤ)
    (h0 : ∀ i : Fin m, 2 ≤ i.val → g i = 0) :
    ∑ i : Fin m, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
  let s : Finset (Fin m) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hsub : ∑ i ∈ s, g i = ∑ i : Fin m, g i := by
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_
    apply h0 i
    by_contra hlt
    have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      rcases i with ⟨v, hv⟩
      simp only at hlt
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> simp
    exact hi (by simp [s, this])
  rw [← hsub]
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  simp [s, h01]

private lemma sum_indicator_Ico (n lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    (∑ i : Fin n, if lo ≤ i.val ∧ i.val < hi then (1 : ℤ) else 0) = (hi : ℤ) - (lo : ℤ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun i : Fin n => lo ≤ i.val ∧ i.val < hi).card = hi - lo := by
    rw [← Nat.card_Ico lo hi]
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Finset.mem_Ico.mpr hmem
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro v hv
      rw [Finset.mem_Ico] at hv
      refine ⟨⟨v, by omega⟩, ?_, rfl⟩
      simp [hv]
  rw [hcard]
  omega

/-! ## Test-Vector Inequalities -/

/-- Applying Lemma 2 with `c = 0` and `w = (1, -1, 1, 0, …)` yields `2d ≤ a`. -/
theorem two_d_le_a {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 3 ≤ n) (hA : IsExtremalFamily n k l₁ l₂ A) :
    2 * ((l₁ : ℤ) - (l₂ : ℤ)) ≤ (k : ℤ) - (l₂ : ℤ) := by
  let w : Fin n → ℤ := fun i =>
    if i.val = 0 then 1 else if i.val = 1 then -1 else if i.val = 2 then 1 else 0
  have hS : weightSum w = 2 * 0 + 1 := by
    unfold weightSum
    rw [sum_eq_add_three hn w (fun i hi => by dsimp only [w]; omega)]
    norm_num [w]
  have hsq : (∑ i : Fin n, w i ^ 2) = 3 := by
    rw [sum_eq_add_three hn (fun i => w i ^ 2)
      (fun i hi => by dsimp only [w]; split_ifs <;> omega)]
    norm_num [w]
  have hadj : adjSum w = -2 := by
    unfold adjSum
    rw [sum_eq_add_two (by omega)
      (fun t : Fin (n - 1) => w ⟨t.val, by omega⟩ * w ⟨t.val + 1, by omega⟩)
      (fun t ht => by
        have h0 : w ⟨t.val + 1, by omega⟩ = 0 := by
          simp [w, show t.val + 1 ≠ 2 by omega]
          omega
        rw [h0, mul_zero])]
    norm_num [w]
  have hbound := hypermetric_bound hA 0 w hS
  rw [pathQuad, hsq, hadj] at hbound
  linarith

/-- Applying Lemma 2 with `c = 1` and `w = (1, 1, 1, 0, …)` yields `3a - 2d ≤ n`
(i.e. `n ≥ 3a + 2e` when `d = -e`). -/
theorem three_a_sub_two_d_le_n {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 3 ≤ n) (hA : IsExtremalFamily n k l₁ l₂ A) :
    3 * ((k : ℤ) - (l₂ : ℤ)) - 2 * ((l₁ : ℤ) - (l₂ : ℤ)) ≤ (n : ℤ) := by
  let w : Fin n → ℤ := fun i => if i.val < 3 then 1 else 0
  have hS : weightSum w = 2 * 1 + 1 := by
    unfold weightSum
    rw [sum_eq_add_three hn w (fun i hi => by dsimp only [w]; split_ifs <;> omega)]
    norm_num [w]
  have hsq : (∑ i : Fin n, w i ^ 2) = 3 := by
    rw [sum_eq_add_three hn (fun i => w i ^ 2)
      (fun i hi => by dsimp only [w]; split_ifs <;> omega)]
    norm_num [w]
  have hadj : adjSum w = 2 := by
    unfold adjSum
    rw [sum_eq_add_two (by omega)
      (fun t : Fin (n - 1) => w ⟨t.val, by omega⟩ * w ⟨t.val + 1, by omega⟩)
      (fun t ht => by dsimp only [w]; split_ifs <;> omega)]
    norm_num [w]
  have hbound := hypermetric_bound hA 1 w hS
  rw [pathQuad, hsq, hadj] at hbound
  linarith

/-- Separated block vector `w^(r) = (1^{r+1}, 0, (-1)^r, 0, …)` of length `n`. -/
def blockVec (n r : ℕ) (i : Fin n) : ℤ :=
  if i.val < r + 1 then 1
  else if i.val = r + 1 then 0
  else if i.val < 2 * r + 2 then -1
  else 0

/-- Applying Lemma 2 with `c = 0` and `blockVec n r` yields `r a + (2r - 1) d ≥ 0`
(i.e. `r a ≥ (2r - 1) e` for `d = -e`) whenever `1 ≤ r` and `2r + 2 ≤ n`. -/
theorem block_inequality {n k l₁ l₂ r : ℕ} {A : Fin n → Finset (Fin n)}
    (hr : 1 ≤ r) (hrn : 2 * r + 2 ≤ n) (hA : IsExtremalFamily n k l₁ l₂ A) :
    0 ≤ (r : ℤ) * ((k : ℤ) - (l₂ : ℤ)) + (2 * (r : ℤ) - 1) * ((l₁ : ℤ) - (l₂ : ℤ)) := by
  have hS : weightSum (blockVec n r) = 2 * 0 + 1 := by
    unfold weightSum
    have hrew : ∀ i : Fin n,
        blockVec n r i =
          (if 0 ≤ i.val ∧ i.val < r + 1 then (1 : ℤ) else 0) -
          (if r + 2 ≤ i.val ∧ i.val < 2 * r + 2 then (1 : ℤ) else 0) := by
      intro i
      unfold blockVec
      split_ifs <;> omega
    simp_rw [hrew, Finset.sum_sub_distrib]
    rw [sum_indicator_Ico n 0 (r + 1) (by omega) (by omega),
        sum_indicator_Ico n (r + 2) (2 * r + 2) (by omega) (by omega)]
    push_cast
    ring
  have hsq : (∑ i : Fin n, blockVec n r i ^ 2) = 2 * (r : ℤ) + 1 := by
    have hrew : ∀ i : Fin n,
        blockVec n r i ^ 2 =
          (if 0 ≤ i.val ∧ i.val < r + 1 then (1 : ℤ) else 0) +
          (if r + 2 ≤ i.val ∧ i.val < 2 * r + 2 then (1 : ℤ) else 0) := by
      intro i
      unfold blockVec
      split_ifs <;> omega
    simp_rw [hrew, Finset.sum_add_distrib]
    rw [sum_indicator_Ico n 0 (r + 1) (by omega) (by omega),
        sum_indicator_Ico n (r + 2) (2 * r + 2) (by omega) (by omega)]
    push_cast
    ring
  have hadj : adjSum (blockVec n r) = 2 * (r : ℤ) - 1 := by
    unfold adjSum
    have hrew : ∀ t : Fin (n - 1),
        blockVec n r ⟨t.val, by omega⟩ * blockVec n r ⟨t.val + 1, by omega⟩ =
          (if 0 ≤ t.val ∧ t.val < r then (1 : ℤ) else 0) +
          (if r + 2 ≤ t.val ∧ t.val < 2 * r + 1 then (1 : ℤ) else 0) := by
      intro t
      simp only [blockVec]
      split_ifs <;> omega
    simp_rw [hrew, Finset.sum_add_distrib]
    rw [sum_indicator_Ico (n - 1) 0 r (by omega) (by omega),
        sum_indicator_Ico (n - 1) (r + 2) (2 * r + 1) (by omega) (by omega)]
    push_cast
    ring
  have hbound := hypermetric_bound hA 0 (blockVec n r) hS
  rw [pathQuad, hsq, hadj] at hbound
  linarith

/-! ## Elimination of the Indefinite Regime -/

/-- No extremal `k`-uniform `(l₁, l₂)`-intersecting family on `n ≥ 3` points with `n ≠ 5`
can lie in the regime `2|d| > a`. -/
theorem no_exceptional_large_ratio {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 3 ≤ n) (hn5 : n ≠ 5) (hA : IsExtremalFamily n k l₁ l₂ A)
    (ha : 1 ≤ (k : ℤ) - (l₂ : ℤ))
    (hlarge : (k : ℤ) - (l₂ : ℤ) < 2 * |(l₁ : ℤ) - (l₂ : ℤ)|) :
    False := by
  set a : ℤ := (k : ℤ) - (l₂ : ℤ)
  set d : ℤ := (l₁ : ℤ) - (l₂ : ℤ)
  have h2d : 2 * d ≤ a := two_d_le_a hn hA
  have hd_neg : d < 0 := by
    by_contra hge
    push Not at hge
    rw [abs_of_nonneg hge] at hlarge
    linarith
  set e : ℤ := -d
  have he : 1 ≤ e := by omega
  have h2e : a + 1 ≤ 2 * e := by
    rw [abs_of_neg hd_neg] at hlarge
    omega
  have hn_lb : 3 * a + 2 * e ≤ (n : ℤ) := by
    have h := three_a_sub_two_d_le_n hn hA
    linarith
  -- Apply `block_inequality` with `r = a` to force `a = 1` and `e = 1`.
  have hra_le : 2 * a.toNat + 2 ≤ n := by omega
  have hba := block_inequality (r := a.toNat) (by omega) hra_le hA
  have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
  rw [ha_cast] at hba
  have ha_sq : (2 * a - 1) * e ≤ a * a := by
    have hba' : 0 ≤ a * a + (2 * a - 1) * (-e) := by
      simpa only [a, d, e, neg_neg] using hba
    linarith
  have ha_eq : a = 1 := by nlinarith
  have he_eq : e = 1 := by nlinarith
  -- Then `n ≥ 5`, and `n ≠ 5` forces `n ≥ 6`, contradicting `block_inequality` at `r = 2`.
  have hn6 : 6 ≤ n := by omega
  have hb2 := block_inequality (r := 2) (by omega) (by omega) hA
  norm_num at hb2
  linarith

end MarmorQ51
