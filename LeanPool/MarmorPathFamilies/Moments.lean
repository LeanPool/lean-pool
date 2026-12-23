/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MarmorPathFamilies.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Moments: Incidence Forms, Parameter Bounds, and Discrete Hypermetric Bound

This module establishes the shared algebraic foundation for the resolution of
Marmor's Question 5.1 (`arXiv:2210.11858`, Section 5.1):

- **Definitions:** the coordinate sum `weightSum`, the point-incidence sum
  `incidenceSum`, the path adjacent-pair sum `adjSum`, and the tridiagonal
  path quadratic form `pathQuad`.
- **Elementary parameter bounds (`param_bounds`):** any extremal family with
  `n ≥ 3` and `l₁ ≠ l₂` satisfies `a := k - l₂ ≥ 1`, `2a ≤ n`, and `d := l₁ - l₂ ≠ 0`.
- **Fundamental moments (`sum_incidenceSum`, `sum_incidenceSum_sq`):** double counting
  yields `∑_x f_w(x) = k · S(w)` and `∑_x f_w(x)^2 = q(w) + l₂ · S(w)^2` over any
  commutative ring.
- **Discrete hypermetric bound (`hypermetric_bound`, Lemma 2):** for any integer `c`
  and integer weight vector `w` with `S(w) = 2c + 1`, we have
  `q(w) + c(c + 1)n ≥ (2c + 1)^2 a`.
-/

@[expose] public section

namespace MarmorQ51

/-! ## Core Forms -/

/-- Sum of coordinates `S(w) = ∑_{i=0}^{n-1} w_i`. -/
def weightSum {R : Type*} [AddCommMonoid R] {n : ℕ} (w : Fin n → R) : R :=
  ∑ i : Fin n, w i

/-- Point-incidence sum `f_w(x) = ∑_{i : x ∈ A_i} w_i`. -/
def incidenceSum {R : Type*} [AddCommMonoid R] {n : ℕ}
    (A : Fin n → Finset (Fin n)) (w : Fin n → R) (x : Fin n) : R :=
  ∑ i : Fin n, if x ∈ A i then w i else 0

/-- Adjacent-pair product sum `∑_{t=0}^{n-2} w_t w_{t+1}` along the path `P_n`. -/
def adjSum {R : Type*} [CommRing R] {n : ℕ} (w : Fin n → R) : R :=
  ∑ t : Fin (n - 1), w ⟨t.val, by omega⟩ * w ⟨t.val + 1, by omega⟩

/-- Tridiagonal path quadratic form `q(w) = a ∑ w_i^2 + 2 d ∑_{t=0}^{n-2} w_t w_{t+1}`. -/
def pathQuad {R : Type*} [CommRing R] {n : ℕ} (a d : R) (w : Fin n → R) : R :=
  a * (∑ i : Fin n, w i ^ 2) + 2 * d * adjSum w

/-! ## Elementary Parameter Bounds -/

/-- In an extremal `k`-uniform `(l₁, l₂)`-intersecting family on `n ≥ 3` points with
`l₁ ≠ l₂`, the shifted parameters `a = k - l₂` and `d = l₁ - l₂` satisfy
`1 ≤ a`, `2a ≤ n`, `1 ≤ k`, and `d ≠ 0`. -/
theorem param_bounds {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hn : 3 ≤ n) (hl : l₁ ≠ l₂) (hA : IsExtremalFamily n k l₁ l₂ A) :
    1 ≤ (k : ℤ) - (l₂ : ℤ) ∧
    2 * ((k : ℤ) - (l₂ : ℤ)) ≤ (n : ℤ) ∧
    1 ≤ k ∧
    (l₁ : ℤ) - (l₂ : ℤ) ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hi₀₂ : i₀ ≠ i₂ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₂] at this
  have hinter : (A i₀ ∩ A i₂).card = l₂ := by
    have h := hA.2.2 i₀ i₂ hi₀₂
    simpa [i₀, i₂] using h
  have hle : l₂ ≤ k := by
    rw [← hinter, ← hA.2.1 i₀]
    exact Finset.card_le_card Finset.inter_subset_left
  have hlt : l₂ < k := by
    rcases lt_or_eq_of_le hle with h | heq
    · exact h
    · exfalso
      have hsub : A i₀ ∩ A i₂ = A i₀ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hinter, hA.2.1 i₀, heq])
      have hsub2 : A i₀ ⊆ A i₂ := by
        rw [← hsub]
        exact Finset.inter_subset_right
      have heqA : A i₀ = A i₂ :=
        Finset.eq_of_subset_of_card_le hsub2 (by rw [hA.2.1 i₀, hA.2.1 i₂])
      exact hi₀₂ (hA.1 heqA)
  have hunion : (A i₀ ∪ A i₂).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (A i₀ ∪ A i₂)
  have hinc : (A i₀ ∪ A i₂).card + (A i₀ ∩ A i₂).card = (A i₀).card + (A i₂).card :=
    Finset.card_union_add_card_inter (A i₀) (A i₂)
  rw [hinter, hA.2.1 i₀, hA.2.1 i₂] at hinc
  omega

/-! ## Fundamental Moment Identities -/

/-- First moment identity: summing the point-incidence function `f_w` over all `x ∈ Fin n`
gives `k · S(w)`. -/
theorem sum_incidenceSum {R : Type*} [CommRing R] {n k l₁ l₂ : ℕ}
    {A : Fin n → Finset (Fin n)} (hA : IsExtremalFamily n k l₁ l₂ A) (w : Fin n → R) :
    ∑ x : Fin n, incidenceSum A w x = (k : R) * weightSum w := by
  unfold incidenceSum weightSum
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (Finset.univ.filter fun x : Fin n => x ∈ A i) = A i := by
    ext x
    simp
  rw [hfilt, hA.2.1 i]

private lemma sum_ite_succ_eq_adjSum {R : Type*} [CommRing R] {n : ℕ}
    (d : R) (w : Fin n → R) :
    (∑ i : Fin n, ∑ j : Fin n,
      (if (i : ℕ) + 1 = (j : ℕ) then d else 0) * (w i * w j)) = d * adjSum w := by
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, (if (i : ℕ) + 1 = (j : ℕ) then d else 0) * (w i * w j)) =
        if h : i.val + 1 < n then d * (w i * w ⟨i.val + 1, h⟩) else 0 := by
    intro i
    by_cases h : i.val + 1 < n
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
      · simp
      · intro j _ hj
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun heq => hj (Fin.ext heq.symm)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
      simp [hne]
  simp_rw [hinner]
  unfold adjSum
  rw [Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n => i.val + 1 < n) Finset.univ)]
  · refine Finset.sum_bij (fun i hi => ⟨i.val, by simp at hi; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa [Fin.ext_iff] using heq)
    · intro t _
      refine ⟨⟨t.val, by omega⟩, by simp; omega, ?_⟩
      exact Fin.ext rfl
    · intro i hi
      have hlt : i.val + 1 < n := by simpa using hi
      simp [hlt]
  · intro i _ hnot
    have hlt : ¬ i.val + 1 < n := by simpa using hnot
    simp [hlt]

/-- Second moment identity: `∑_x f_w(x)^2 = q(w) + l₂ · S(w)^2` for any weight vector `w`
over any commutative ring `R`. -/
theorem sum_incidenceSum_sq {R : Type*} [CommRing R] {n k l₁ l₂ : ℕ}
    {A : Fin n → Finset (Fin n)} (hA : IsExtremalFamily n k l₁ l₂ A) (w : Fin n → R) :
    ∑ x : Fin n, incidenceSum A w x ^ 2 =
      pathQuad ((k : R) - (l₂ : R)) ((l₁ : R) - (l₂ : R)) w + (l₂ : R) * weightSum w ^ 2 := by
  let a : R := (k : R) - (l₂ : R)
  let d : R := (l₁ : R) - (l₂ : R)
  have hstep1 :
      ∑ x : Fin n, incidenceSum A w x ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ((A i ∩ A j).card : R) * (w i * w j) := by
    calc
      ∑ x : Fin n, incidenceSum A w x ^ 2
          = ∑ x : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              (if x ∈ A i then w i else 0) * (if x ∈ A j then w j else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [sq, incidenceSum, Finset.sum_mul_sum]
      _ = ∑ i : Fin n, ∑ x : Fin n, ∑ j : Fin n,
              (if x ∈ A i then w i else 0) * (if x ∈ A j then w j else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin n,
              (if x ∈ A i then w i else 0) * (if x ∈ A j then w j else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ((A i ∩ A j).card : R) * (w i * w j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hx : ∀ x : Fin n,
                (if x ∈ A i then w i else 0) * (if x ∈ A j then w j else 0) =
                  if x ∈ A i ∩ A j then w i * w j else 0 := by
              intro x
              by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
            simp_rw [hx]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hfilt : (Finset.univ.filter fun x : Fin n => x ∈ A i ∩ A j) = A i ∩ A j := by
              ext x; simp
            rw [hfilt]
  have hcard : ∀ i j : Fin n,
      ((A i ∩ A j).card : R) =
        (l₂ : R) +
        (if i = j then a else 0) +
        (if (i : ℕ) + 1 = (j : ℕ) then d else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then d else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [a, hA.2.1 i]
    · have hp := hA.2.2 i j hij
      by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
      · have h2 : ¬ (j : ℕ) + 1 = (i : ℕ) := by omega
        simp [hp, hij, h1, h2, d]
      · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
        · simp [hp, hij, h1, h2, d]
        · simp [hp, hij, h1, h2]
  rw [hstep1]
  simp_rw [hcard, add_mul, Finset.sum_add_distrib]
  have hS : (∑ i : Fin n, ∑ j : Fin n, (l₂ : R) * (w i * w j)) =
      (l₂ : R) * weightSum w ^ 2 := by
    rw [sq, weightSum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, (if i = j then a else 0) * (w i * w j)) =
      a * ∑ i : Fin n, w i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hadj1 : (∑ i : Fin n, ∑ j : Fin n,
      (if (i : ℕ) + 1 = (j : ℕ) then d else 0) * (w i * w j)) = d * adjSum w :=
    sum_ite_succ_eq_adjSum d w
  have hadj2 : (∑ i : Fin n, ∑ j : Fin n,
      (if (j : ℕ) + 1 = (i : ℕ) then d else 0) * (w i * w j)) = d * adjSum w := by
    rw [Finset.sum_comm]
    have hcomm : ∀ j i : Fin n,
        (if (j : ℕ) + 1 = (i : ℕ) then d else 0) * (w i * w j) =
          (if (j : ℕ) + 1 = (i : ℕ) then d else 0) * (w j * w i) :=
      fun j i => by rw [mul_comm (w i) (w j)]
    simp_rw [hcomm]
    exact sum_ite_succ_eq_adjSum d w
  rw [hS, hdiag, hadj1, hadj2, pathQuad]
  dsimp only [a, d]
  ring

/-! ## Lemma 2: Discrete Hypermetric Bound -/

/-- **Lemma 2 (Discrete hypermetric bound):** for every integer `c` and integer weight
vector `w : Fin n → ℤ` with odd coordinate sum `S(w) = 2c + 1`, integrality of `f_w(x)`
implies `(f_w(x) - c)(f_w(x) - c - 1) ≥ 0` at every point `x`, yielding
`q(w) + c(c + 1)n ≥ (2c + 1)^2 a`. -/
theorem hypermetric_bound {n k l₁ l₂ : ℕ} {A : Fin n → Finset (Fin n)}
    (hA : IsExtremalFamily n k l₁ l₂ A) (c : ℤ) (w : Fin n → ℤ)
    (hS : weightSum w = 2 * c + 1) :
    (2 * c + 1) ^ 2 * ((k : ℤ) - (l₂ : ℤ)) ≤
      pathQuad ((k : ℤ) - (l₂ : ℤ)) ((l₁ : ℤ) - (l₂ : ℤ)) w + c * (c + 1) * (n : ℤ) := by
  have hpt : ∀ x : Fin n,
      (0 : ℤ) ≤ incidenceSum A w x ^ 2 - (2 * c + 1) * incidenceSum A w x + c * (c + 1) := by
    intro x
    have hprod : (0 : ℤ) ≤ (incidenceSum A w x - c) * (incidenceSum A w x - c - 1) := by
      by_cases hx : incidenceSum A w x ≤ c
      · nlinarith
      · have hx' : c + 1 ≤ incidenceSum A w x := by omega
        nlinarith
    linarith
  have hsum : (0 : ℤ) ≤ ∑ x : Fin n,
      (incidenceSum A w x ^ 2 - (2 * c + 1) * incidenceSum A w x + c * (c + 1)) :=
    Finset.sum_nonneg fun x _ => hpt x
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_incidenceSum hA w, sum_incidenceSum_sq hA w, hS] at hsum
  nlinarith

end MarmorQ51
