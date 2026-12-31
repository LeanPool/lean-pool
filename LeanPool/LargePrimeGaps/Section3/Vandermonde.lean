/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
public import Mathlib.RingTheory.Binomial

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Vandermonde
public import LeanPool.LargePrimeGaps.Section2.Mass

/-!
# Exponent sets, `σ(E)` and Vandermonde products (§3.1)

For a finite set `E ⊆ ℕ` of size `n` the paper puts `σ(E) = ∏_{e < e' ∈ E} (e' - e) / sf(n - 1)`
(`sigma`) and `|μ(E)| = Σ E - n(n-1)/2` (`muSize`); `V(x) = ∏_{i < j} |x_j - x_i|` is the
Vandermonde product (`vandermondeProd`) and `[x_i ^ e_j]` the generalised Vandermonde matrix
(`genVandermonde`).

Proved here: the combinatorics of `σ` used in Theorem 3.3 (removing one exponent, splitting a set
into two blocks, translation, reflection, `Σ E ≥ C(n, 2)`), the monotonicity `V(x ∘ ρ) ≤ V(x)`
for nodes at mutual distance `≥ 1`, and the change from the monomial basis to the binomial basis
`C(x, a)` (`descCoeffMat`), which is used for Lemma 3.1 and Lemma 3.2.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Matrix

/-- `|a - b|` on `ℕ`. -/
def gap (a b : ℕ) : ℕ := if a < b then b - a else a - b

/-- `∏_{a < b ∈ E} (b - a)`. -/
def gapProd (E : Finset ℕ) : ℕ := ∏ a ∈ E, ∏ b ∈ E with a < b, (b - a)

/-- `σ(E) = ∏_{e < e' ∈ E} (e' - e) / sf(|E| - 1)`. -/
noncomputable def sigma (E : Finset ℕ) : ℝ := (gapProd E : ℝ) / (superfactorial (E.card - 1) : ℝ)

/-- `|μ(E)| = Σ E - |E| (|E| - 1) / 2`. -/
def muSize (E : Finset ℕ) : ℕ := (∑ e ∈ E, e) - E.card.choose 2

/-- The Vandermonde product `V(x) = ∏_{i < j} |x j - x i|` of the paper. -/
noncomputable def vandermondeProd {n : ℕ} (x : Fin n → ℝ) : ℝ := ∏ i, ∏ j with i < j, |x j - x i|

/-- The generalised Vandermonde matrix `[x i ^ e j]`. -/
noncomputable def genVandermonde {n : ℕ} (x : Fin n → ℝ) (e : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => x i ^ e j

/-! ### `gapProd` -/

/-- `|a - b| > 0` for `a ≠ b`. -/
theorem gap_pos {a b : ℕ} (h : a ≠ b) : 0 < gap a b := by
  unfold gap
  split_ifs <;> omega

/-- `∏_{a < b ∈ E} (b - a) > 0`. -/
theorem gapProd_pos (E : Finset ℕ) : 0 < gapProd E :=
  prod_pos fun a _ => prod_pos fun b hb => by
    rw [mem_filter] at hb
    omega

/-- Inserting a new element `a` multiplies `gapProd` by `∏_{b ∈ E} |a - b|`. -/
theorem gapProd_insert {a : ℕ} {E : Finset ℕ} (ha : a ∉ E) :
    gapProd (insert a E) = gapProd E * ∏ b ∈ E, gap a b := by
  unfold gapProd gap
  rw [prod_insert ha, filter_insert]
  simp only [lt_irrefl, ↓reduceIte]
  have h1 : ∀ x ∈ E, ∏ b ∈ insert a E with x < b, (b - x) =
      (if x < a then a - x else 1) * ∏ b ∈ E with x < b, (b - x) := by
    intro x hx
    rw [filter_insert]
    split_ifs with h
    · rw [prod_insert (fun h' => ha (mem_filter.1 h').1)]
    · rw [one_mul]
  rw [prod_congr rfl h1, prod_mul_distrib, prod_ite, prod_const_one, mul_one]
  have h2 : ∏ b ∈ E, (if a < b then b - a else a - b) =
      (∏ b ∈ E with a < b, (b - a)) * ∏ x ∈ E with x < a, (a - x) := by
    rw [prod_ite]
    congr 1
    refine prod_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, lt_of_le_of_ne (not_lt.1 h) fun h' => ha (h' ▸ hx)⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, not_lt.2 h.le⟩
  rw [h2]
  ring

/-- `gapProd {0, …, n - 1} = sf(n - 1)`. -/
theorem gapProd_range (n : ℕ) : gapProd (range n) = superfactorial (n - 1) := by
  induction n with
  | zero => simp [gapProd, superfactorial]
  | succ n ih =>
    rw [range_add_one, gapProd_insert notMem_range_self, ih, Nat.add_sub_cancel,
      superfactorial_eq_pred_mul n]
    congr 1
    rw [← prod_range_sub]
    refine prod_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    simp [gap, show ¬n < b by omega]

/-- Splitting `gapProd` along two blocks `A < B`. -/
theorem gapProd_union {A B : Finset ℕ} (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    gapProd (A ∪ B) = gapProd A * gapProd B * ∏ a ∈ A, ∏ b ∈ B, (b - a) := by
  have hdisj : Disjoint A B := disjoint_left.2 fun x hA hB => lt_irrefl x (hAB x hA x hB)
  unfold gapProd
  rw [prod_union hdisj]
  have hA : ∀ a ∈ A, ∏ b ∈ A ∪ B with a < b, (b - a) =
      (∏ b ∈ A with a < b, (b - a)) * ∏ b ∈ B, (b - a) := by
    intro a ha
    rw [filter_union, prod_union (disjoint_filter_filter hdisj)]
    rw [filter_true_of_mem fun b hb => hAB a ha b hb]
  have hB : ∀ a ∈ B, ∏ b ∈ A ∪ B with a < b, (b - a) = ∏ b ∈ B with a < b, (b - a) := by
    intro a ha
    rw [filter_union, prod_union (disjoint_filter_filter hdisj)]
    have : A.filter (a < ·) = ∅ := by
      ext b
      simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
      exact fun hb => (hAB b hb a ha).le
    rw [this, prod_empty, one_mul]
  rw [prod_congr rfl hA, prod_congr rfl hB, prod_mul_distrib]
  ring

/-- Translation does not change `gapProd`. -/
theorem gapProd_image_add (c : ℕ) (E : Finset ℕ) : gapProd (E.image (c + ·)) = gapProd E := by
  have hinj : Function.Injective (c + ·) := fun a b h => by simpa using h
  unfold gapProd
  rw [prod_image fun a _ b _ h => hinj h]
  refine prod_congr rfl fun a _ => ?_
  rw [filter_image, prod_image fun a _ b _ h => hinj h]
  refine prod_congr ?_ fun b _ => Nat.add_sub_add_left _ _ _
  ext b
  simp

/-- Reflection `e ↦ c - e` does not change `gapProd`. -/
theorem gapProd_image_sub {c : ℕ} {E : Finset ℕ} (hE : ∀ e ∈ E, e ≤ c) :
    gapProd (E.image (c - ·)) = gapProd E := by
  have hinj : Set.InjOn (c - ·) E := fun a ha b hb h => by
    have := hE a ha
    have := hE b hb
    simp only at h
    omega
  unfold gapProd
  rw [prod_image hinj]
  have h1 : ∀ a ∈ E, ∏ b ∈ E.image (c - ·) with c - a < b, (b - (c - a)) =
      ∏ b ∈ E with b < a, (a - b) := by
    intro a ha
    rw [filter_image, prod_image fun x hx y hy h => hinj (mem_filter.1 hx).1
      (mem_filter.1 hy).1 h]
    refine prod_congr ?_ fun b hb => ?_
    · ext b
      simp only [mem_filter, and_congr_right_iff]
      intro hb
      have := hE a ha
      have := hE b hb
      omega
    · have := hE a ha
      have := hE b (mem_filter.1 hb).1
      omega
  rw [prod_congr rfl h1]
  exact prod_comm' fun a b => by simp only [mem_filter]; tauto

/-! ### `σ` -/

/-- `σ(E) ≥ 0`. -/
theorem sigma_nonneg (E : Finset ℕ) : 0 ≤ sigma E :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Removing one exponent: `σ(insert a E) · |E|! = σ(E) · ∏_{b ∈ E} |a - b|`. -/
theorem sigma_insert {a : ℕ} {E : Finset ℕ} (ha : a ∉ E) :
    sigma (insert a E) * (E.card.factorial : ℝ) = sigma E * ∏ b ∈ E, (gap a b : ℝ) := by
  unfold sigma
  rw [card_insert_of_notMem ha, Nat.add_sub_cancel, gapProd_insert ha,
      superfactorial_eq_pred_mul E.card]
  have h1 : (0 : ℝ) < superfactorial (E.card - 1) := by exact_mod_cast superfactorial_pos _
  have h2 : (0 : ℝ) < E.card.factorial := by exact_mod_cast Nat.factorial_pos _
  push_cast
  field_simp

/-- Reflection `e ↦ c - e` does not change `σ`. -/
theorem sigma_image_sub {c : ℕ} {E : Finset ℕ} (hE : ∀ e ∈ E, e ≤ c) :
    sigma (E.image (c - ·)) = sigma E := by
  unfold sigma
  rw [gapProd_image_sub hE, card_image_of_injOn fun a ha b hb h => by
    have := hE a ha
    have := hE b hb
    omega]

/-! ### Exponent sums -/

/-- `n` distinct naturals have sum at least `C(n, 2)`. -/
theorem choose_two_le_sum (E : Finset ℕ) : E.card.choose 2 ≤ ∑ e ∈ E, e := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hcard : s.card ≤ a := by
      calc s.card ≤ (range a).card := card_le_card fun x hx => mem_range.2 (hlt x hx)
        _ = a := card_range a
    have h2 := Nat.choose_succ_succ s.card 1
    rw [Nat.choose_one_right] at h2
    norm_num at h2
    rw [sum_insert ha, card_insert_of_notMem ha, h2]
    omega

/-- `C(N, 2) ≤ C(N - k, 2) + k (N - 1)` for `k ≤ N`. -/
theorem choose_two_le_sub_add (N k : ℕ) (hk : k ≤ N) :
    N.choose 2 ≤ (N - k).choose 2 + k * (N - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    obtain ⟨a, rfl⟩ : ∃ a, N = a + (k + 1) := ⟨N - (k + 1), by omega⟩
    have e1 : a + (k + 1) - k = a + 1 := by omega
    have e2 : a + (k + 1) - (k + 1) = a := by omega
    rw [e1, Nat.choose_succ_succ, Nat.choose_one_right] at h
    rw [e2]
    have e3 : a + (k + 1) - 1 = a + k := by omega
    rw [e3] at h ⊢
    nlinarith

/-! ### Vandermonde products -/

/-- `V(x)` as a product over ordered pairs `i < j`. -/
theorem vandermondeProd_eq_prod_pairs {n : ℕ} (x : Fin n → ℝ) :
    vandermondeProd x = ∏ p ∈ (univ : Finset (Fin n × Fin n)) with p.1 < p.2, |x p.2 - x p.1| := by
  rw [prod_filter, ← univ_product_univ, prod_product, vandermondeProd]
  simp only [prod_filter]

/-- `V(x) ≥ 0`. -/
theorem vandermondeProd_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vandermondeProd x :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _

/-- `{j : j > i} = Ioi i` in `Fin n`. -/
theorem filter_lt_eq_Ioi' {n : ℕ} (i : Fin n) : (univ.filter fun j => i < j) = Ioi i := by
  ext; simp

/-- `{i : i < j} = Iio j` in `Fin n`. -/
theorem filter_gt_eq_Iio' {n : ℕ} (j : Fin n) : (univ.filter fun i => i < j) = Iio j := by
  ext; simp

/-- Omitting nodes does not increase the Vandermonde product of nodes at mutual distance `≥ 1`
(Step 2 of Theorem 3.3). -/
theorem vandermondeProd_comp_le {n k : ℕ} (x : Fin n → ℝ) (hx : ∀ i j, i ≠ j → 1 ≤ |x j - x i|)
    {ρ : Fin k → Fin n} (hρ : StrictMono ρ) : vandermondeProd (x ∘ ρ) ≤ vandermondeProd x := by
  rw [vandermondeProd_eq_prod_pairs, vandermondeProd_eq_prod_pairs]
  have hinj : Set.InjOn (Prod.map ρ ρ)
      ((univ : Finset (Fin k × Fin k)).filter fun p => p.1 < p.2) := fun p _ q _ h => by
    simp only [Prod.map, Prod.mk.injEq] at h
    exact Prod.ext (hρ.injective h.1) (hρ.injective h.2)
  have h1 : ∏ p ∈ (univ : Finset (Fin k × Fin k)) with p.1 < p.2, |(x ∘ ρ) p.2 - (x ∘ ρ) p.1|
      = ∏ q ∈ ((univ : Finset (Fin k × Fin k)).filter fun p => p.1 < p.2).image (Prod.map ρ ρ),
        |x q.2 - x q.1| := by
    rw [prod_image hinj]
    rfl
  rw [h1]
  refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun _ _ => abs_nonneg _) ?_
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    simp only [mem_filter, mem_univ, true_and, Prod.map] at hp ⊢
    exact hρ hp
  · intro q hq _
    exact hx _ _ (ne_of_lt (mem_filter.1 hq).2)

/-- `Σ_{i < n} (n - 1 - i) = C(n, 2)`. -/
theorem sum_fin_sub (n : ℕ) : ∑ i : Fin n, (n - 1 - (i : ℕ)) = n.choose 2 := by
  have h := sum_range_reflect (fun i => i) n
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, h, sum_range_id, Nat.choose_two_right]

/-- `V(x) ≤ D ^ C(n, 2)` when all gaps are at most `D`. -/
theorem vandermondeProd_le_pow {n : ℕ} (x : Fin n → ℝ) {D : ℝ}
    (hD : ∀ i j, |x j - x i| ≤ D) : vandermondeProd x ≤ D ^ n.choose 2 := by
  calc vandermondeProd x ≤ ∏ i : Fin n, ∏ j with i < j, D :=
        prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => abs_nonneg _)
          fun i _ => prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hD i j
    _ = D ^ n.choose 2 := by
        simp only [prod_const, filter_lt_eq_Ioi', Fin.card_Ioi]
        rw [prod_pow_eq_pow_sum, sum_fin_sub]

/-- `∏_{i < j} x_i x_j = ∏_i x_i ^ (n - 1)`. -/
theorem prod_pairs_mul {n : ℕ} (x : Fin n → ℝ) :
    ∏ i, ∏ j with i < j, (x i * x j) = ∏ i, x i ^ (n - 1) := by
  rw [prod_congr rfl fun i _ => prod_mul_distrib, prod_mul_distrib]
  have h2 : ∏ i, ∏ j with i < j, x j = ∏ j, ∏ i with i < j, x j :=
    prod_comm' fun i j => by simp
  rw [h2]
  simp only [prod_const, filter_lt_eq_Ioi', filter_gt_eq_Iio', Fin.card_Ioi, Fin.card_Iio,
    ← prod_mul_distrib, ← pow_add]
  refine prod_congr rfl fun i _ => ?_
  congr 1
  have := i.isLt
  omega

/-- `V(1/x) · ∏ x_i ^ (n - 1) = V(x)` for positive nodes. -/
theorem vandermondeProd_inv {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    vandermondeProd (fun i => (x i)⁻¹) * ∏ i, x i ^ (n - 1) = vandermondeProd x := by
  rw [← prod_pairs_mul, vandermondeProd, vandermondeProd, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hi := hx i
  have hj := hx j
  rw [inv_sub_inv hj.ne' hi.ne', abs_div, abs_mul, abs_of_pos hi, abs_of_pos hj,
    abs_sub_comm (x i)]
  field_simp

/-! ### The binomial basis -/

/-- Coefficient matrix of the falling factorials. -/
noncomputable def descCoeffMat (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun a' a => (descPochhammer ℤ (a : ℕ)).coeff (a' : ℕ)

/-- The coefficient matrix of the falling factorials is unitriangular, so its determinant is `1`. -/
theorem det_descCoeffMat (d : ℕ) : (descCoeffMat d).det = 1 := by
  have hup : (descCoeffMat d).BlockTriangular id := by
    intro a a' h
    simp only [descCoeffMat, Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [descPochhammer_natDegree]
    exact h
  rw [Matrix.det_of_isUpperTriangular hup]
  apply Finset.prod_eq_one
  intro a _
  simp only [descCoeffMat, Matrix.of_apply]
  have := (monic_descPochhammer ℤ (a : ℕ)).coeff_natDegree
  rwa [descPochhammer_natDegree] at this

/-- Column `a` of `[x ^ a'] · descCoeffMat` is the falling factorial `a! C(x, a)`. -/
theorem descCoeffMat_eval (d : ℕ) (x : ℤ) (a : Fin (d + 1)) :
    ∑ a' : Fin (d + 1), x ^ (a' : ℕ) * descCoeffMat d a' a
      = ((a : ℕ).factorial : ℤ) * Ring.choose x (a : ℕ) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose x (a : ℕ)
  rw [← nsmul_eq_mul, ← h1, ← Polynomial.eval_eq_smeval,
    Polynomial.eval_eq_sum_range' (n := d + 1)]
  · rw [Finset.sum_range (fun i => (descPochhammer ℤ (a : ℕ)).coeff i * x ^ i)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [descCoeffMat, Matrix.of_apply]
    ring
  · rw [descPochhammer_natDegree]
    exact a.isLt

end LargePrimeGaps
