/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

module
import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.LargePrimeGaps.Section3.Vandermonde

/-!
# Lemma 3.1: the two-sided bound for generalised Vandermonde determinants

`gen_vandermonde_bounds`: for distinct positive reals `x_i ∈ [lo, hi]` and distinct exponents `e_j`
with exponent set `E`, `σ(E) lo ^ |μ(E)| V(x) ≤ |det [x_i ^ e_j]| ≤ σ(E) hi ^ |μ(E)| V(x)`.

Only the inequality of Lemma 3.1 is formalised; the identity with the Schur polynomial `s_μ` is
not used. The proof avoids Schur polynomials. For increasing nodes and increasing exponents:

* `det_genVandermonde_succ` (branching): with `y` the largest node, column operations and expansion
  along the last row give
  `det [x^e] = y^{e₀} ∏ (y - x_i) Σ_k y^{Σ_j (d_j - 1 - k_j)} det [x'^{e_j + k_j}]`,
  `d_j = e_{j+1} - e_j`, `0 ≤ k_j < d_j` (the exponents `e_j + k_j` interlace `e`). Every term
  is a positive multiple of a smaller alternant, so the bounds pass by induction.
* `sum_det_binomialMat`: the constant `c(e) = det [C(e_j, r)]` satisfies the same recursion
  `Σ_k c(e + k) = c(e)`, and `det_binomialMat_mul_superfactorial`: `c(e) sf(n - 1) = ∏_{i < j} (e_j
  - e_i)`, i.e. `c(e) = σ(E)` (`det_binomialMat_eq_sigma`).
* `gen_vandermonde_bounds_of_strictMono` is the induction; `gen_vandermonde_bounds` removes the
  ordering with `Tuple.sort` and the permutation invariance of `|det|` and of `V`.
-/

@[expose] public section

namespace LargePrimeGaps

open Finset Matrix

/-- The binomial matrix `[C(f j, r)]` (rows: nodes). -/
noncomputable def binomialMat {n : ℕ} (f : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun j r => ((f j).choose r : ℝ)

/-- `det [C(f j, r)] · sf(n - 1) = ∏_{i < j} (f j - f i)`. -/
theorem det_binomialMat_mul_superfactorial {n : ℕ} (f : Fin n → ℕ) :
    (binomialMat f).det * superfactorial (n - 1) = ∏ i, ∏ j ∈ Ioi i, ((f j : ℝ) - f i) := by
  rcases n with _ | d
  · simp [binomialMat, superfactorial]
  set C : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := of fun i a => ((f i).choose a : ℤ)
  have hmul : vandermonde (fun i => (f i : ℤ)) * descCoeffMat d =
      C * diagonal fun a : Fin (d + 1) => (((a : ℕ).factorial : ℕ) : ℤ) := by
    ext i a
    rw [mul_diagonal]
    simp only [Matrix.mul_apply, vandermonde, of_apply, C]
    rw [descCoeffMat_eval, Ring.choose_natCast]
    ring
  have h := congrArg det hmul
  rw [det_mul, det_mul, det_descCoeffMat, det_diagonal, det_vandermonde, mul_one] at h
  have hsf : ∏ a : Fin (d + 1), (((a : ℕ).factorial : ℕ) : ℤ) = (superfactorial d : ℤ) := by
    rw [Fin.prod_univ_eq_prod_range (fun a => ((a.factorial : ℕ) : ℤ)) (d + 1), superfactorial]
    push_cast
    rfl
  rw [hsf] at h
  have hcast : (binomialMat f).det = ((C.det : ℤ) : ℝ) := by
    have hc := (Int.castRingHom ℝ).map_det C
    rw [eq_intCast, RingHom.mapMatrix_apply] at hc
    rw [hc]
    rfl
  rw [hcast, Nat.add_sub_cancel]
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_sub, Int.cast_natCast] at h'
  rw [← h']

/-- For increasing exponents `det [C(f_j, r)] > 0`. -/
theorem det_binomialMat_pos {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    0 < (binomialMat f).det := by
  have h := det_binomialMat_mul_superfactorial f
  have hsf : (0 : ℝ) < superfactorial (n - 1) := by exact_mod_cast superfactorial_pos _
  have hp : 0 < ∏ i, ∏ j ∈ Ioi i, ((f j : ℝ) - f i) :=
    prod_pos fun i _ => prod_pos fun j hj => by
      have : f i < f j := hf (mem_Ioi.1 hj)
      have : (f i : ℝ) < f j := by exact_mod_cast this
      linarith
  rw [← h] at hp
  exact pos_of_mul_pos_left hp hsf.le

/-- Hockey stick: `Σ_{t < d} C(a + t, r) + C(a, r + 1) = C(a + d, r + 1)`. -/
theorem sum_choose_range (a d r : ℕ) :
    ∑ t ∈ range d, (a + t).choose r + a.choose (r + 1) = (a + d).choose (r + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.choose_succ_succ (a + d) r
    simp only [Nat.succ_eq_add_one] at h
    rw [sum_range_succ, show a + (d + 1) = (a + d) + 1 by omega, h]
    omega

/-- Row differencing: `det [C(e_j, r)]_{n+1} = det [C(e_{j+1}, r+1) - C(e_j, r+1)]_n`. -/
theorem det_binomialMat_succ {n : ℕ} (e : Fin (n + 1) → ℕ) :
    (binomialMat e).det = (of fun j r : Fin n =>
      ((e j.succ).choose (r + 1) : ℝ) - (e j.castSucc).choose (r + 1)).det := by
  set L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    of fun i k => if k = i then 1 else if (k : ℕ) + 1 = i then -1 else 0 with hLdef
  have hL : L.det = 1 := by
    rw [det_of_isLowerTriangular L]
    · exact prod_eq_one fun i _ => by simp [L]
    · intro i k hik
      have hik' : i < k := hik
      have h1 : k ≠ i := ne_of_gt hik'
      have h2 : (k : ℕ) + 1 ≠ i := by have := Fin.lt_def.1 hik'; omega
      simp [L, h1, h2]
  have h0 : ∀ r, (L * binomialMat e) 0 r = binomialMat e 0 r := by
    intro r
    rw [Matrix.mul_apply, Fintype.sum_eq_single 0]
    · simp [L]
    · intro k hk
      have h2 : ¬ (k : ℕ) + 1 = ((0 : Fin (n + 1)) : ℕ) := by simp
      simp only [hLdef, of_apply, hk, h2, ↓reduceIte, zero_mul]
  have hs : ∀ (j : Fin n) r, (L * binomialMat e) j.succ r = binomialMat e j.succ r -
      binomialMat e j.castSucc r := by
    intro j r
    rw [Matrix.mul_apply, Fintype.sum_eq_add j.succ j.castSucc
      (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne']
    · have h1 : j.castSucc ≠ j.succ := (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne
      have h2 : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : ℕ) := by simp
      simp only [hLdef, of_apply, h1, h2, ↓reduceIte]
      ring
    · rintro k ⟨hk1, hk2⟩
      have h2 : ¬ (k : ℕ) + 1 = (j.succ : ℕ) := by
        intro h
        apply hk2
        ext
        simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
        omega
      simp only [hLdef, of_apply, hk1, h2, ↓reduceIte, zero_mul]
  have hdet : (binomialMat e).det = (L * binomialMat e).det := by rw [det_mul, hL, one_mul]
  rw [hdet, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ j : Fin n, (L * binomialMat e) j.succ 0 = 0 := by
    intro j
    rw [hs]
    simp [binomialMat]
  simp only [hz, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, h0, Fin.succAbove_zero]
  have hb0 : binomialMat e 0 0 = 1 := by simp [binomialMat]
  rw [hb0, one_mul]
  congr 1
  ext j r
  rw [submatrix_apply, hs]
  simp [binomialMat]

/-- `Σ_k c(e + k) = c(e)` over the interlacing exponent vectors. -/
theorem sum_det_binomialMat {n : ℕ} (e : Fin (n + 1) → ℕ) (he : StrictMono e) :
    ∑ k ∈ Fintype.piFinset (fun j : Fin n => range (e j.succ - e j.castSucc)),
      (binomialMat fun j => e j.castSucc + k j).det = (binomialMat e).det := by
  have hrow : (of fun j r : Fin n =>
      ((e j.succ).choose (r + 1) : ℝ) - (e j.castSucc).choose (r + 1)) =
      of fun (j r : Fin n) =>
        ∑ t ∈ range (e j.succ - e j.castSucc), ((e j.castSucc + t).choose r : ℝ) := by
    ext j r
    have hlt : e j.castSucc < e j.succ := he (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    have h := sum_choose_range (e j.castSucc) (e j.succ - e j.castSucc) r
    rw [show e j.castSucc + (e j.succ - e j.castSucc) = e j.succ by omega] at h
    simp only [of_apply]
    rw [← h]
    push_cast
    ring
  rw [det_binomialMat_succ, hrow]
  have h := (detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).map_sum_finset
    (A := fun j => range (e j.succ - e j.castSucc))
    (g := fun j t => fun r => ((e j.castSucc + t).choose r : ℝ))
  refine (Eq.trans ?_ h).symm
  congr 1
  ext j r
  simp [Finset.sum_apply]

/-- **Branching** of the alternant along the last node `y = x (last n)`. -/
theorem det_genVandermonde_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (e : Fin (n + 1) → ℕ)
    (he : StrictMono e) :
    (genVandermonde x e).det = x (Fin.last n) ^ e 0 *
        (∏ i : Fin n, (x (Fin.last n) - x i.castSucc)) *
      ∑ k ∈ Fintype.piFinset (fun j : Fin n => range (e j.succ - e j.castSucc)),
        x (Fin.last n) ^ (∑ j, (e j.succ - e j.castSucc - 1 - k j)) *
          (genVandermonde (fun i : Fin n => x i.castSucc) (fun j => e j.castSucc + k j)).det := by
  set y := x (Fin.last n) with hy
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    of fun k j => if k = j then 1 else if (k : ℕ) + 1 = j then -(y ^ (e j - e k)) else 0
    with hUdef
  have hU : U.det = 1 := by
    rw [det_of_isUpperTriangular]
    · exact prod_eq_one fun i _ => by simp [U]
    · intro i k hik
      have hik' : k < i := hik
      have h1 : i ≠ k := ne_of_gt hik'
      have h2 : ¬ (i : ℕ) + 1 = k := by have := Fin.lt_def.1 hik'; omega
      simp only [hUdef, of_apply, h1, h2, ↓reduceIte]
  have hc0 : ∀ i, (genVandermonde x e * U) i 0 = x i ^ e 0 := by
    intro i
    rw [Matrix.mul_apply, Fintype.sum_eq_single 0]
    · simp [U, genVandermonde]
    · intro k hk
      have h2 : ¬ (k : ℕ) + 1 = ((0 : Fin (n + 1)) : ℕ) := by simp
      simp only [hUdef, of_apply, hk, h2, ↓reduceIte, mul_zero]
  have hcs : ∀ i (j : Fin n), (genVandermonde x e * U) i j.succ =
      x i ^ e j.succ - y ^ (e j.succ - e j.castSucc) * x i ^ e j.castSucc := by
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_eq_add j.succ j.castSucc
      (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne']
    · have h1 : j.castSucc ≠ j.succ := (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne
      have h2 : ((j.castSucc : Fin (n + 1)) : ℕ) + 1 = (j.succ : ℕ) := by simp
      simp only [hUdef, genVandermonde, of_apply, h1, h2, ↓reduceIte]
      ring
    · rintro k ⟨hk1, hk2⟩
      have h2 : ¬ (k : ℕ) + 1 = (j.succ : ℕ) := by
        intro h
        apply hk2
        ext
        simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
        omega
      simp only [hUdef, of_apply, hk1, h2, ↓reduceIte, mul_zero]
  have hdet : (genVandermonde x e).det = (genVandermonde x e * U).det :=
      by rw [det_mul, hU, mul_one]
  rw [hdet, det_succ_row _ (Fin.last n), Fin.sum_univ_succ]
  have hz : ∀ j : Fin n, (genVandermonde x e * U) (Fin.last n) j.succ = 0 := by
    intro j
    rw [hcs]
    have hlt : e j.castSucc < e j.succ := he (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    rw [← hy, ← pow_add, show e j.succ - e j.castSucc + e j.castSucc = e j.succ by omega,
      sub_self]
  simp only [hz, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero, Fin.val_last,
    hc0, Fin.succAbove_zero, Fin.succAbove_last]
  -- the minor
  set S : Matrix (Fin n) (Fin n) ℝ := of fun i j => ∑ t ∈ range (e j.succ - e j.castSucc),
    x i.castSucc ^ (e j.castSucc + t) * y ^ (e j.succ - e j.castSucc - 1 - t) with hSdef
  have hminor : (genVandermonde x e * U).submatrix Fin.castSucc Fin.succ =
      of fun i j => (-(y - x i.castSucc)) * S i j := by
    ext i j
    rw [submatrix_apply, hcs]
    have hlt : e j.castSucc < e j.succ := he (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    have hg := geom_sum₂_mul (x i.castSucc) y (e j.succ - e j.castSucc)
    simp only [hSdef, of_apply]
    have e1 : x i.castSucc ^ e j.succ =
        x i.castSucc ^ e j.castSucc * x i.castSucc ^ (e j.succ - e j.castSucc) := by
      rw [← pow_add]; congr 1; omega
    have e2 : ∑ t ∈ range (e j.succ - e j.castSucc),
        x i.castSucc ^ (e j.castSucc + t) * y ^ (e j.succ - e j.castSucc - 1 - t) =
        x i.castSucc ^ e j.castSucc * ∑ t ∈ range (e j.succ - e j.castSucc),
          x i.castSucc ^ t * y ^ (e j.succ - e j.castSucc - 1 - t) := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [pow_add]; ring
    rw [e1, e2]
    linear_combination (-(x i.castSucc ^ e j.castSucc)) * hg
  have hS : S.det = ∑ k ∈ Fintype.piFinset (fun j : Fin n => range (e j.succ - e j.castSucc)),
      y ^ (∑ j, (e j.succ - e j.castSucc - 1 - k j)) *
        (genVandermonde (fun i : Fin n => x i.castSucc) (fun j => e j.castSucc + k j)).det := by
    have h := (detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).map_sum_finset
      (A := fun j => range (e j.succ - e j.castSucc))
      (g := fun j t => fun i => x i.castSucc ^ (e j.castSucc + t) *
        y ^ (e j.succ - e j.castSucc - 1 - t))
    rw [← det_transpose]
    refine (Eq.trans ?_ h).trans (sum_congr rfl fun k _ => ?_)
    · congr 1
      ext j i
      simp [hSdef, Finset.sum_apply]
    · have h2 := det_mul_column (fun j : Fin n => y ^ (e j.succ - e j.castSucc - 1 - k j))
        (genVandermonde (fun i : Fin n => x i.castSucc) (fun j => e j.castSucc + k j))ᵀ
      rw [det_transpose, prod_pow_eq_pow_sum] at h2
      rw [← h2]
      change Matrix.det _ = Matrix.det _
      congr 1
      ext j i
      simp [genVandermonde, mul_comm]
  rw [hminor, det_mul_column, prod_neg, hS, card_univ, Fintype.card_fin]
  have hsign : ((-1 : ℝ) ^ (n + 0)) * (-1) ^ n = 1 := by
    rw [add_zero, ← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (y ^ e 0 * (∏ i : Fin n, (y - x i.castSucc)) *
    ∑ k ∈ Fintype.piFinset (fun j : Fin n => range (e j.succ - e j.castSucc)),
      y ^ (∑ j, (e j.succ - e j.castSucc - 1 - k j)) *
        (genVandermonde (fun i : Fin n => x i.castSucc) (fun j => e j.castSucc + k j)).det) * hsign

/-! ### Vandermonde products: last node and permutations -/

/-- `V(x)` splits off the factors of the last node. -/
theorem vandermondeProd_succ {n : ℕ} (x : Fin (n + 1) → ℝ) :
    vandermondeProd x = vandermondeProd (fun i : Fin n => x i.castSucc) *
      ∏ i : Fin n, |x (Fin.last n) - x i.castSucc| := by
  simp only [vandermondeProd, prod_filter]
  rw [Fin.prod_univ_castSucc]
  have hlast : ∏ j : Fin (n + 1), (if Fin.last n < j then |x j - x (Fin.last n)| else 1) = 1 :=
    prod_eq_one fun j _ => by simp [not_lt.2 (Fin.le_last j)]
  rw [hlast, mul_one, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]

/-- `V(x)² = ∏_{i ≠ j} |x_j - x_i|`. -/
theorem vandermondeProd_sq {n : ℕ} (x : Fin n → ℝ) :
    vandermondeProd x ^ 2 = ∏ i, ∏ j, (if i = j then 1 else |x j - x i|) := by
  have h : ∀ i j : Fin n, (if i = j then 1 else |x j - x i|) =
      (if i < j then |x j - x i| else 1) * (if j < i then |x j - x i| else 1) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le]
  simp only [h, prod_mul_distrib]
  have h2 : ∏ i : Fin n, ∏ j : Fin n, (if j < i then |x j - x i| else 1) = vandermondeProd x := by
    rw [prod_comm, vandermondeProd]
    simp only [prod_filter]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rw [abs_sub_comm]
  rw [h2, vandermondeProd]
  simp only [prod_filter]
  ring

/-- `V(x ∘ σ) = V(x)` for a permutation `σ`. -/
theorem vandermondeProd_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    vandermondeProd (x ∘ σ) = vandermondeProd x := by
  have h : vandermondeProd (x ∘ σ) ^ 2 = vandermondeProd x ^ 2 := by
    rw [vandermondeProd_sq, vandermondeProd_sq]
    have : ∀ i j : Fin n, (if i = j then (1 : ℝ) else |(x ∘ σ) j - (x ∘ σ) i|) =
        (if σ i = σ j then 1 else |x (σ j) - x (σ i)|) := by
      intro i j
      simp [σ.injective.eq_iff]
    simp only [this]
    rw [Equiv.prod_comp σ (fun i => ∏ j, if i = σ j then (1 : ℝ) else |x (σ j) - x i|)]
    refine prod_congr rfl fun i _ => ?_
    exact Equiv.prod_comp σ (fun j => if i = j then (1 : ℝ) else |x j - x i|)
  exact (pow_left_inj₀ (vandermondeProd_nonneg _) (vandermondeProd_nonneg _) (by norm_num)).1 h

/-! ### The induction -/

/-- `n` increasing naturals have sum at least `C(n, 2)`. -/
theorem choose_two_le_sum_of_strictMono {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    n.choose 2 ≤ ∑ j, f j := by
  have h := choose_two_le_sum (univ.image f)
  rwa [card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin,
    sum_image fun a _ b _ h => hf.injective h] at h

/-- The two-sided bound for increasing nodes and increasing exponents, with the constant
`det [C(e_j, r)]`. -/
theorem gen_vandermonde_bounds_of_strictMono :
    ∀ (n : ℕ) (x : Fin n → ℝ) (e : Fin n → ℕ) (lo hi : ℝ), 0 < lo →
    StrictMono x → StrictMono e → (∀ i, lo ≤ x i ∧ x i ≤ hi) →
    (binomialMat e).det * lo ^ ((∑ j, e j) - n.choose 2) * vandermondeProd x ≤
        (genVandermonde x e).det ∧
      (genVandermonde x e).det ≤ (binomialMat e).det * hi ^ ((∑ j, e j) - n.choose 2) *
          vandermondeProd x := by
  intro n
  induction n with
  | zero =>
    intro x e lo hi _ _ _ _
    simp [vandermondeProd, Matrix.det_isEmpty]
  | succ n ih =>
    intro x e lo hi hlo hx he hb
    set y := x (Fin.last n) with hy
    set x' : Fin n → ℝ := fun i => x i.castSucc with hx'def
    have hx' : StrictMono x' := hx.comp Fin.strictMono_castSucc
    have hb' : ∀ i, lo ≤ x' i ∧ x' i ≤ hi := fun i => hb i.castSucc
    have hylo : lo ≤ y := (hb _).1
    have hyhi : y ≤ hi := (hb _).2
    have hy0 : 0 < y := hlo.trans_le hylo
    have hhi0 : 0 < hi := hy0.trans_le hyhi
    set A := Fintype.piFinset (fun j : Fin n => range (e j.succ - e j.castSucc)) with hA
    set f : (Fin n → ℕ) → Fin n → ℕ := fun k j => e j.castSucc + k j with hfdef
    have hmem : ∀ k ∈ A, ∀ j, k j < e j.succ - e j.castSucc := fun k hk j => by
      rw [hA, Fintype.mem_piFinset] at hk
      exact mem_range.1 (hk j)
    have hlt : ∀ j : Fin n, e j.castSucc < e j.succ :=
      fun j => he (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    have hf : ∀ k ∈ A, StrictMono (f k) := by
      intro k hk j j' hjj'
      have h1 := hmem k hk j
      have h2 : e j.succ ≤ e j'.castSucc := he.monotone (by
        rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; exact hjj')
      simp only [hfdef]
      omega
    -- exponent bookkeeping
    set μ := (∑ j, e j) - (n + 1).choose 2 with hμ
    have hexp : ∀ k ∈ A, e 0 + (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) +
        ((∑ j : Fin n, f k j) - n.choose 2) = μ := by
      intro k hk
      have h1 : ∑ j : Fin n, ((e j.succ - e j.castSucc - 1 - k j) + f k j + 1) =
          ∑ j : Fin n, e j.succ := by
        refine sum_congr rfl fun j _ => ?_
        have := hmem k hk j
        have := hlt j
        simp only [hfdef]
        omega
      have h2 := choose_two_le_sum_of_strictMono (hf k hk)
      have h3 : (n + 1).choose 2 = n.choose 2 + n := by
        have := Nat.choose_succ_succ n 1
        rw [Nat.choose_one_right] at this
        simpa [add_comm] using this
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h1
      rw [hμ, Fin.sum_univ_succ, h3]
      omega
    have hbr := det_genVandermonde_succ x e he
    have hP : 0 < ∏ i : Fin n, (y - x' i) := prod_pos fun i _ => by
      have : x' i < y := hx (Fin.castSucc_lt_last i)
      linarith
    have hV : vandermondeProd x = vandermondeProd x' * ∏ i : Fin n, (y - x' i) := by
      rw [vandermondeProd_succ]
      congr 1
      exact prod_congr rfl fun i _ => abs_of_pos (by
        have : x' i < y := hx (Fin.castSucc_lt_last i)
        linarith)
    have hV' := vandermondeProd_nonneg x'
    have hsum := sum_det_binomialMat e he
    have hdet : (genVandermonde x e).det = (∏ i : Fin n, (y - x' i)) *
        ∑ k ∈ A, y ^ e 0 * (y ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) *
          (genVandermonde x' (f k)).det) := by
      rw [hbr, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [hfdef, hx'def, hy]
      ring
    rw [hdet, hV]
    constructor
    · -- lower bound
      have hterm : ∀ k ∈ A, (binomialMat (f k)).det * lo ^ μ * vandermondeProd x' ≤
          y ^ e 0 * (y ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) *
            (genVandermonde x' (f k)).det) := by
        intro k hk
        have hih := (ih x' (f k) lo hi hlo hx' (hf k hk) hb').1
        have hc := (det_binomialMat_pos (hf k hk)).le
        rw [← hexp k hk, pow_add, pow_add]
        have hy1 : lo ^ e 0 ≤ y ^ e 0 := pow_le_pow_left₀ hlo.le hylo _
        have hy2 : lo ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) ≤
            y ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) := pow_le_pow_left₀ hlo.le hylo _
        have h0 : 0 ≤ (binomialMat (f k)).det * lo ^ ((∑ j : Fin n, f k j) - n.choose 2) *
            vandermondeProd x' := by
          positivity
        calc (binomialMat (f k)).det * (lo ^ e 0 *
              lo ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) *
              lo ^ ((∑ j : Fin n, f k j) - n.choose 2)) * vandermondeProd x'
            = (lo ^ e 0 * lo ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j))) *
                ((binomialMat (f k)).det * lo ^ ((∑ j : Fin n, f k j) - n.choose 2) *
                    vandermondeProd x') := by ring
          _ ≤ (y ^ e 0 * y ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j))) *
                (genVandermonde x' (f k)).det :=
              mul_le_mul (mul_le_mul hy1 hy2 (by positivity) (by positivity)) hih h0
                (by positivity)
          _ = _ := by ring
      calc (binomialMat e).det * lo ^ μ * (vandermondeProd x' * ∏ i : Fin n, (y - x' i))
          = (∏ i : Fin n, (y - x' i)) * ∑ k ∈ A, (binomialMat (f k)).det * lo ^ μ *
              vandermondeProd x' := by
            rw [← sum_mul, ← sum_mul, hsum]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hterm) hP.le
    · -- upper bound
      have hterm : ∀ k ∈ A,
          y ^ e 0 * (y ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) *
            (genVandermonde x' (f k)).det) ≤
            (binomialMat (f k)).det * hi ^ μ * vandermondeProd x' := by
        intro k hk
        have hih := ih x' (f k) lo hi hlo hx' (hf k hk) hb'
        have hc := (det_binomialMat_pos (hf k hk)).le
        have hD : 0 ≤ (genVandermonde x' (f k)).det := le_trans (by positivity) hih.1
        rw [← hexp k hk, pow_add, pow_add]
        have hy1 : y ^ e 0 ≤ hi ^ e 0 := pow_le_pow_left₀ hy0.le hyhi _
        have hy2 : y ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) ≤
            hi ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) :=
              pow_le_pow_left₀ hy0.le hyhi _
        calc y ^ e 0 * (y ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) *
              (genVandermonde x' (f k)).det)
            = (y ^ e 0 * y ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j))) *
                (genVandermonde x' (f k)).det := by ring
          _ ≤ (hi ^ e 0 * hi ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j))) *
                ((binomialMat (f k)).det * hi ^ ((∑ j : Fin n, f k j) - n.choose 2) *
                    vandermondeProd x') :=
              mul_le_mul (mul_le_mul hy1 hy2 (by positivity) (by positivity)) hih.2 hD
                (by positivity)
          _ = _ := by ring
      calc (∏ i : Fin n, (y - x' i)) * ∑ k ∈ A, y ^ e 0 *
            (y ^ (∑ j : Fin n, (e j.succ - e j.castSucc - 1 - k j)) * (genVandermonde x' (f k)).det)
          ≤ (∏ i : Fin n, (y - x' i)) * ∑ k ∈ A, (binomialMat (f k)).det * hi ^ μ *
              vandermondeProd x' :=
            mul_le_mul_of_nonneg_left (sum_le_sum hterm) hP.le
        _ = (binomialMat e).det * hi ^ μ * (vandermondeProd x' * ∏ i : Fin n, (y - x' i)) := by
            rw [← sum_mul, ← sum_mul, hsum]; ring

/-! ### Removing the order -/

/-- For increasing exponents, `det [C(f_j, r)] = σ(f(univ))`. -/
theorem det_binomialMat_eq_sigma {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    (binomialMat f).det = sigma (univ.image f) := by
  have hsf : (0 : ℝ) < superfactorial (n - 1) := by exact_mod_cast superfactorial_pos _
  have hgap : (gapProd (univ.image f) : ℝ) = ∏ i, ∏ j ∈ Ioi i, ((f j : ℝ) - f i) := by
    have h : gapProd (univ.image f) = ∏ i, ∏ j ∈ Ioi i, (f j - f i) := by
      unfold gapProd
      rw [prod_image fun a _ b _ h => hf.injective h]
      refine prod_congr rfl fun i _ => ?_
      have hfil : (univ.image f).filter (f i < ·) = (Ioi i).image f := by
        ext b
        simp only [mem_filter, mem_image, mem_univ, true_and, mem_Ioi]
        constructor
        · rintro ⟨⟨j, rfl⟩, h⟩; exact ⟨j, hf.lt_iff_lt.1 h, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hf hj⟩
      rw [hfil, prod_image fun a _ b _ h => hf.injective h]
    rw [h, Nat.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (hf (mem_Ioi.1 hj)).le]
  rw [sigma, hgap, card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin,
    ← det_binomialMat_mul_superfactorial, mul_div_cancel_right₀ _ hsf.ne']

/-- **Lemma 3.1** (the two-sided inequality; Stanley, *Enumerative Combinatorics 2*,
Thm. 7.15.1 and (7.105)): for distinct reals `x_i ∈ [lo, hi]`, `0 < lo`, and distinct exponents
`e_j` with exponent set `E`,
`σ(E) lo ^ |μ(E)| V(x) ≤ |det [x_i ^ e_j]| ≤ σ(E) hi ^ |μ(E)| V(x)`.
The paper states it for increasing `x` and `e`; both sides are invariant under permutations of
rows and columns, so this is the same statement. -/
theorem gen_vandermonde_bounds (n : ℕ) (x : Fin n → ℝ) (e : Fin n → ℕ) (lo hi : ℝ) (hlo : 0 < lo)
    (hx : Function.Injective x) (he : Function.Injective e) (hb : ∀ i, lo ≤ x i ∧ x i ≤ hi) :
    sigma (univ.image e) * lo ^ muSize (univ.image e) *
        vandermondeProd x ≤ |(genVandermonde x e).det| ∧
      |(genVandermonde x e).det| ≤ sigma (univ.image e) * hi ^ muSize (univ.image e) *
          vandermondeProd x := by
  set σ := Tuple.sort x
  set τ := Tuple.sort e
  have hxs : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  have hes : StrictMono (e ∘ τ) :=
    (Tuple.monotone_sort e).strictMono_of_injective (he.comp τ.injective)
  have h := gen_vandermonde_bounds_of_strictMono n (x ∘ σ) (e ∘ τ) lo hi hlo hxs
      hes fun i => hb (σ i)
  have hmat : genVandermonde (x ∘ σ) (e ∘ τ) =
      ((genVandermonde x e).submatrix σ id).submatrix id τ := by
    ext i j; simp [genVandermonde]
  have hdet : |(genVandermonde x e).det| = (genVandermonde (x ∘ σ) (e ∘ τ)).det := by
    have hpos : 0 ≤ (genVandermonde (x ∘ σ) (e ∘ τ)).det :=
      le_trans (mul_nonneg (mul_nonneg (det_binomialMat_pos hes).le (pow_nonneg hlo.le _))
        (vandermondeProd_nonneg _)) h.1
    rw [hmat, det_permute', det_permute] at hpos ⊢
    have hs : ∀ s : Equiv.Perm (Fin n), |((Equiv.Perm.sign s : ℤ) : ℝ)| = 1 := fun s => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h1 | h1 <;> simp [h1]
    rw [← abs_of_nonneg hpos, abs_mul, abs_mul, hs, hs, one_mul, one_mul]
  have himg : univ.image (e ∘ τ) = univ.image e := by
    rw [← image_image, image_univ_equiv]
  have hc : (binomialMat (e ∘ τ)).det = sigma (univ.image e) := by
    rw [det_binomialMat_eq_sigma hes, himg]
  have hμ : (∑ j, (e ∘ τ) j) - n.choose 2 = muSize (univ.image e) := by
    rw [muSize, sum_image fun a _ b _ h => he h, card_image_of_injective _ he, card_univ,
      Fintype.card_fin]
    exact congrArg (· - n.choose 2) (Equiv.sum_comp τ e)
  rw [hdet, ← vandermondeProd_perm x σ, ← hc, ← hμ]
  exact h

end LargePrimeGaps
