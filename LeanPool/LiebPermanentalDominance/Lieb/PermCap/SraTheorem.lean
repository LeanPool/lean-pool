/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Rep.Bialternant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import all LeanPool.LiebPermanentalDominance.Lieb.Rep.SchurPoly
import all LeanPool.LiebPermanentalDominance.Lieb.Rep.Bialternant
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sra's theorem, the Pieri rule, and the normalized Schur bound

An elementary proof, with no unitary groups and no Harish-Chandra–Itzykson–Zuber integral, of
Sra's monotonicity of normalized Schur polynomials under dominance (S. Sra, "On
inequalities for normalized Schur functions", Eur. J. Combin. 51 (2016), Theorem 2), of the Pieri
rule, and of the normalized Schur bound in `paper/paper.tex`.

## Sra's theorem via Gelfand–Tsetlin integrals

For `a : Fin d → ℝ` define recursively the Gelfand–Tsetlin integral
`gtIntegral a b = ∫_{a_{j+1} ≤ y_j ≤ a_j} exp ((∑ a - ∑ y) b_{d-1}) gtIntegral y (b_0, …, b_{d-2})`,
an iterated interval integral (`iterInt`). Row elimination and the fundamental theorem of calculus
give `det (exp (a_i b_j)) = ∏_{i<j} (b_i - b_j) · gtIntegral a b`. For antitone `a`, the function
`b ↦ gtIntegral a b` is a positive mixture of exponentials of linear functions (`ExpPositive`),
hence convex; it is symmetric by the determinant identity. Robin Hood transfers then show that it
increases along dominance at the shifted row lengths `μ + δ`, and the bialternant formula turns
this into Sra's inequality for strictly decreasing positive `x`; continuity and symmetry of Schur
polynomials extend it to all `x ≥ 0`.

## The Pieri rule via alternants

Multiplying the alternant `det (x_i ^ (μ + δ)_j)` by `h_m(x) = ∑_{|k| = m} x^k` shifts the
exponents by every tuple `k`. A sign-reversing involution (exchange the exponents of the
lexicographically least pair `i < j` with `a_i ≤ a_j + k_j`) cancels all tuples that are not
horizontal strips. Cancelling the Vandermonde determinant in `MvPolynomial (Fin d) ℝ` gives
`s_μ h_m = ∑ s_ν` over horizontal strips `ν / μ`.

## Main definitions

* `Lieb.iterInt`: iterated interval integrals over a box.
* `Lieb.gtIntegral`: the Gelfand–Tsetlin integral.
* `Lieb.horizStrips μ d m`: shapes `ν ⊇ μ` with at most `d` rows, `|ν| = |μ| + m`, and `ν / μ` a
  horizontal strip.

## Main results

* `det_exp_eq_vandermonde_mul_gtIntegral`: the Gelfand–Tsetlin determinant identity.
* `gtIntegral_convex`, `gtIntegral_comp_perm`, `gtIntegral_shiftVec_le`: convexity, symmetry and
  Schur-convexity at integer points.
* `sra_normalized_schur_le`: `s_μ(x) / s_μ(1^d) ≤ s_ν(x) / s_ν(1^d)` when `ν` dominates
  `μ`, for positive `x`; `sra_normalized_schur_le_of_nonneg` for nonnegative `x`.
* `schurPoly_mul_hsymm`: the Pieri rule.
* `exists_multiset_prod_hsymm`: `∏_t h_{l_t}` is a sum of Schur polynomials of dominating shapes.
* `schurPoly_div_hookDim_le_prod_hsymm`:
  `s_μ(x) / f^μ ≤ (|μ|!)⁻¹ ∏_i μ_i! h_{μ_i}(x)` for `x ≥ 0`.
-/

public section

namespace Lieb

open Finset

/-! ### Iterated interval integrals -/

/-- The iterated integral `∫_{lo 0}^{hi 0} ⋯ ∫_{lo (n-1)}^{hi (n-1)} f y dy_{n-1} ⋯ dy_0`. -/
@[expose] noncomputable def iterInt : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, _, _, f => f Fin.elim0
  | n + 1, lo, hi, f => ∫ t in lo 0..hi 0,
      iterInt n (Fin.tail lo) (Fin.tail hi) (fun y => f (Fin.cons t y))

theorem iterInt_succ (n : ℕ) (lo hi : Fin (n + 1) → ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) :
    iterInt (n + 1) lo hi f = ∫ t in lo 0..hi 0,
      iterInt n (Fin.tail lo) (Fin.tail hi) (fun y => f (Fin.cons t y)) := rfl

theorem continuous_iterInt : ∀ (n : ℕ) {X : Type*} [TopologicalSpace X]
    {lo hi : X → Fin n → ℝ} {f : X → (Fin n → ℝ) → ℝ}, Continuous lo → Continuous hi →
    Continuous (Function.uncurry f) → Continuous fun x => iterInt n (lo x) (hi x) (f x)
  | 0, X, _, lo, hi, f, _, _, hf => by
    simp only [iterInt]
    exact hf.comp (continuous_id.prodMk continuous_const)
  | n + 1, X, _, lo, hi, f, hlo, hhi, hf => by
    simp only [iterInt_succ]
    set g : X × ℝ → ℝ := fun p => iterInt n (Fin.tail (lo p.1)) (Fin.tail (hi p.1))
      (fun y => f p.1 (Fin.cons p.2 y)) with hg_def
    have hg : Continuous g := by
      refine continuous_iterInt n (X := X × ℝ)
        (lo := fun p => Fin.tail (lo p.1)) (hi := fun p => Fin.tail (hi p.1))
        (f := fun p y => f p.1 (Fin.cons p.2 y)) ?_ ?_ ?_
      · exact continuous_pi fun i => (continuous_apply _).comp (hlo.comp continuous_fst)
      · exact continuous_pi fun i => (continuous_apply _).comp (hhi.comp continuous_fst)
      · exact hf.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).finCons (A := fun _ : Fin (n + 1) => ℝ)
            continuous_snd))
    have hgi : ∀ x u v, IntervalIntegrable (fun t => g (x, t)) MeasureTheory.volume u v :=
      fun x u v => (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u v
    have h0 : (fun x => ∫ t in lo x 0..hi x 0, g (x, t)) =
        fun x => (∫ t in (0 : ℝ)..hi x 0, g (x, t)) - ∫ t in (0 : ℝ)..lo x 0, g (x, t) := by
      funext x
      rw [intervalIntegral.integral_interval_sub_left (hgi x _ _) (hgi x _ _)]
    change Continuous fun x => ∫ t in lo x 0..hi x 0, g (x, t)
    rw [h0]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun x t => g (x, t)) hg ((continuous_apply 0).comp hhi)).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun x t => g (x, t)) hg ((continuous_apply 0).comp hlo))

theorem continuous_iterInt_cons {n : ℕ} (lo hi : Fin n → ℝ) {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous f) : Continuous fun t => iterInt n lo hi (fun y => f (Fin.cons t y)) :=
  continuous_iterInt n (X := ℝ) continuous_const continuous_const
    (hf.comp (continuous_fst.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_snd))

theorem iterInt_add : ∀ (n : ℕ) (lo hi : Fin n → ℝ) {f g : (Fin n → ℝ) → ℝ},
    Continuous f → Continuous g →
    iterInt n lo hi (fun y => f y + g y) = iterInt n lo hi f + iterInt n lo hi g
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, lo, hi, f, g, hf, hg => by
    simp only [iterInt_succ]
    rw [← intervalIntegral.integral_add
      ((continuous_iterInt_cons _ _ hf).intervalIntegrable _ _)
      ((continuous_iterInt_cons _ _ hg).intervalIntegrable _ _)]
    congr 1
    funext t
    exact iterInt_add n _ _
      (hf.comp (continuous_const.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_id))
      (hg.comp (continuous_const.finCons (A := fun _ : Fin (n + 1) => ℝ) continuous_id))

theorem iterInt_const_mul : ∀ (n : ℕ) (lo hi : Fin n → ℝ) (c : ℝ) (f : (Fin n → ℝ) → ℝ),
    iterInt n lo hi (fun y => c * f y) = c * iterInt n lo hi f
  | 0, _, _, _, _ => rfl
  | n + 1, lo, hi, c, f => by
    simp only [iterInt_succ]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    exact iterInt_const_mul n _ _ c _

theorem iterInt_congr {n : ℕ} (lo hi : Fin n → ℝ) {f g : (Fin n → ℝ) → ℝ} (h : ∀ y, f y = g y) :
    iterInt n lo hi f = iterInt n lo hi g := by
  rw [funext h]

theorem iterInt_sum {n : ℕ} (lo hi : Fin n → ℝ) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    iterInt n lo hi (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, iterInt n lo hi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa using iterInt_const_mul n lo hi 0 (fun _ => 0)
  | insert i s hi' ih =>
    simp only [sum_insert hi']
    rw [iterInt_add n lo hi (hf i (mem_insert_self _ _))
      (continuous_finsetSum _ fun j hj => hf j (mem_insert_of_mem hj)),
      ih fun j hj => hf j (mem_insert_of_mem hj)]

theorem iterInt_nonneg : ∀ (n : ℕ) {lo hi : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ},
    (∀ k, lo k ≤ hi k) → (∀ y, (∀ k, lo k ≤ y k ∧ y k ≤ hi k) → 0 ≤ f y) →
    0 ≤ iterInt n lo hi f
  | 0, _, _, _, _, hf => hf _ fun k => k.elim0
  | n + 1, lo, hi, f, hlh, hf => by
    rw [iterInt_succ]
    refine intervalIntegral.integral_nonneg (hlh 0) fun t ht => ?_
    refine iterInt_nonneg n (fun k => hlh k.succ) fun y hy => hf _ fun k => ?_
    induction k using Fin.cases with
    | zero => simpa using ht
    | succ k => simpa [Fin.tail] using hy k

/-- A product of one-dimensional integrals is an iterated integral. -/
theorem prod_integral_eq_iterInt : ∀ (n : ℕ) (lo hi : Fin n → ℝ) (φ : Fin n → ℝ → ℝ),
    ∏ k, (∫ t in lo k..hi k, φ k t) = iterInt n lo hi (fun y => ∏ k, φ k (y k))
  | 0, _, _, _ => by simp [iterInt]
  | n + 1, lo, hi, φ => by
    have ih := prod_integral_eq_iterInt n (Fin.tail lo) (Fin.tail hi) (fun k => φ k.succ)
    simp only [Fin.tail] at ih
    rw [Fin.prod_univ_succ, iterInt_succ, ih, ← intervalIntegral.integral_mul_const]
    congr 1
    funext t
    rw [← iterInt_const_mul]
    refine iterInt_congr _ _ fun y => ?_
    rw [Fin.prod_univ_succ]
    simp

/-- Pulling one-dimensional integrals, one for each row, out of a determinant. -/
theorem det_integral_eq_iterInt {n : ℕ} (lo hi : Fin n → ℝ) (φ : Fin n → Fin n → ℝ → ℝ)
    (hφ : ∀ i j, Continuous (φ i j)) :
    (Matrix.of fun i j => ∫ t in lo i..hi i, φ i j t).det =
      iterInt n lo hi (fun y => (Matrix.of fun i j => φ i j (y i)).det) := by
  have hdet : ∀ y : Fin n → ℝ, (Matrix.of fun i j => φ i j (y i)).det =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, φ i (σ i) (y i) := by
    intro y
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  rw [← Matrix.det_transpose, Matrix.det_apply', iterInt_congr lo hi hdet,
    iterInt_sum lo hi univ
      (f := fun σ y => (Equiv.Perm.sign σ : ℝ) * ∏ i, φ i (σ i) (y i)) fun σ _ =>
      continuous_const.mul
        (continuous_finsetProd _ fun i _ => (hφ i (σ i)).comp (continuous_apply i))]
  refine sum_congr rfl fun σ _ => ?_
  rw [iterInt_const_mul, ← prod_integral_eq_iterInt n lo hi (fun i => φ i (σ i))]
  rfl

/-! ### Gelfand–Tsetlin integrals -/

/-- The Gelfand–Tsetlin integral: for `a : Fin (d + 1) → ℝ`, integrate over the interlacing rows
`a (j + 1) ≤ y j ≤ a j` the weight `exp ((∑ a - ∑ y) * b_last)` times the integral for `y` and
`b ∘ castSucc`. -/
@[expose] noncomputable def gtIntegral : ∀ {d : ℕ}, (Fin d → ℝ) → (Fin d → ℝ) → ℝ
  | 0, _, _ => 1
  | d + 1, a, b => iterInt d (fun j => a j.succ) (fun j => a j.castSucc) fun y =>
      Real.exp (((∑ i, a i) - ∑ j, y j) * b (Fin.last d)) * gtIntegral y (fun j => b j.castSucc)

theorem gtIntegral_zero (a b : Fin 0 → ℝ) : gtIntegral a b = 1 := rfl

theorem gtIntegral_succ {d : ℕ} (a b : Fin (d + 1) → ℝ) :
    gtIntegral a b = iterInt d (fun j => a j.succ) (fun j => a j.castSucc) fun y =>
      Real.exp (((∑ i, a i) - ∑ j, y j) * b (Fin.last d)) *
        gtIntegral y (fun j => b j.castSucc) := rfl

/-- The fundamental theorem of calculus for `y ↦ exp (y c)`, valid also for `c = 0`. -/
theorem mul_integral_exp_mul (u v c : ℝ) :
    c * ∫ y in u..v, Real.exp (y * c) = Real.exp (v * c) - Real.exp (u * c) := by
  have h : ∫ y in u..v, c * Real.exp (y * c) = Real.exp (v * c) - Real.exp (u * c) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Real.exp (y * c))
      (fun y _ => ?_) ?_
    · have := ((hasDerivAt_id y).mul_const c).exp
      simpa [mul_comm] using this
    · exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const))).intervalIntegrable _ _
  rwa [intervalIntegral.integral_const_mul] at h

theorem prod_Ioi_eq_prod_ite {M : Type*} [CommMonoid M] {m : ℕ} (i : Fin m) (g : Fin m → M) :
    ∏ j ∈ Ioi i, g j = ∏ j, if i < j then g j else 1 := by
  rw [← prod_filter, filter_lt_eq_Ioi]

/-- Splitting the Vandermonde-type product over pairs `i < j` of `Fin (d + 1)`. -/
theorem prod_Ioi_castSucc {M : Type*} [CommMonoid M] {d : ℕ} (f : Fin (d + 1) → Fin (d + 1) → M) :
    ∏ i, ∏ j ∈ Ioi i, f i j = (∏ i : Fin d, ∏ j ∈ Ioi i, f i.castSucc j.castSucc) *
      ∏ i : Fin d, f i.castSucc (Fin.last d) := by
  have hl : ∀ i : Fin d, ¬ Fin.last d < i.castSucc := fun i h =>
    lt_asymm h (Fin.castSucc_lt_last i)
  simp only [prod_Ioi_eq_prod_ite]
  rw [Fin.prod_univ_castSucc]
  simp [Fin.prod_univ_castSucc, prod_mul_distrib, hl]

/-- **The Gelfand–Tsetlin identity**
`det (exp (a_i b_j)) = ∏_{i<j} (b_i - b_j) · gtIntegral a b`, for all `a` and `b`. -/
theorem det_exp_eq_vandermonde_mul_gtIntegral : ∀ {d : ℕ} (a b : Fin d → ℝ),
    (Matrix.of fun i j : Fin d => Real.exp (a i * b j)).det =
      (∏ i : Fin d, ∏ j ∈ Ioi i, (b i - b j)) * gtIntegral a b
  | 0, a, b => by simp [gtIntegral_zero]
  | d + 1, a, b => by
    set β := b (Fin.last d) with hβ
    set M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      Matrix.of fun i j => Real.exp (a i * b j) with hM
    let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun p q =>
      if p = q then 1 else if (q : ℕ) = p + 1 then -Real.exp ((a p - a q) * β) else 0
    have hL : L.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular]
      · simp [L]
      · intro p q hqp
        have h1 : p ≠ q := (ne_of_lt hqp).symm
        have h2 : (q : ℕ) ≠ p + 1 := by
          have hqp' : q < p := hqp
          have := Fin.lt_def.1 hqp'
          omega
        simp only [L, Matrix.of_apply, h1, h2, ↓reduceIte]
    let M' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i q =>
      Fin.lastCases (Real.exp (a (Fin.last d) * b q))
        (fun i' : Fin d => Real.exp (a i'.castSucc * b q) -
          Real.exp ((a i'.castSucc - a i'.succ) * β) * Real.exp (a i'.succ * b q)) i
    have hLM : L * M = M' := by
      ext i q
      rw [Matrix.mul_apply]
      induction i using Fin.lastCases with
      | last =>
        rw [Fintype.sum_eq_single (Fin.last d)]
        · simp [L, M, M']
        · intro p hp
          have h1 : Fin.last d ≠ p := fun h => hp h.symm
          have h2 : (p : ℕ) ≠ (Fin.last d : ℕ) + 1 := by
            have := p.isLt
            simp only [Fin.val_last]
            omega
          simp only [L, Matrix.of_apply, h1, h2, ↓reduceIte, zero_mul]
      | cast i =>
        have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
        rw [Fintype.sum_eq_add i.castSucc i.succ hne]
        · have h2 : ((i.succ : Fin (d + 1)) : ℕ) = (i.castSucc : Fin (d + 1)) + 1 := by simp
          simp only [L, M, M', Matrix.of_apply, Fin.lastCases_castSucc, hne, h2, ↓reduceIte,
            one_mul]
          ring
        · rintro p ⟨hp1, hp2⟩
          have h1 : i.castSucc ≠ p := fun h => hp1 h.symm
          have h2 : (p : ℕ) ≠ (i.castSucc : Fin (d + 1)) + 1 := fun h =>
            hp2 (Fin.ext (by simpa using h))
          simp only [L, Matrix.of_apply, h1, h2, ↓reduceIte, zero_mul]
    have hlast : M'.det =
        Real.exp (a (Fin.last d) * β) * (M'.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [Matrix.det_succ_column M' (Fin.last d), Fin.sum_univ_castSucc]
      have h0 : ∀ i : Fin d, M' i.castSucc (Fin.last d) = 0 := by
        intro i
        simp only [M', Matrix.of_apply, Fin.lastCases_castSucc]
        rw [← Real.exp_add, sub_eq_zero]
        congr 1
        ring
      simp only [h0, mul_zero, zero_mul, sum_const_zero, zero_add, Fin.succAbove_last]
      have hsign : ((-1 : ℝ) ^ ((Fin.last d : ℕ) + (Fin.last d : ℕ))) = 1 :=
        Even.neg_one_pow ⟨_, rfl⟩
      rw [hsign, one_mul]
      congr 1
      simp only [M', Matrix.of_apply, Fin.lastCases_last, hβ]
    have hsub : M'.submatrix Fin.castSucc Fin.castSucc = Matrix.of fun i j : Fin d =>
        Real.exp (a i.castSucc * β) * ((b j.castSucc - β) *
          ∫ y in a i.succ..a i.castSucc, Real.exp (y * (b j.castSucc - β))) := by
      ext i j
      simp only [Matrix.submatrix_apply, M', Matrix.of_apply, Fin.lastCases_castSucc]
      rw [mul_integral_exp_mul, mul_sub]
      simp only [← Real.exp_add]
      congr 2 <;> ring
    have hP := det_integral_eq_iterInt (fun i : Fin d => a i.succ) (fun i => a i.castSucc)
      (fun _ j y => Real.exp (y * (b j.castSucc - β))) (fun _ _ => by fun_prop)
    have hinner : ∀ y : Fin d → ℝ,
        (Matrix.of fun i j : Fin d => Real.exp (y i * (b j.castSucc - β))).det =
          Real.exp (-(β * ∑ i, y i)) * ((∏ i : Fin d, ∏ j ∈ Ioi i,
            (b i.castSucc - b j.castSucc)) * gtIntegral y (fun j => b j.castSucc)) := by
      intro y
      rw [← det_exp_eq_vandermonde_mul_gtIntegral y (fun j => b j.castSucc)]
      have h1 : (Matrix.of fun i j : Fin d => Real.exp (y i * (b j.castSucc - β))) =
          Matrix.of fun i j => Real.exp (-(y i * β)) * Real.exp (y i * b j.castSucc) := by
        ext i j
        simp only [Matrix.of_apply]
        rw [← Real.exp_add]
        ring_nf
      have h2 := Matrix.det_mul_column (fun i => Real.exp (-(y i * β)))
        (Matrix.of fun i j : Fin d => Real.exp (y i * b j.castSucc))
      simp only [Matrix.of_apply] at h2
      rw [h1, h2, ← Real.exp_sum]
      congr 2
      rw [mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    have hdetsub := Matrix.det_mul_column (fun i : Fin d => Real.exp (a i.castSucc * β))
      (Matrix.of fun i j : Fin d => (b j.castSucc - β) *
          ∫ y in a i.succ..a i.castSucc, Real.exp (y * (b j.castSucc - β)))
    have hdetsub2 := Matrix.det_mul_row (fun j : Fin d => b j.castSucc - β)
      (Matrix.of fun i j : Fin d =>
        ∫ y in a i.succ..a i.castSucc, Real.exp (y * (b j.castSucc - β)))
    simp only [Matrix.of_apply] at hdetsub hdetsub2
    have hexp : Real.exp (a (Fin.last d) * β) * ∏ i : Fin d, Real.exp (a i.castSucc * β) =
        Real.exp (β * ∑ i, a i) := by
      rw [← Real.exp_sum, ← Real.exp_add, Fin.sum_univ_castSucc, mul_add, mul_sum]
      congr 1
      rw [add_comm]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · ring
    have hG : gtIntegral a b = Real.exp (β * ∑ i, a i) * iterInt d (fun j => a j.succ)
        (fun j => a j.castSucc) (fun y => Real.exp (-(β * ∑ i, y i)) *
          gtIntegral y (fun j => b j.castSucc)) := by
      rw [gtIntegral_succ, ← iterInt_const_mul]
      refine iterInt_congr _ _ fun y => ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hV := prod_Ioi_castSucc (fun i j : Fin (d + 1) => b i - b j)
    have hdet : M.det = M'.det := by
      rw [← hLM, Matrix.det_mul, hL, one_mul]
    rw [hdet, hlast, hsub, hdetsub, hdetsub2, hP, iterInt_congr _ _ hinner, hV, hG]
    have hI : (iterInt d (fun j => a j.succ) (fun j => a j.castSucc) fun y =>
        Real.exp (-(β * ∑ i, y i)) * ((∏ i : Fin d, ∏ j ∈ Ioi i,
          (b i.castSucc - b j.castSucc)) * gtIntegral y (fun j => b j.castSucc))) =
        (∏ i : Fin d, ∏ j ∈ Ioi i, (b i.castSucc - b j.castSucc)) *
          iterInt d (fun j => a j.succ) (fun j => a j.castSucc) (fun y =>
            Real.exp (-(β * ∑ i, y i)) * gtIntegral y (fun j => b j.castSucc)) := by
      rw [← iterInt_const_mul]
      exact iterInt_congr _ _ fun y => by ring
    rw [hI, ← hexp]
    ring

/-! ### Continuity, positivity, convexity and symmetry of `gtIntegral` -/

theorem continuous_gtIntegral : ∀ {d : ℕ} (b : Fin d → ℝ), Continuous fun a => gtIntegral a b
  | 0, _ => continuous_const
  | d + 1, b => by
    simp only [gtIntegral_succ]
    refine continuous_iterInt d (X := Fin (d + 1) → ℝ) (continuous_pi fun j => continuous_apply _)
      (continuous_pi fun j => continuous_apply _) ?_
    exact (Real.continuous_exp.comp (((continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_fst).sub (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp continuous_snd)).mul continuous_const)).mul
      ((continuous_gtIntegral _).comp continuous_snd)

/-- The functions `F` such that `∑ c_k F (p_k) ≥ 0` whenever `∑ c_k exp ⟪w, p_k⟫ ≥ 0` for all `w`:
positive mixtures of exponentials of linear functions. -/
def ExpPositive {d : ℕ} (F : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℝ) (p : Fin m → Fin d → ℝ),
    (∀ w : Fin d → ℝ, 0 ≤ ∑ k, c k * Real.exp (∑ i, w i * p k i)) → 0 ≤ ∑ k, c k * F (p k)

theorem antitone_of_interlace {d : ℕ} {a : Fin (d + 1) → ℝ} {y : Fin d → ℝ}
    (hy : ∀ k, a k.succ ≤ y k ∧ y k ≤ a k.castSucc) : Antitone y := by
  cases d with
  | zero => exact fun i => i.elim0
  | succ d =>
    refine Fin.antitone_iff_succ_le.2 fun k => ?_
    have h1 := (hy k.succ).2
    have h2 := (hy k.castSucc).1
    have : (k.succ.castSucc : Fin (d + 2)) = k.castSucc.succ := rfl
    rw [this] at h1
    linarith

theorem expPositive_gtIntegral : ∀ {d : ℕ} {a : Fin d → ℝ}, Antitone a →
    ExpPositive (gtIntegral a)
  | 0, a, _ => by
    intro m c p h
    simpa [gtIntegral_zero] using h Fin.elim0
  | d + 1, a, ha => by
    intro m c p h
    simp only [gtIntegral_succ]
    have hcont : ∀ k, Continuous fun y : Fin d → ℝ =>
        Real.exp (((∑ i, a i) - ∑ j, y j) * p k (Fin.last d)) *
          gtIntegral y (fun j => p k j.castSucc) := fun k =>
      (Real.continuous_exp.comp ((continuous_const.sub (continuous_finsetSum _ fun j _ =>
        continuous_apply j)).mul continuous_const)).mul (continuous_gtIntegral _)
    simp_rw [← iterInt_const_mul]
    rw [← iterInt_sum _ _ univ (f := fun k y => c k * (Real.exp (((∑ i, a i) - ∑ j, y j) *
      p k (Fin.last d)) * gtIntegral y (fun j => p k j.castSucc)))
      fun k _ => continuous_const.mul (hcont k)]
    refine iterInt_nonneg d (fun k => ha (Fin.castSucc_lt_succ (i := k)).le) fun y hy => ?_
    have hyA := antitone_of_interlace hy
    have := expPositive_gtIntegral hyA m
      (fun k => c k * Real.exp (((∑ i, a i) - ∑ j, y j) * p k (Fin.last d)))
      (fun k j => p k j.castSucc) fun w => ?_
    · refine this.trans_eq (sum_congr rfl fun k _ => ?_)
      ring
    · have hw := h (Fin.snoc w ((∑ i, a i) - ∑ j, y j))
      refine hw.trans_eq (sum_congr rfl fun k _ => ?_)
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.exp_add]
      ring

theorem gtIntegral_nonneg {d : ℕ} {a : Fin d → ℝ} (ha : Antitone a) (b : Fin d → ℝ) :
    0 ≤ gtIntegral a b := by
  have := expPositive_gtIntegral ha 1 (fun _ => 1) (fun _ => b) fun w => by
    simpa using (Real.exp_pos _).le
  simpa using this

/-- **Convexity** of `b ↦ gtIntegral a b` for antitone `a`. -/
theorem gtIntegral_convex {d : ℕ} {a : Fin d → ℝ} (ha : Antitone a) (b₁ b₂ : Fin d → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gtIntegral a (fun i => t * b₁ i + (1 - t) * b₂ i) ≤
      t * gtIntegral a b₁ + (1 - t) * gtIntegral a b₂ := by
  have := expPositive_gtIntegral ha 3 ![t, 1 - t, -1]
    ![b₁, b₂, fun i => t * b₁ i + (1 - t) * b₂ i] fun w => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hlin : ∑ i, w i * (t * b₁ i + (1 - t) * b₂ i) =
          t * ∑ i, w i * b₁ i + (1 - t) * ∑ i, w i * b₂ i := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [hlin]
      have := convexOn_exp.2 (Set.mem_univ (∑ i, w i * b₁ i)) (Set.mem_univ (∑ i, w i * b₂ i))
        ht0 (by linarith : 0 ≤ 1 - t) (by ring)
      simp only [smul_eq_mul] at this
      linarith
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
  linarith

/-- The product `∏_{i<j} (b_i - b_j)`. -/
theorem prod_Ioi_sub_eq_vandermonde {d : ℕ} (b : Fin d → ℝ) :
    ∏ i : Fin d, ∏ j ∈ Ioi i, (b i - b j) =
      (-1) ^ (∑ i : Fin d, #(Ioi i)) * (Matrix.vandermonde b).det := by
  rw [Matrix.det_vandermonde, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by ring

theorem prod_Ioi_sub_comp_perm {d : ℕ} (b : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    ∏ i : Fin d, ∏ j ∈ Ioi i, (b (σ i) - b (σ j)) =
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, ∏ j ∈ Ioi i, (b i - b j) := by
  have h := prod_Ioi_sub_eq_vandermonde (b ∘ σ)
  simp only [Function.comp_apply] at h
  rw [h, prod_Ioi_sub_eq_vandermonde]
  have : Matrix.vandermonde (b ∘ σ) = (Matrix.vandermonde b).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [this, Matrix.det_permute]
  ring

theorem prod_Ioi_sub_ne_zero {d : ℕ} {b : Fin d → ℝ} (hb : Function.Injective b) :
    ∏ i : Fin d, ∏ j ∈ Ioi i, (b i - b j) ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ hj =>
    sub_ne_zero.2 fun h => (ne_of_lt (mem_Ioi.1 hj)) (hb h)

/-- **Symmetry** of `gtIntegral a` at points with distinct coordinates. -/
theorem gtIntegral_comp_perm {d : ℕ} (a : Fin d → ℝ) {b : Fin d → ℝ}
    (hb : Function.Injective b) (σ : Equiv.Perm (Fin d)) :
    gtIntegral a (b ∘ σ) = gtIntegral a b := by
  have h1 := det_exp_eq_vandermonde_mul_gtIntegral a (b ∘ σ)
  have h2 := det_exp_eq_vandermonde_mul_gtIntegral a b
  have h3 : (Matrix.of fun i j : Fin d => Real.exp (a i * (b ∘ σ) j)) =
      (Matrix.of fun i j : Fin d => Real.exp (a i * b j)).submatrix id σ := by
    ext i j
    simp
  rw [h3, Matrix.det_permute', h2] at h1
  simp only [Function.comp_apply] at h1
  rw [prod_Ioi_sub_comp_perm] at h1
  have hs : (Equiv.Perm.sign σ : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have := prod_Ioi_sub_ne_zero hb
  refine mul_left_cancel₀ (mul_ne_zero hs this) ?_
  rw [← h1]
  ring

/-! ### Robin Hood transfers and Schur-convexity -/

/-- One Robin Hood transfer: moving a unit from a smaller coordinate to a larger one increases
`gtIntegral a`, by convexity and symmetry. -/
theorem gtIntegral_le_transfer {d : ℕ} {a : Fin d → ℝ} (ha : Antitone a) {c : Fin d → ℝ}
    (hc : Function.Injective c) {i j : Fin d} (hij : i ≠ j) (hD : 1 ≤ c i - c j) :
    gtIntegral a (fun s => if s = i then c i - 1 else if s = j then c j + 1 else c s) ≤
      gtIntegral a c := by
  have hDpos : 0 < c i - c j := by linarith
  have h1 : (1 - (1 - 1 / (c i - c j))) * (c i - c j) = 1 := by
    field_simp
    ring
  have ht0 : 0 ≤ 1 - 1 / (c i - c j) := by
    rw [sub_nonneg, div_le_one hDpos]
    exact hD
  have ht1 : 1 - 1 / (c i - c j) ≤ 1 := by
    have := one_div_pos.2 hDpos
    linarith
  set t := 1 - 1 / (c i - c j) with ht
  have hb : (fun s => if s = i then c i - 1 else if s = j then c j + 1 else c s) =
      fun s => t * c s + (1 - t) * (c ∘ Equiv.swap i j) s := by
    funext s
    by_cases hs : s = i
    · simp only [hs, ↓reduceIte, Function.comp_apply, Equiv.swap_apply_left]
      linear_combination h1
    · by_cases hs' : s = j
      · simp only [hs', ↓reduceIte, Function.comp_apply, Equiv.swap_apply_right, hij.symm]
        linear_combination (-1 : ℝ) * h1
      · simp only [hs, hs', ↓reduceIte, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hs hs']
        ring
  rw [hb]
  calc _ ≤ t * gtIntegral a c + (1 - t) * gtIntegral a (c ∘ Equiv.swap i j) :=
        gtIntegral_convex ha _ _ ht0 ht1
    _ = gtIntegral a c := by
        rw [gtIntegral_comp_perm a hc]
        ring

/-- The shifted vector `(f j + d - 1 - j)_j` attached to a row-length function `f`. -/
@[expose] noncomputable def shiftVec (d : ℕ) (f : ℕ → ℕ) : Fin d → ℝ :=
  fun j => (f j : ℝ) + ((d - 1 - j : ℕ) : ℝ)

/-- The row-length function after moving one cell from row `j` up to row `i`. -/
@[expose] def transferFun (f : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ :=
  fun t => if t = i then f t + 1 else if t = j then f t - 1 else f t

theorem sum_range_transferFun {f : ℕ → ℕ} {i j : ℕ} (hij : i < j) (hfj : 1 ≤ f j) (k : ℕ) :
    ∑ t ∈ range k, transferFun f i j t + (if j < k then 1 else 0) =
      ∑ t ∈ range k, f t + (if i < k then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    simp only [transferFun] at ih ⊢
    rcases eq_or_ne k i with h1 | h1
    · subst h1
      split_ifs at ih ⊢ <;> omega
    · rcases eq_or_ne k j with h2 | h2
      · subst h2
        split_ifs at ih ⊢ <;> omega
      · split_ifs at ih ⊢ <;> omega

/-- The combinatorial step of the majorization argument: if `f` is dominated by `g` and differs
from it, some transfer of a cell from row `j` to a higher row `i` keeps a partition dominated by
`g`. -/
theorem exists_transfer {d : ℕ} {f g : ℕ → ℕ} (hf : Antitone f) (hg : Antitone g)
    (hfd : f d = 0) (hgd : g d = 0)
    (hdom : ∀ k, ∑ t ∈ range k, f t ≤ ∑ t ∈ range k, g t)
    (htot : ∑ t ∈ range d, f t = ∑ t ∈ range d, g t) (hne : ∃ t, f t ≠ g t) :
    ∃ i j, i < j ∧ j < d ∧ 1 ≤ f j ∧ Antitone (transferFun f i j) ∧
      ∀ k, i < k → k ≤ j → ∑ t ∈ range k, f t < ∑ t ∈ range k, g t := by
  classical
  have hfz : ∀ t, d ≤ t → f t = 0 := fun t ht => Nat.eq_zero_of_le_zero (hfd ▸ hf ht)
  have hgz : ∀ t, d ≤ t → g t = 0 := fun t ht => Nat.eq_zero_of_le_zero (hgd ▸ hg ht)
  have hP : ∀ k, d ≤ k → ∑ t ∈ range k, f t = ∑ t ∈ range k, g t := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact htot
    | succ k hk ih => rw [sum_range_succ, sum_range_succ, ih, hfz k hk, hgz k hk]
  set i := Nat.find hne with hi_def
  have hi : f i ≠ g i := Nat.find_spec hne
  have hlt_i : ∀ t < i, f t = g t := fun t ht => not_not.1 (Nat.find_min hne ht)
  have hid : i < d := by
    by_contra h
    exact hi (by rw [hfz i (not_lt.1 h), hgz i (not_lt.1 h)])
  have hPi : ∑ t ∈ range i, f t = ∑ t ∈ range i, g t :=
    sum_congr rfl fun t ht => hlt_i t (mem_range.1 ht)
  have hfi : f i < g i := by
    have := hdom (i + 1)
    rw [sum_range_succ, sum_range_succ, hPi] at this
    omega
  have hexj : ∃ k, i < k ∧ ∑ t ∈ range (k + 1), f t = ∑ t ∈ range (k + 1), g t :=
    ⟨d, hid, hP _ (by omega)⟩
  set j := Nat.find hexj with hj_def
  obtain ⟨hij, hPj⟩ : i < j ∧ ∑ t ∈ range (j + 1), f t = ∑ t ∈ range (j + 1), g t :=
    Nat.find_spec hexj
  have hmin : ∀ k, i < k → k < j → ∑ t ∈ range (k + 1), f t ≠ ∑ t ∈ range (k + 1), g t :=
    fun k hk hkj h => Nat.find_min hexj hkj ⟨hk, h⟩
  have hstrict : ∀ k, i < k → k ≤ j → ∑ t ∈ range k, f t < ∑ t ∈ range k, g t := by
    intro k hk hkj
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases Nat.lt_or_ge i k with h | h
    · exact lt_of_le_of_ne (hdom _) (hmin k h (by omega))
    · rw [show k = i by omega, sum_range_succ, sum_range_succ, hPi]
      omega
  have hPj' := hstrict j hij le_rfl
  have hfj : g j < f j := by
    rw [sum_range_succ, sum_range_succ] at hPj
    omega
  have hjd : j < d := by
    by_contra h
    have := hfz j (not_lt.1 h)
    omega
  have hfj1 : f (j + 1) < f j := by
    have h1 := hdom (j + 2)
    rw [Finset.sum_range_succ f (j + 1), Finset.sum_range_succ g (j + 1), hPj] at h1
    have := hg (show j ≤ j + 1 by omega)
    omega
  have hfi1 : ∀ t, t + 1 = i → f i + 1 ≤ f t := by
    intro t ht
    have := hlt_i t (by omega)
    have := hg (show t ≤ i by omega)
    omega
  refine ⟨i, j, hij, hjd, by omega, ?_, hstrict⟩
  refine antitone_nat_of_succ_le fun t => ?_
  have h1 := hf (show t ≤ t + 1 by omega)
  simp only [transferFun]
  by_cases ht1 : t + 1 = i
  · have : f (t + 1) + 1 ≤ f t := by
      rw [ht1]
      exact hfi1 t ht1
    split_ifs <;> omega
  · by_cases ht2 : t = j
    · have : f (t + 1) < f t := by
        rw [ht2]
        exact hfj1
      split_ifs <;> omega
    · split_ifs <;> omega

theorem strictAnti_shiftVec {d : ℕ} {f : ℕ → ℕ} (hf : Antitone f) :
    StrictAnti (shiftVec d f) := by
  intro p q hpq
  have h1 := hf (Fin.le_def.1 hpq.le)
  have h2 : (p : ℕ) < q := hpq
  have h3 := q.isLt
  simp only [shiftVec]
  have h4 : ((d - 1 - q : ℕ) : ℝ) + 1 ≤ ((d - 1 - p : ℕ) : ℝ) := by
    exact_mod_cast (by omega : d - 1 - q + 1 ≤ d - 1 - p)
  have h5 : ((f q : ℕ) : ℝ) ≤ ((f p : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

/-- **Schur-convexity at integer points**: if the partition `f` is dominated by `g` (both with at
most `d` rows), then `gtIntegral a (shiftVec d f) ≤ gtIntegral a (shiftVec d g)`. -/
theorem gtIntegral_shiftVec_le {d : ℕ} {a : Fin d → ℝ} (ha : Antitone a) :
    ∀ (n : ℕ) (f g : ℕ → ℕ), Antitone f → Antitone g → f d = 0 → g d = 0 →
      (∀ k, ∑ t ∈ range k, f t ≤ ∑ t ∈ range k, g t) →
      ∑ t ∈ range d, f t = ∑ t ∈ range d, g t →
      ∑ k ∈ range (d + 1), (∑ t ∈ range k, g t - ∑ t ∈ range k, f t) = n →
      gtIntegral a (shiftVec d f) ≤ gtIntegral a (shiftVec d g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f g hf hg hfd hgd hdom htot hn
  by_cases heq : ∀ t, f t = g t
  · rw [funext heq]
  simp only [not_forall] at heq
  obtain ⟨i, j, hij, hjd, hfj, hf', hstrict⟩ :=
    exists_transfer hf hg hfd hgd hdom htot heq
  have hsum := sum_range_transferFun hij hfj
  set f' := transferFun f i j with hf'_def
  have hdom' : ∀ k, ∑ t ∈ range k, f' t ≤ ∑ t ∈ range k, g t := by
    intro k
    have h1 := hsum k
    have h2 := hdom k
    by_cases hk : i < k ∧ k ≤ j
    · have h3 := hstrict k hk.1 hk.2
      have : ¬ j < k := by omega
      simp only [hk.1, this, ite_true, ite_false] at h1
      omega
    · split_ifs at h1 <;> omega
  have hmono : ∀ k, ∑ t ∈ range k, f t ≤ ∑ t ∈ range k, f' t := by
    intro k
    have h1 := hsum k
    split_ifs at h1 <;> omega
  have hlt : ∑ t ∈ range j, f t < ∑ t ∈ range j, f' t := by
    have h1 := hsum j
    simp only [lt_irrefl, hij, ite_true, ite_false] at h1
    omega
  have hf'd : f' d = 0 := by
    have h1 : d ≠ i := by omega
    have h2 : d ≠ j := by omega
    simp only [hf'_def, transferFun, h1, h2, ↓reduceIte, hfd]
  have htot' : ∑ t ∈ range d, f' t = ∑ t ∈ range d, g t := by
    have h1 := hsum d
    simp only [hjd, lt_trans hij hjd, ite_true] at h1
    omega
  have hn' : ∑ k ∈ range (d + 1), (∑ t ∈ range k, g t - ∑ t ∈ range k, f' t) < n := by
    rw [← hn]
    refine sum_lt_sum (fun k _ => ?_) ⟨j, mem_range.2 (by omega), ?_⟩
    · have := hmono k
      have := hdom' k
      omega
    · have := hdom' j
      omega
  have hle := ih _ hn' f' g hf' hg hf'd hgd hdom' htot' rfl
  refine le_trans ?_ hle
  have hinj : Function.Injective (shiftVec d f') := (strictAnti_shiftVec hf').injective
  have hij' : (⟨i, by omega⟩ : Fin d) ≠ ⟨j, hjd⟩ := fun h => by
    have := congrArg Fin.val h
    simp only at this
    omega
  have hD : 1 ≤ shiftVec d f' ⟨i, by omega⟩ - shiftVec d f' ⟨j, hjd⟩ := by
    have := strictAnti_shiftVec (d := d) hf'
    have h1 := hf' hij.le
    simp only [shiftVec]
    have h4 : ((d - 1 - j : ℕ) : ℝ) + 1 ≤ ((d - 1 - i : ℕ) : ℝ) := by
      exact_mod_cast (by omega : d - 1 - j + 1 ≤ d - 1 - i)
    have h5 : ((f' j : ℕ) : ℝ) ≤ ((f' i : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hvec : shiftVec d f = fun s => if s = (⟨i, by omega⟩ : Fin d)
      then shiftVec d f' ⟨i, by omega⟩ - 1
      else if s = ⟨j, hjd⟩ then shiftVec d f' ⟨j, hjd⟩ + 1 else shiftVec d f' s := by
    funext s
    by_cases hs : s = (⟨i, by omega⟩ : Fin d)
    · subst hs
      simp only [ite_true, shiftVec, hf'_def, transferFun]
      push_cast
      ring
    · by_cases hs' : s = ⟨j, hjd⟩
      · subst hs'
        simp only [hs, ite_true, ite_false, shiftVec, hf'_def, transferFun, (Nat.ne_of_lt hij).symm]
        rw [Nat.cast_sub hfj]
        push_cast
        ring
      · have h1 : (s : ℕ) ≠ i := fun h => hs (Fin.ext h)
        have h2 : (s : ℕ) ≠ j := fun h => hs' (Fin.ext h)
        simp only [hs, hs', ite_false, shiftVec, hf'_def, transferFun, h1, h2]
  rw [hvec]
  exact gtIntegral_le_transfer ha hinj hij' hD

/-! ### Sra's theorem -/

theorem shiftVec_rowLen_eq (μ : YoungDiagram) (d : ℕ) (j : Fin d) :
    shiftVec d μ.rowLen j = (shiftedRowLen μ d j : ℝ) := by
  simp [shiftVec, shiftedRowLen]

theorem alternantMatrix_eq_exp (μ : YoungDiagram) {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    alternantMatrix μ x =
      Matrix.of fun i j => Real.exp (Real.log (x i) * shiftVec d μ.rowLen j) := by
  ext i j
  simp only [alternantMatrix, Matrix.of_apply]
  rw [shiftVec_rowLen_eq, mul_comm, Real.exp_natCast_mul, Real.exp_log (hx i)]
  rfl

theorem prod_Ioi_shiftVec (μ : YoungDiagram) (d : ℕ) :
    ∏ i : Fin d, ∏ j ∈ Ioi i, (shiftVec d μ.rowLen i - shiftVec d μ.rowLen j) =
      ∏ i : Fin d, ∏ j ∈ Ioi i, ((shiftedRowLen μ d i - shiftedRowLen μ d j : ℕ) : ℝ) := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
  rw [shiftVec_rowLen_eq, shiftVec_rowLen_eq,
    Nat.cast_sub ((strictAnti_shiftedRowLen μ d) (mem_Ioi.1 hj)).le]

theorem antitone_rowLen (μ : YoungDiagram) : Antitone μ.rowLen :=
  fun _ _ h => μ.rowLen_anti _ _ h

/-- The bialternant formula in Gelfand–Tsetlin form:
`s_μ(x) · gtIntegral (log x) δ = s_μ(1^d) · gtIntegral (log x) (μ + δ)`. -/
theorem schurPoly_mul_gtIntegral (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d)
    {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) :
    schurPoly μ x * gtIntegral (fun i => Real.log (x i)) (shiftVec d (⊥ : YoungDiagram).rowLen) =
      schurPoly μ (fun _ : Fin d => (1 : ℝ)) *
        gtIntegral (fun i => Real.log (x i)) (shiftVec d μ.rowLen) := by
  have hB := schurPoly_mul_vandermonde μ hμ x
  rw [← alternantMatrix_bot, alternantMatrix_eq_exp _ hx, alternantMatrix_eq_exp _ hx,
    det_exp_eq_vandermonde_mul_gtIntegral, det_exp_eq_vandermonde_mul_gtIntegral,
    prod_Ioi_shiftVec, prod_Ioi_shiftVec, ← schurPoly_ones_mul_prod μ hμ] at hB
  have hV : ∏ i : Fin d, ∏ j ∈ Ioi i,
      ((shiftedRowLen ⊥ d i - shiftedRowLen ⊥ d j : ℕ) : ℝ) ≠ 0 := by
    rw [← prod_Ioi_shiftVec]
    exact prod_Ioi_sub_ne_zero (strictAnti_shiftVec (antitone_rowLen ⊥)).injective
  refine mul_left_cancel₀ hV ?_
  linear_combination hB

theorem det_vandermondeRev_ne_zero {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    {x : Fin d → R} (hx : Function.Injective x) :
    (vandermondeRev x).det ≠ 0 := by
  have h : vandermondeRev x = (Matrix.vandermonde x).submatrix id Fin.revPerm := by
    ext i j
    simp only [vandermondeRev, Matrix.of_apply, Matrix.submatrix_apply, id,
      Matrix.vandermonde_apply, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [h, Matrix.det_permute']
  refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.2 hx)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d))) with h | h <;>
    simp [h]

theorem gtIntegral_bot_pos {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) (hxs : StrictAnti x) :
    0 < gtIntegral (fun i => Real.log (x i)) (shiftVec d (⊥ : YoungDiagram).rowLen) := by
  have ha : Antitone fun i => Real.log (x i) :=
    fun i j hij => Real.log_le_log (hx j) (hxs.antitone hij)
  refine lt_of_le_of_ne (gtIntegral_nonneg ha _) fun h0 => ?_
  have h := det_vandermondeRev_ne_zero hxs.injective
  rw [← alternantMatrix_bot, alternantMatrix_eq_exp _ hx,
    det_exp_eq_vandermonde_mul_gtIntegral, ← h0, mul_zero] at h
  exact h rfl

/-- The partial-sum dominance hypothesis gives Schur-convex comparison of the GT integrals. -/
theorem gtIntegral_shiftVec_le_of_dominates {d : ℕ} {a : Fin d → ℝ} (ha : Antitone a)
    {ν μ : YoungDiagram} (hcard : ν.card = μ.card) (hν : ν.colLen 0 ≤ d) (hμ : μ.colLen 0 ≤ d)
    (hdom : ∀ k, ∑ i ∈ range k, μ.rowLen i ≤ ∑ i ∈ range k, ν.rowLen i) :
    gtIntegral a (shiftVec d μ.rowLen) ≤ gtIntegral a (shiftVec d ν.rowLen) :=
  gtIntegral_shiftVec_le ha _ μ.rowLen ν.rowLen (antitone_rowLen μ) (antitone_rowLen ν)
    ((YoungAux.rowLen_eq_zero_iff μ d).2 hμ) ((YoungAux.rowLen_eq_zero_iff ν d).2 hν) hdom
    (by rw [← YoungAux.card_eq_sum_rowLen μ hμ, ← YoungAux.card_eq_sum_rowLen ν hν, hcard]) rfl

/-- Sra's inequality, cross-multiplied, for strictly decreasing positive `x`. -/
theorem schurPoly_mul_le_of_strictAnti {ν μ : YoungDiagram} {d : ℕ} (hcard : ν.card = μ.card)
    (hν : ν.colLen 0 ≤ d) (hμ : μ.colLen 0 ≤ d)
    (hdom : ∀ k, ∑ i ∈ range k, μ.rowLen i ≤ ∑ i ∈ range k, ν.rowLen i)
    {x : Fin d → ℝ} (hx : ∀ i, 0 < x i) (hxs : StrictAnti x) :
    schurPoly μ x * schurPoly ν (fun _ : Fin d => (1 : ℝ)) ≤
      schurPoly ν x * schurPoly μ (fun _ : Fin d => (1 : ℝ)) := by
  have ha : Antitone fun i => Real.log (x i) :=
    fun i j hij => Real.log_le_log (hx j) (hxs.antitone hij)
  have hG := gtIntegral_bot_pos hx hxs
  refine le_of_mul_le_mul_right ?_ hG
  have h1 := schurPoly_mul_gtIntegral μ hμ hx
  have h2 := schurPoly_mul_gtIntegral ν hν hx
  have h3 := gtIntegral_shiftVec_le_of_dominates ha hcard hν hμ hdom
  have h4 := (schurPoly_one_pos μ hμ).le
  have h5 := (schurPoly_one_pos ν hν).le
  calc schurPoly μ x * schurPoly ν (fun _ : Fin d => (1 : ℝ)) *
        gtIntegral (fun i => Real.log (x i)) (shiftVec d (⊥ : YoungDiagram).rowLen)
      = schurPoly ν (fun _ : Fin d => (1 : ℝ)) * (schurPoly μ (fun _ : Fin d => (1 : ℝ)) *
          gtIntegral (fun i => Real.log (x i)) (shiftVec d μ.rowLen)) := by
        rw [← h1]
        ring
    _ ≤ schurPoly ν (fun _ : Fin d => (1 : ℝ)) * (schurPoly μ (fun _ : Fin d => (1 : ℝ)) *
          gtIntegral (fun i => Real.log (x i)) (shiftVec d ν.rowLen)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h4) h5
    _ = schurPoly ν x * schurPoly μ (fun _ : Fin d => (1 : ℝ)) *
          gtIntegral (fun i => Real.log (x i)) (shiftVec d (⊥ : YoungDiagram).rowLen) := by
        rw [← mul_assoc, mul_comm (schurPoly ν _), mul_assoc, ← h2]
        ring

theorem continuous_schurPoly (μ : YoungDiagram) (d : ℕ) :
    Continuous fun x : Fin d → ℝ => schurPoly μ x :=
  continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ => continuous_apply _

/-- Sra's inequality, cross-multiplied, for all nonnegative `x`. -/
theorem schurPoly_mul_le_of_dominates {ν μ : YoungDiagram} {d : ℕ} (hcard : ν.card = μ.card)
    (hν : ν.colLen 0 ≤ d) (hμ : μ.colLen 0 ≤ d)
    (hdom : ∀ k, ∑ i ∈ range k, μ.rowLen i ≤ ∑ i ∈ range k, ν.rowLen i)
    {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) :
    schurPoly μ x * schurPoly ν (fun _ : Fin d => (1 : ℝ)) ≤
      schurPoly ν x * schurPoly μ (fun _ : Fin d => (1 : ℝ)) := by
  set σ : Equiv.Perm (Fin d) := Tuple.sort x * Fin.revPerm with hσ
  set y : Fin d → ℝ := x ∘ σ with hy
  have hyA : Antitone y := by
    intro i j hij
    have := Tuple.monotone_sort x (Fin.rev_le_rev.2 hij)
    simpa [hy, hσ] using this
  rw [← schurPoly_symmetric μ x σ, ← schurPoly_symmetric ν x σ]
  change schurPoly μ y * _ ≤ schurPoly ν y * _
  set z : ℝ → Fin d → ℝ := fun ε i => y i + ε * ((d - i : ℕ) : ℝ) with hz
  have hzc : Continuous z := continuous_pi fun i =>
    continuous_const.add (continuous_id.mul continuous_const)
  set φ : ℝ → ℝ := fun ε => schurPoly ν (z ε) * schurPoly μ (fun _ : Fin d => (1 : ℝ)) -
    schurPoly μ (z ε) * schurPoly ν (fun _ : Fin d => (1 : ℝ)) with hφ
  have hφc : Continuous φ :=
    (((continuous_schurPoly ν d).comp hzc).mul continuous_const).sub
      (((continuous_schurPoly μ d).comp hzc).mul continuous_const)
  have hpos : ∀ ε > 0, 0 ≤ φ ε := by
    intro ε hε
    have hzpos : ∀ i, 0 < z ε i := fun i => by
      have h1 : (0 : ℝ) < ((d - i : ℕ) : ℝ) := by
        have := i.isLt
        exact_mod_cast (by omega : 0 < d - (i : ℕ))
      have := hx (σ i)
      simp only [hz, hy, Function.comp_apply]
      positivity
    have hzs : StrictAnti (z ε) := by
      intro i j hij
      have h1 := hyA hij.le
      have h2 : ((d - j : ℕ) : ℝ) < ((d - i : ℕ) : ℝ) := by
        have := j.isLt
        have : (i : ℕ) < j := hij
        exact_mod_cast (by omega : d - (j : ℕ) < d - i)
      simp only [hz]
      nlinarith
    have := schurPoly_mul_le_of_strictAnti hcard hν hμ hdom hzpos hzs
    simp only [hφ]
    linarith
  have hlim : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) :=
    (hφc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : 0 ≤ φ 0 := ge_of_tendsto hlim
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => hpos ε hε)
  have hz0 : z 0 = y := by
    funext i
    simp [hz]
  simp only [hφ, hz0] at h0
  linarith

/-- **Sra's theorem** (Sra 2016, Theorem 2): normalized Schur polynomials increase along
the dominance order. -/
theorem sra_normalized_schur_le {ν μ : YoungDiagram} {d : ℕ} (hcard : ν.card = μ.card)
    (hν : ν.colLen 0 ≤ d) (hμ : μ.colLen 0 ≤ d)
    (hdom : ∀ k, ∑ i ∈ range k, μ.rowLen i ≤ ∑ i ∈ range k, ν.rowLen i)
    (x : Fin d → ℝ) (hx : ∀ i, 0 < x i) :
    schurPoly μ x / schurPoly μ (fun _ : Fin d => (1 : ℝ)) ≤
      schurPoly ν x / schurPoly ν (fun _ : Fin d => (1 : ℝ)) := by
  have h1 : 0 < schurPoly μ (fun _ : Fin d => (1 : ℝ)) := schurPoly_one_pos μ hμ
  have h2 : 0 < schurPoly ν (fun _ : Fin d => (1 : ℝ)) := schurPoly_one_pos ν hν
  rw [div_le_div_iff₀ h1 h2]
  exact schurPoly_mul_le_of_dominates hcard hν hμ hdom fun i => (hx i).le

/-- **Sra's theorem** for nonnegative arguments. -/
theorem sra_normalized_schur_le_of_nonneg {ν μ : YoungDiagram} {d : ℕ} (hcard : ν.card = μ.card)
    (hν : ν.colLen 0 ≤ d) (hμ : μ.colLen 0 ≤ d)
    (hdom : ∀ k, ∑ i ∈ range k, μ.rowLen i ≤ ∑ i ∈ range k, ν.rowLen i)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    schurPoly μ x / schurPoly μ (fun _ : Fin d => (1 : ℝ)) ≤
      schurPoly ν x / schurPoly ν (fun _ : Fin d => (1 : ℝ)) := by
  have h1 : 0 < schurPoly μ (fun _ : Fin d => (1 : ℝ)) := schurPoly_one_pos μ hμ
  have h2 : 0 < schurPoly ν (fun _ : Fin d => (1 : ℝ)) := schurPoly_one_pos ν hν
  rw [div_le_div_iff₀ h1 h2]
  exact schurPoly_mul_le_of_dominates hcard hν hμ hdom hx

/-! ### Complete homogeneous polynomials as sums over tuples -/

section Tuples

variable {R : Type*} [CommRing R] {d : ℕ}

/-- `h_m(x) = ∑_{k_0 + ⋯ + k_{d-1} = m} ∏_i x_i ^ k_i`. -/
@[expose] def tupleHsymm (x : Fin d → R) (m : ℕ) : R :=
  ∑ k ∈ Finset.Nat.antidiagonalTuple d m, ∏ i, x i ^ k i

theorem aeval_hsymm_eq_tupleHsymm (x : Fin d → R) (m : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) R m) = tupleHsymm x m := by
  classical
  have h1 : MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) R m) =
      ∑ s : Sym (Fin d) m, ∏ i, x i ^ (s : Multiset (Fin d)).count i := by
    simp only [MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map,
      Function.comp_def, MvPolynomial.aeval_X]
    refine sum_congr rfl fun s _ => ?_
    rw [Finset.prod_multiset_map_count]
    refine prod_subset (subset_univ _) fun j _ hj => ?_
    rw [Multiset.count_eq_zero_of_notMem (by simpa using hj), pow_zero]
  rw [h1, tupleHsymm]
  set e := Sym.equivNatSumOfFintype (Fin d) m
  refine sum_bij' (fun s _ => (e s : Fin d → ℕ))
    (fun k hk => e.symm ⟨k, Finset.Nat.mem_antidiagonalTuple.1 hk⟩) (fun s _ => ?_)
    (fun _ _ => mem_univ _) (fun s _ => ?_) (fun k hk => ?_) (fun s _ => ?_)
  · exact Finset.Nat.mem_antidiagonalTuple.2 (e s).property
  · simp
  · simp
  · rfl

theorem prod_pow_comp_perm (x : Fin d → R) (k : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) :
    ∏ i, x (σ i) ^ k (σ i) = ∏ i, x i ^ k i :=
  Equiv.prod_comp σ fun i => x i ^ k i

theorem tupleHsymm_eq_perm (x : Fin d → R) (m : ℕ) (σ : Equiv.Perm (Fin d)) :
    tupleHsymm x m = ∑ k ∈ Finset.Nat.antidiagonalTuple d m, ∏ i, x (σ i) ^ k i := by
  rw [tupleHsymm]
  refine sum_nbij' (fun k => k ∘ σ) (fun k => k ∘ σ.symm) (fun k hk => ?_) (fun k hk => ?_)
    (fun k _ => ?_) (fun k _ => ?_) (fun k _ => ?_)
  · rw [Finset.Nat.mem_antidiagonalTuple] at hk ⊢
    rw [← hk]
    exact Equiv.sum_comp σ k
  · rw [Finset.Nat.mem_antidiagonalTuple] at hk ⊢
    rw [← hk]
    exact Equiv.sum_comp σ.symm k
  · funext i
    simp
  · funext i
    simp
  · exact (prod_pow_comp_perm x k σ).symm

/-- Multiplying an alternant by `h_m` shifts its exponents by all tuples of total `m`. -/
theorem det_pow_mul_tupleHsymm (e : Fin d → ℕ) (x : Fin d → R) (m : ℕ) :
    (Matrix.of fun i j => x i ^ e j).det * tupleHsymm x m =
      ∑ k ∈ Finset.Nat.antidiagonalTuple d m,
        (Matrix.of fun i j => x i ^ (e j + k j)).det := by
  simp only [Matrix.det_apply', Matrix.of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [tupleHsymm_eq_perm x m σ, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← prod_mul_distrib]
  simp only [pow_add]

end Tuples

/-! ### Horizontal strips -/

/-- `ν` is obtained from `μ` by adding a horizontal strip of `m` cells, within `d` rows. -/
def IsHorizStrip (μ ν : YoungDiagram) (d m : ℕ) : Prop :=
  ν.colLen 0 ≤ d ∧ ν.card = μ.card + m ∧ Interlaces μ ν

theorem rowLen_zero_le_card (ν : YoungDiagram) : ν.rowLen 0 ≤ ν.card := by
  rw [YoungAux.card_eq_sum_rowLen ν (m := ν.colLen 0 + 1) (by omega)]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))

theorem finite_isHorizStrip (μ : YoungDiagram) (d m : ℕ) :
    {ν | IsHorizStrip μ ν d m}.Finite := by
  refine Set.Finite.of_finite_image (f := YoungDiagram.cells) ?_
    (fun ν _ ν' _ h => YoungDiagram.ext h)
  refine (((range d ×ˢ range (μ.card + m + 1)).powerset : Finset _) :
    Set (Finset (ℕ × ℕ))).toFinite.subset ?_
  rintro _ ⟨ν, hν, rfl⟩
  rw [mem_coe, mem_powerset]
  intro c hc
  rw [YoungDiagram.mem_cells] at hc
  have h1 := ν.mem_iff_lt_colLen.1 hc
  have h2 := ν.mem_iff_lt_rowLen.1 hc
  have h3 := ν.colLen_anti 0 c.2 (Nat.zero_le _)
  have h4 := ν.rowLen_anti 0 c.1 (Nat.zero_le _)
  have h5 := rowLen_zero_le_card ν
  have h6 := hν.1
  have h7 := hν.2.1
  rw [mem_product, mem_range, mem_range]
  omega

/-- The Young diagrams obtained from `μ` by adding a horizontal strip of `m` cells, with at most
`d` rows. -/
noncomputable def horizStrips (μ : YoungDiagram) (d m : ℕ) : Finset YoungDiagram :=
  (finite_isHorizStrip μ d m).toFinset

theorem mem_horizStrips {μ ν : YoungDiagram} {d m : ℕ} :
    ν ∈ horizStrips μ d m ↔ ν.colLen 0 ≤ d ∧ ν.card = μ.card + m ∧ Interlaces μ ν :=
  Set.Finite.mem_toFinset _

/-! ### The sign-reversing involution -/

section Involution

variable {d : ℕ}

/-- Position `i` starts a bad pair for the exponent shift `k` of `a`: some later shifted exponent
`a j + k j` reaches `a i`. -/
@[expose] def BadAt (a k : Fin d → ℕ) (i : Fin d) : Prop := ∃ j, i < j ∧ a i ≤ a j + k j

instance (a k : Fin d → ℕ) (i : Fin d) : Decidable (BadAt a k i) :=
  inferInstanceAs (Decidable (∃ j, i < j ∧ a i ≤ a j + k j))

/-- `(i, j)` is the lexicographically least bad pair of `k`. -/
@[expose] def IsLeastBad (a k : Fin d → ℕ) (i j : Fin d) : Prop :=
  i < j ∧ a i ≤ a j + k j ∧ (∀ i' < i, ∀ r, i' < r → a r + k r < a i') ∧
    ∀ r, i < r → r < j → a r + k r < a i

theorem exists_isLeastBad {a k : Fin d → ℕ} (h : ∃ i, BadAt a k i) :
    ∃ i j, IsLeastBad a k i j := by
  classical
  have hne : (univ.filter (BadAt a k)).Nonempty :=
    let ⟨i, hi⟩ := h
    ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  set i := (univ.filter (BadAt a k)).min' hne
  have hi : BadAt a k i := (mem_filter.1 (min'_mem _ hne)).2
  have hne' : (univ.filter (fun j => i < j ∧ a i ≤ a j + k j)).Nonempty :=
    let ⟨j, hj⟩ := hi
    ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩
  set j := (univ.filter (fun j => i < j ∧ a i ≤ a j + k j)).min' hne'
  have hj : i < j ∧ a i ≤ a j + k j := (mem_filter.1 (min'_mem _ hne')).2
  refine ⟨i, j, hj.1, hj.2, fun i' hi' r hr => ?_, fun r hr hrj => ?_⟩
  · by_contra hc
    have : i ≤ i' := min'_le _ _ (mem_filter.2 ⟨mem_univ _, r, hr, not_lt.1 hc⟩)
    exact absurd hi' (not_lt.2 this)
  · by_contra hc
    have : j ≤ r := min'_le _ _ (mem_filter.2 ⟨mem_univ _, hr, not_lt.1 hc⟩)
    exact absurd hrj (not_lt.2 this)

theorem IsLeastBad.unique {a k : Fin d → ℕ} {i j i₁ j₁ : Fin d} (h : IsLeastBad a k i j)
    (h₁ : IsLeastBad a k i₁ j₁) : i = i₁ ∧ j = j₁ := by
  have hi : i = i₁ := by
    rcases lt_trichotomy i i₁ with hlt | heq | hgt
    · exact absurd h.2.1 (not_le.2 (h₁.2.2.1 i hlt j h.1))
    · exact heq
    · exact absurd h₁.2.1 (not_le.2 (h.2.2.1 i₁ hgt j₁ h₁.1))
  subst hi
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy j j₁ with hlt | heq | hgt
  · exact absurd h.2.1 (not_le.2 (h₁.2.2.2 j h.1 hlt))
  · exact heq
  · exact absurd h₁.2.1 (not_le.2 (h.2.2.2 j₁ h₁.1 hgt))

/-- The least bad pair, chosen. -/
noncomputable def leastBad (a k : Fin d → ℕ) (h : ∃ i, BadAt a k i) : Fin d × Fin d :=
  (Classical.choose (exists_isLeastBad h),
    Classical.choose (Classical.choose_spec (exists_isLeastBad h)))

theorem isLeastBad_leastBad {a k : Fin d → ℕ} (h : ∃ i, BadAt a k i) :
    IsLeastBad a k (leastBad a k h).1 (leastBad a k h).2 :=
  Classical.choose_spec (Classical.choose_spec (exists_isLeastBad h))

/-- Exchange the shifted exponents `a i + k i` and `a j + k j`. -/
@[expose] def swapShift (a k : Fin d → ℕ) (i j : Fin d) : Fin d → ℕ :=
  fun r => a (Equiv.swap i j r) + k (Equiv.swap i j r) - a r

theorem add_swapShift {a k : Fin d → ℕ} {i j : Fin d} (ha : StrictAnti a)
    (h : IsLeastBad a k i j) (r : Fin d) :
    a r + swapShift a k i j r = a (Equiv.swap i j r) + k (Equiv.swap i j r) := by
  have : a r ≤ a (Equiv.swap i j r) + k (Equiv.swap i j r) := by
    rcases eq_or_ne r i with rfl | hri
    · rw [Equiv.swap_apply_left]
      exact h.2.1
    rcases eq_or_ne r j with rfl | hrj
    · rw [Equiv.swap_apply_right]
      have := ha h.1
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
      omega
  simp only [swapShift]
  omega

theorem isLeastBad_swapShift {a k : Fin d → ℕ} {i j : Fin d} (ha : StrictAnti a)
    (h : IsLeastBad a k i j) : IsLeastBad a (swapShift a k i j) i j := by
  have he := add_swapShift ha h
  refine ⟨h.1, ?_, fun i' hi' r hr => ?_, fun r hr hrj => ?_⟩
  · rw [he, Equiv.swap_apply_right]
    omega
  · rw [he]
    refine h.2.2.1 i' hi' _ ?_
    rcases eq_or_ne r i with rfl | hri
    · rw [Equiv.swap_apply_left]
      exact hi'.trans h.1
    rcases eq_or_ne r j with rfl | hrj
    · rw [Equiv.swap_apply_right]
      exact hi'
    · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
      exact hr
  · rw [he, Equiv.swap_apply_of_ne_of_ne hr.ne' hrj.ne]
    exact h.2.2.2 r hr hrj

theorem swapShift_swapShift {a k : Fin d → ℕ} {i j : Fin d} (ha : StrictAnti a)
    (h : IsLeastBad a k i j) : swapShift a (swapShift a k i j) i j = k := by
  funext r
  have he := add_swapShift ha h (Equiv.swap i j r)
  rw [Equiv.swap_apply_self] at he
  change a (Equiv.swap i j r) + swapShift a k i j (Equiv.swap i j r) - a r = k r
  omega

theorem sum_swapShift {a k : Fin d → ℕ} {i j : Fin d} (ha : StrictAnti a)
    (h : IsLeastBad a k i j) : ∑ r, swapShift a k i j r = ∑ r, k r := by
  have h1 : ∑ r, (a r + swapShift a k i j r) = ∑ r, (a r + k r) := by
    rw [sum_congr rfl fun r _ => add_swapShift ha h r]
    exact Equiv.sum_comp (Equiv.swap i j) fun r => a r + k r
  rw [sum_add_distrib, sum_add_distrib] at h1
  omega

variable {R : Type*} [CommRing R]

/-- The bad tuples contribute nothing: their alternants cancel in pairs. -/
theorem sum_bad_eq_zero {a : Fin d → ℕ} (ha : StrictAnti a) (x : Fin d → R) (m : ℕ) :
    ∑ k ∈ (Finset.Nat.antidiagonalTuple d m).filter (fun k => ∃ i, BadAt a k i),
      (Matrix.of fun i j => x i ^ (a j + k j)).det = 0 := by
  classical
  have hmem : ∀ k ∈ (Finset.Nat.antidiagonalTuple d m).filter (fun k => ∃ i, BadAt a k i),
      ∃ i, BadAt a k i := fun k hk => (mem_filter.1 hk).2
  refine sum_involution (fun k hk => swapShift a k (leastBad a k (hmem k hk)).1
    (leastBad a k (hmem k hk)).2) (fun k hk => ?_) (fun k hk hne => ?_) (fun k hk => ?_)
    (fun k hk => ?_)
  · have hl := isLeastBad_leastBad (hmem k hk)
    set i := (leastBad a k (hmem k hk)).1
    set j := (leastBad a k (hmem k hk)).2
    have hM : (Matrix.of fun p q => x p ^ (a q + swapShift a k i j q)) =
        (Matrix.of fun p q => x p ^ (a q + k q)).submatrix id (Equiv.swap i j) := by
      ext p q
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
      rw [add_swapShift ha hl]
    rw [hM, Matrix.det_permute', Equiv.Perm.sign_swap hl.1.ne]
    simp
  · have hl := isLeastBad_leastBad (hmem k hk)
    set i := (leastBad a k (hmem k hk)).1
    set j := (leastBad a k (hmem k hk)).2
    intro heq
    apply hne
    refine Matrix.det_zero_of_column_eq hl.1.ne fun p => ?_
    have h1 := congrFun heq i
    have h2 := add_swapShift ha hl i
    rw [h1, Equiv.swap_apply_left] at h2
    simp only [Matrix.of_apply]
    rw [h2]
  · have hl := isLeastBad_leastBad (hmem k hk)
    rw [mem_filter, Finset.Nat.mem_antidiagonalTuple] at hk ⊢
    refine ⟨(sum_swapShift ha hl).trans hk.1, _, _, (isLeastBad_swapShift ha hl).1,
      (isLeastBad_swapShift ha hl).2.1⟩
  · have hl := isLeastBad_leastBad (hmem k hk)
    have hl' := isLeastBad_swapShift ha hl
    have hu := (isLeastBad_leastBad (hmem _ (by
      have hk' := hk
      rw [mem_filter, Finset.Nat.mem_antidiagonalTuple] at hk' ⊢
      exact ⟨(sum_swapShift ha hl).trans hk'.1, _, _, hl'.1, hl'.2.1⟩))).unique hl'
    rw [hu.1, hu.2]
    exact swapShift_swapShift ha hl

end Involution

/-! ### The Pieri rule -/

section PieriRule

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The good tuples correspond to horizontal strips. -/
theorem sum_good_eq_sum_horizStrips (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ d) (x : Fin d → R)
    (m : ℕ) :
    ∑ k ∈ (Finset.Nat.antidiagonalTuple d m).filter
        (fun k => ¬ ∃ i, BadAt (shiftedRowLen μ d) k i),
      (Matrix.of fun i j => x i ^ (shiftedRowLen μ d j + k j)).det =
      ∑ ν ∈ horizStrips μ d m, (alternantMatrix ν x).det := by
  classical
  symm
  refine sum_bij (fun ν _ => fun j : Fin d => ν.rowLen j - μ.rowLen j) ?_ ?_ ?_ ?_
  · intro ν hν
    obtain ⟨hνd, hνc, hνi⟩ := mem_horizStrips.1 hν
    have hle : ∀ t, μ.rowLen t ≤ ν.rowLen t := YoungAux.rowLen_le_of_le hνi.1
    rw [mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_eq_sum_range (fun t => ν.rowLen t - μ.rowLen t) d,
        sum_tsub_distrib _ fun t _ => hle t, ← YoungAux.card_eq_sum_rowLen ν hνd,
        ← YoungAux.card_eq_sum_rowLen μ hμ, hνc]
      omega
    · rintro ⟨i, j, hij, hb⟩
      have h1 := hνi.2 i
      have h2 := ν.rowLen_anti (i + 1) j (Fin.lt_def.1 hij)
      have h3 := hle j
      have h4 : (i : ℕ) < j := hij
      have h5 := j.isLt
      simp only [shiftedRowLen] at hb
      omega
  · intro ν₁ h₁ ν₂ h₂ h
    obtain ⟨h₁d, -, h₁i⟩ := mem_horizStrips.1 h₁
    obtain ⟨h₂d, -, h₂i⟩ := mem_horizStrips.1 h₂
    refine YoungAux.ext_rowLen fun t => ?_
    by_cases ht : t < d
    · have := congrFun h ⟨t, ht⟩
      have := YoungAux.rowLen_le_of_le h₁i.1 t
      have := YoungAux.rowLen_le_of_le h₂i.1 t
      simp only at *
      omega
    · rw [(YoungAux.rowLen_eq_zero_iff _ _).2 (by omega),
        (YoungAux.rowLen_eq_zero_iff _ _).2 (by omega)]
  · intro k hk
    rw [mem_filter, Finset.Nat.mem_antidiagonalTuple] at hk
    obtain ⟨hsum, hgood⟩ := hk
    have hg : ∀ t (ht : t + 1 < d), μ.rowLen (t + 1) + k ⟨t + 1, ht⟩ ≤ μ.rowLen t := by
      intro t ht
      by_contra hc
      refine hgood ⟨⟨t, by omega⟩, ⟨t + 1, ht⟩, Fin.mk_lt_mk.2 (by omega), ?_⟩
      simp only [shiftedRowLen]
      omega
    let w : ℕ → ℕ := fun t => if h : t < d then μ.rowLen t + k ⟨t, h⟩ else 0
    have hw : Antitone w := antitone_nat_of_succ_le fun t => by
      by_cases ht : t + 1 < d
      · have := hg t ht
        simp only [w, ht, show t < d by omega, ↓reduceDIte]
        omega
      · simp only [w, ht, ↓reduceDIte]
        exact Nat.zero_le _
    have hwd : w d = 0 := by simp [w]
    let ν := YoungAux.ofRowFun w hw d hwd
    have hνrow : ∀ t, ν.rowLen t = w t := YoungAux.rowLen_ofRowFun w hw d hwd
    have hνd : ν.colLen 0 ≤ d := (YoungAux.rowLen_eq_zero_iff _ _).1 (by rw [hνrow, hwd])
    refine ⟨ν, mem_horizStrips.2 ⟨hνd, ?_, ?_, fun t => ?_⟩, ?_⟩
    · have hk : ∑ i, k i = ∑ t ∈ range d, (if h : t < d then k ⟨t, h⟩ else 0) := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => if h : t < d then k ⟨t, h⟩ else 0) d]
        simp
      rw [YoungAux.card_eq_sum_rowLen ν hνd, YoungAux.card_eq_sum_rowLen μ hμ, ← hsum, hk,
        ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_range] at ht
      simp [hνrow, w, ht]
    · refine YoungAux.le_of_rowLen_le fun t => ?_
      rw [hνrow]
      by_cases ht : t < d
      · simp only [w, ht, ↓reduceDIte]
        omega
      · rw [(YoungAux.rowLen_eq_zero_iff _ _).2 (by omega)]
        exact Nat.zero_le _
    · rw [hνrow]
      by_cases ht : t + 1 < d
      · simp only [w, ht, ↓reduceDIte]
        exact hg t ht
      · simp only [w, ht, ↓reduceDIte]
        exact Nat.zero_le _
    · funext j
      simp only [hνrow, w, j.isLt, ↓reduceDIte, Fin.eta]
      omega
  · intro ν hν
    have hle := YoungAux.rowLen_le_of_le (mem_horizStrips.1 hν).2.2.1
    congr 1
    ext i j
    simp only [alternantMatrix, Matrix.of_apply, shiftedRowLen]
    congr 1
    have := hle j
    omega

/-- **Bialternant Pieri rule**: `det (x_i ^ (μ + δ)_j) · h_m(x) = ∑_ν det (x_i ^ (ν + δ)_j)` over
horizontal strips `ν / μ` of size `m`. -/
theorem det_alternantMatrix_mul_tupleHsymm (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ d)
    (x : Fin d → R) (m : ℕ) :
    (alternantMatrix μ x).det * tupleHsymm x m =
      ∑ ν ∈ horizStrips μ d m, (alternantMatrix ν x).det := by
  classical
  have hA : alternantMatrix μ x = Matrix.of fun i j => x i ^ shiftedRowLen μ d j := rfl
  rw [hA, det_pow_mul_tupleHsymm, ← sum_filter_add_sum_filter_not _
    (fun k => ∃ i, BadAt (shiftedRowLen μ d) k i),
    sum_bad_eq_zero (strictAnti_shiftedRowLen μ d), zero_add,
    sum_good_eq_sum_horizStrips μ hμ x m]

/-- **Pieri rule**: `s_μ · h_m = ∑_ν s_ν` over horizontal strips `ν / μ` of size `m` with at most
`d` rows. -/
theorem schurPoly_mul_hsymm (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ d) (m : ℕ) (x : Fin d → ℝ) :
    schurPoly μ x * MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) ℝ m) =
      ∑ ν ∈ horizStrips μ d m, schurPoly ν x := by
  set X : Fin d → MvPolynomial (Fin d) ℝ := MvPolynomial.X
  have key : schurPoly μ X * tupleHsymm X m = ∑ ν ∈ horizStrips μ d m, schurPoly ν X := by
    have hV : (vandermondeRev X).det ≠ 0 :=
      det_vandermondeRev_ne_zero (MvPolynomial.X_injective (σ := Fin d) (R := ℝ))
    refine mul_right_cancel₀ hV ?_
    rw [sum_mul, mul_right_comm, schurPoly_mul_vandermonde μ hμ X,
      det_alternantMatrix_mul_tupleHsymm μ hμ X m]
    exact sum_congr rfl fun ν hν =>
      (schurPoly_mul_vandermonde ν (mem_horizStrips.1 hν).1 X).symm
  have h := congrArg (MvPolynomial.aeval x) key
  have hs : ∀ κ : YoungDiagram, MvPolynomial.aeval x (schurPoly κ X) = schurPoly κ x := by
    intro κ
    have := map_schurPoly (MvPolynomial.aeval x).toRingHom κ X
    simpa [X] using this
  have ht : MvPolynomial.aeval x (tupleHsymm X m) = tupleHsymm x m := by
    simp [tupleHsymm, X, map_sum, map_prod, map_pow]
  rw [map_mul, map_sum, hs, ht] at h
  simp only [hs] at h
  rw [aeval_hsymm_eq_tupleHsymm, h]

end PieriRule

/-! ### Products of complete homogeneous polynomials and the normalized Schur bound -/

theorem sum_range_interlaces {κ ν : YoungDiagram} (h : Interlaces κ ν) {K : ℕ} :
    ∀ N, K ≤ N → ∑ t ∈ range (N + 1), ν.rowLen t + ∑ t ∈ range K, κ.rowLen t ≤
      ∑ t ∈ range (K + 1), ν.rowLen t + ∑ t ∈ range N, κ.rowLen t := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact le_refl _
  | succ N hN ih =>
    rw [sum_range_succ ν.rowLen (N + 1), sum_range_succ κ.rowLen N]
    have := h.2 N
    omega

/-- **Expansion of `∏_t h_{l_t}`** into Schur polynomials of shapes dominating `l`, by iterating
the Pieri rule: a multiset `M` of shapes with at most `d` rows, of size `∑_{t<r} l_t`, whose partial
row sums dominate those of `l`, with `∏_{t<r} h_{l_t}(x) = ∑_{ν ∈ M} s_ν(x)`. -/
theorem exists_multiset_prod_hsymm (d : ℕ) (l : ℕ → ℕ) : ∀ r : ℕ,
    ∃ M : Multiset YoungDiagram,
      (∀ ν ∈ M, ν.colLen 0 ≤ d ∧ ν.card = ∑ t ∈ range r, l t ∧
        ∀ k, ∑ t ∈ range (min k r), l t ≤ ∑ t ∈ range k, ν.rowLen t) ∧
      ∀ x : Fin d → ℝ, ∏ t ∈ range r, MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) ℝ (l t)) =
        (M.map fun ν => schurPoly ν x).sum
  | 0 => by
    refine ⟨{⊥}, fun ν hν => ?_, fun x => ?_⟩
    · rw [Multiset.mem_singleton] at hν
      subst hν
      refine ⟨(YoungAux.rowLen_eq_zero_iff ⊥ d).1 (YoungAux.rowLen_bot _), by simp,
        fun k => by simp⟩
    · simp [schurPoly_empty]
  | r + 1 => by
    obtain ⟨M, hM, hMx⟩ := exists_multiset_prod_hsymm d l r
    refine ⟨M.bind fun κ => (horizStrips κ d (l r)).val, fun ν hν => ?_, fun x => ?_⟩
    · obtain ⟨κ, hκ, hνκ⟩ := Multiset.mem_bind.1 hν
      obtain ⟨hκd, hκc, hκdom⟩ := hM κ hκ
      obtain ⟨hνd, hνc, hνi⟩ := mem_horizStrips.1 (hνκ : ν ∈ horizStrips κ d (l r))
      refine ⟨hνd, by rw [hνc, hκc, sum_range_succ], fun k => ?_⟩
      rcases le_or_gt k r with hk | hk
      · rw [min_eq_left (by omega : k ≤ r + 1)]
        have := hκdom k
        rw [min_eq_left hk] at this
        exact this.trans (sum_le_sum fun t _ => YoungAux.rowLen_le_of_le hνi.1 t)
      · rw [min_eq_right (by omega : r + 1 ≤ k)]
        obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
        have h1 := sum_range_interlaces hνi (K := K) (d + K) (by omega)
        have h2 : ν.card = ∑ t ∈ range (d + K + 1), ν.rowLen t :=
          YoungAux.card_eq_sum_rowLen ν (by omega)
        have h3 : κ.card = ∑ t ∈ range (d + K), κ.rowLen t :=
          YoungAux.card_eq_sum_rowLen κ (by omega)
        have h4 := hκdom K
        rw [min_eq_right (by omega : r ≤ K)] at h4
        rw [sum_range_succ]
        omega
    · rw [prod_range_succ, hMx x, ← Multiset.sum_map_mul_right, Multiset.map_bind,
        Multiset.sum_bind]
      congr 1
      refine Multiset.map_congr rfl fun κ hκ => ?_
      rw [schurPoly_mul_hsymm κ (hM κ hκ).1 (l r) x]
      rfl

/-- **The normalized Schur bound**:
`s_μ(x) / f^μ ≤ (|μ|!)⁻¹ ∏_i μ_i! h_{μ_i}(x)` for `x ≥ 0` and `μ` with at most `d` rows. -/
theorem schurPoly_div_hookDim_le_prod_hsymm (μ : YoungDiagram) {d : ℕ} (hμ : μ.colLen 0 ≤ d)
    (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    schurPoly μ x / hookDim μ ≤ ((μ.card.factorial : ℝ))⁻¹ *
      ∏ i ∈ range (μ.colLen 0), ((μ.rowLen i).factorial : ℝ) *
        MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) ℝ (μ.rowLen i)) := by
  set r := μ.colLen 0 with hr
  obtain ⟨M, hM, hMx⟩ := exists_multiset_prod_hsymm d μ.rowLen r
  set H : (Fin d → ℝ) → ℝ := fun y => ∏ t ∈ range r,
    MvPolynomial.aeval y (MvPolynomial.hsymm (Fin d) ℝ (μ.rowLen t)) with hH
  set one : Fin d → ℝ := fun _ => 1 with hone
  have hcard : ∑ t ∈ range r, μ.rowLen t = μ.card :=
    (YoungAux.card_eq_sum_rowLen μ le_rfl).symm
  have hSra : schurPoly μ x * H one ≤ schurPoly μ one * H x := by
    simp only [hH]
    rw [hMx, hMx, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ fun ν hν => ?_
    obtain ⟨hνd, hνc, hνdom⟩ := hM ν hν
    have hdom : ∀ k, ∑ i ∈ range k, μ.rowLen i ≤ ∑ i ∈ range k, ν.rowLen i := by
      intro k
      refine le_trans (le_of_eq ?_) (hνdom k)
      rcases le_total k r with hk | hk
      · rw [min_eq_left hk]
      · rw [min_eq_right hk]
        refine (sum_subset (range_subset_range.2 hk) fun t _ ht' => ?_).symm
        rw [mem_range] at ht'
        exact (YoungAux.rowLen_eq_zero_iff μ t).2 (by omega)
    have := schurPoly_mul_le_of_dominates (hνc.trans hcard) hνd hμ hdom hx
    simp only [hone]
    linarith
  have hrow : ∀ t ∈ range r, schurPoly (rowDiagram (μ.rowLen t)) one =
      MvPolynomial.aeval one (MvPolynomial.hsymm (Fin d) ℝ (μ.rowLen t)) := fun t _ =>
    schurPoly_one_row _ _
  have hH1 : 0 < H one := prod_pos fun t ht => by
    rw [← hrow t ht]
    rw [mem_range] at ht
    exact schurPoly_one_pos _ ((colLen_rowDiagram_le _).trans (by omega))
  have hHx : 0 ≤ H x := prod_nonneg fun t _ => by
    rw [← schurPoly_one_row]
    exact schurPoly_nonneg _ hx
  set F : ℝ := ∏ t ∈ range r, ((μ.rowLen t).factorial : ℝ) with hF
  have hFpos : 0 < F := prod_pos fun t _ => Nat.cast_pos.2 (Nat.factorial_pos _)
  have hhd := hookDim_pos μ
  have hn : (0 : ℝ) < μ.card.factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hK := factorial_mul_schurPoly_div_le_one μ hμ
  rw [← hr, prod_congr rfl fun t ht => by rw [hrow t ht], prod_mul_distrib, ← hF] at hK
  change (μ.card.factorial : ℝ) * schurPoly μ one / (hookDim μ * (F * H one)) ≤ 1 at hK
  rw [div_le_one (mul_pos hhd (mul_pos hFpos hH1))] at hK
  have hprod : ∏ i ∈ range r, ((μ.rowLen i).factorial : ℝ) *
      MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) ℝ (μ.rowLen i)) = F * H x :=
    prod_mul_distrib
  rw [hprod, div_le_iff₀ hhd]
  have e1 : schurPoly μ x * (μ.card.factorial : ℝ) * H one ≤
      hookDim μ * F * H x * H one := by
    calc schurPoly μ x * (μ.card.factorial : ℝ) * H one
        = (schurPoly μ x * H one) * (μ.card.factorial : ℝ) := by ring
      _ ≤ (schurPoly μ one * H x) * (μ.card.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hSra hn.le
      _ = ((μ.card.factorial : ℝ) * schurPoly μ one) * H x := by ring
      _ ≤ (hookDim μ * (F * H one)) * H x := mul_le_mul_of_nonneg_right hK hHx
      _ = hookDim μ * F * H x * H one := by ring
  have e2 := le_of_mul_le_mul_right e1 hH1
  rw [show (μ.card.factorial : ℝ)⁻¹ * (F * H x) * hookDim μ =
    hookDim μ * F * H x / μ.card.factorial by field_simp, le_div_iff₀ hn]
  exact e2

end Lieb
