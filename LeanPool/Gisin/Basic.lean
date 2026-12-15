/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Lean Pool changed this file to use its module paths and pinned Mathlib. -/
module

public import LeanPool.Gisin.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Matrix.Hermitian

/-!
# Correlations as traces, and the classical bound for product vectors
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Gisin

variable {m n : Type*}

variable [Fintype m] [Fintype n]

/-- `⟨ψ, (A ⊗ B) ψ⟩ = tr(Ψᴴ A Ψ Bᵀ)`, with `Ψ` the coefficient matrix. -/
lemma corr_eq_trace (ψ : m × n → ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    corr ψ A B = trace ((coeff ψ)ᴴ * (A * coeff ψ * Bᵀ)) := by
  change star (vec (coeff ψ)ᵀ) ⬝ᵥ (kroneckerMap (· * ·) A B *ᵥ vec (coeff ψ)ᵀ) = _
  rw [kronecker_mulVec_vec, star_vec_dotProduct_vec, ← trace_transpose]
  simp only [transpose_mul, transpose_transpose, conjTranspose_transpose_eq_transpose_conjTranspose]
  rw [← Matrix.mul_assoc A, trace_mul_comm]

/-- The squared norm `Σ ‖ψ x‖²` as `tr(Ψᴴ Ψ)`. -/
lemma trace_conjTranspose_mul_self (ψ : m × n → ℂ) :
    trace ((coeff ψ)ᴴ * coeff ψ) = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, coeff_apply,
    Fintype.sum_prod_type]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- `⟨w, w⟩` is real. -/
lemma star_dotProduct_self_im (w : m → ℂ) : (star w ⬝ᵥ w).im = 0 := by
  rw [dotProduct, Complex.im_sum]
  exact Finset.sum_eq_zero fun x _ => by simp [Complex.mul_im]; ring

/-- `⟨w, w⟩` has non-negative real part. -/
lemma star_dotProduct_self_re_nonneg (w : m → ℂ) : 0 ≤ (star w ⬝ᵥ w).re := by
  rw [dotProduct, Complex.re_sum]
  exact Finset.sum_nonneg fun x _ => by
    simp only [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
    exact Complex.normSq_nonneg _

/-- For Hermitian `A` and `B`, the correlation `⟨ψ, (A ⊗ B) ψ⟩` is real, since `A ⊗ B` is
Hermitian. So taking the real part in `chsh` loses nothing. -/
lemma corr_im {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ : m × n → ℂ) : (corr ψ A B).im = 0 := by
  have hK : (kronecker A B).IsHermitian := by
    have h := conjTranspose_kronecker A B
    rw [hA.eq, hB.eq] at h
    exact h
  have h := hK.im_star_dotProduct_mulVec_self ψ
  rw [corr]
  simpa only [RCLike.im_to_complex] using h

section Observable

variable [DecidableEq m]

/-- For an observable `A` and `s = ±1`, `‖(1 + sA) v‖² = 2 (‖v‖² + s ⟨v, A v⟩)`. -/
lemma dotProduct_one_add_smul {A : Matrix m m ℂ} (hA : IsObservable A) (s : ℝ) (hs : s * s = 1)
    (v : m → ℂ) :
    star ((1 + (s : ℂ) • A) *ᵥ v) ⬝ᵥ ((1 + (s : ℂ) • A) *ᵥ v) =
      2 * (star v ⬝ᵥ v + s * (star v ⬝ᵥ (A *ᵥ v))) := by
  have hs' : (s : ℂ) * s = 1 := by exact_mod_cast hs
  have hH : (1 + (s : ℂ) • A)ᴴ = 1 + (s : ℂ) • A := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, hA.1.eq, Complex.star_def,
      Complex.conj_ofReal]
  have hsq : (1 + (s : ℂ) • A) * (1 + (s : ℂ) • A) = (2 : ℂ) • (1 + (s : ℂ) • A) := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hA.2, hs',
      two_smul, one_smul]
    abel
  rw [star_mulVec, hH, ← dotProduct_mulVec, mulVec_mulVec, hsq, smul_mulVec, dotProduct_smul,
    add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]

/-- For an observable `A`, `⟨v, A v⟩` is real. -/
lemma im_of_isObservable {A : Matrix m m ℂ} (hA : IsObservable A) (v : m → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  simpa only [RCLike.im_to_complex] using hA.1.im_star_dotProduct_mulVec_self v

/-- For an observable `A`, `|⟨v, A v⟩| ≤ ‖v‖²`. -/
lemma abs_re_le_of_isObservable {A : Matrix m m ℂ} (hA : IsObservable A) (v : m → ℂ) :
    |(star v ⬝ᵥ (A *ᵥ v)).re| ≤ (star v ⬝ᵥ v).re := by
  have key : ∀ s : ℝ, s * s = 1 → 0 ≤ (star v ⬝ᵥ v).re + s * (star v ⬝ᵥ (A *ᵥ v)).re := by
    intro s hs
    have h0 := star_dotProduct_self_re_nonneg ((1 + (s : ℂ) • A) *ᵥ v)
    rw [dotProduct_one_add_smul hA s hs] at h0
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, im_of_isObservable hA,
      star_dotProduct_self_im] at h0
    nlinarith
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

end Observable

/-- The four-term CHSH combination is bounded by `2αβ` when its entries are. -/
lemma chsh_real_bound {x₀ x₁ y₀ y₁ α β : ℝ} (hα : 0 ≤ α) (hx₀ : |x₀| ≤ α) (hx₁ : |x₁| ≤ α)
    (hy₀ : |y₀| ≤ β) (hy₁ : |y₁| ≤ β) :
    |x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁| ≤ 2 * (α * β) := by
  have e : x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁ = x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁) := by ring
  have h1 : |x₀ * (y₀ + y₁)| ≤ α * |y₀ + y₁| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx₀ (abs_nonneg _)
  have h2 : |x₁ * (y₀ - y₁)| ≤ α * |y₀ - y₁| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx₁ (abs_nonneg _)
  have h3 : |y₀ + y₁| + |y₀ - y₁| ≤ 2 * β := by
    obtain ⟨a1, a2⟩ := abs_le.1 hy₀
    obtain ⟨b1, b2⟩ := abs_le.1 hy₁
    rcases abs_cases (y₀ + y₁) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (y₀ - y₁) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> linarith
  rw [e]
  calc |x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁)|
      ≤ |x₀ * (y₀ + y₁)| + |x₁ * (y₀ - y₁)| := abs_add_le _ _
    _ ≤ α * |y₀ + y₁| + α * |y₀ - y₁| := add_le_add h1 h2
    _ = α * (|y₀ + y₁| + |y₀ - y₁|) := by ring
    _ ≤ α * (2 * β) := mul_le_mul_of_nonneg_left h3 hα
    _ = 2 * (α * β) := by ring

/-- The correlation of a product vector factorises. -/
lemma corr_product (a : m → ℂ) (b : n → ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    corr (fun p : m × n => a p.1 * b p.2) A B =
      (star a ⬝ᵥ (A *ᵥ a)) * (star b ⬝ᵥ (B *ᵥ b)) := by
  have h1 : kronecker A B *ᵥ (fun p : m × n => a p.1 * b p.2) =
      fun p => (A *ᵥ a) p.1 * (B *ᵥ b) p.2 := by
    ext ⟨i, j⟩
    simp only [mulVec, dotProduct, kronecker, kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring
  rw [corr, h1]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul']
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Gisin
