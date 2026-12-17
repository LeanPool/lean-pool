/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Permanent.ComplexWick

/-! # Mixed Gaussian integrals for all cofactors

Keep the Gram dimension fixed when deleting a row and column.
The Gaussian law then stays the same in the three integrals used
to complete the square.
-/

public section
namespace Lieb.Information
open Matrix Finset MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {c : ℝ}

/-- The product of the shifted squared magnitudes used to clear reciprocal factors. -/
@[expose] noncomputable def weight (c : ℝ) (η : Fin n → ℂ) :=
  ∏ i, (‖η i‖^2 + c)

/-- The entry of the quadratic form after all coordinate factors except the indicated slots are
included. -/
@[expose] noncomputable def cofactor (c : ℝ) (η : Fin n → ℂ) (j k : Fin n) :=
  ∏ l, ((if l = k then 1 else η l) * (if l = j then 1 else star (η l)) +
    (if ¬l = k ∧ ¬l = j then (c : ℂ) else 0))

/-- The cofactor quadratic form evaluated on the given vector. -/
@[expose] noncomputable def quad (c : ℝ) (η u : Fin n → ℂ) :=
  ∑ j, star (u j) * ∑ k, cofactor c η j k * u k

/-- The representation of a matrix as the Gram product of b with a scalar diagonal shift. -/
@[expose] def Model (c : ℝ) (b : Matrix (Fin n) κ ℂ) (D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, D i j = (∑ r, b i r * star (b j r)) + if i = j then (c : ℂ) else 0

/-- Removes one row from the factor matrix. -/
@[expose] def erase (b : Matrix (Fin (n + 1)) κ ℂ) (i : Fin (n + 1)) :=
  b.submatrix i.succAbove id

omit [DecidableEq κ] in
theorem erase_apply (b : Matrix (Fin (n + 1)) κ ℂ) (i : Fin (n + 1)) (z : κ → ℂ) :
    erase b i *ᵥ z = (b *ᵥ z) ∘ i.succAbove := rfl

omit [DecidableEq κ] in
theorem weight_split (η : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    weight c η = (‖η i‖^2 + c) * weight c (η ∘ i.succAbove) :=
  Fin.prod_univ_succAbove (fun l => ‖η l‖^2+c) i

omit [DecidableEq κ] in
theorem weight_nonneg (hc : 0 < c) (η : Fin n → ℂ) : 0 ≤ weight c η :=
  prod_nonneg fun _ _ => by positivity

namespace Model

omit [DecidableEq κ] in
theorem weigh {b : Matrix (Fin n) κ ℂ} {D : Matrix (Fin n) (Fin n) ℂ}
    (h : Model c b D) (hc : 0 < c) :
    Integrable (fun z => weight c (b *ᵥ z)) (stdComplexGaussian κ) ∧
    (∫ z, weight c (b *ᵥ z) ∂stdComplexGaussian κ) = D.permanent.re := by
  obtain ⟨hi,he⟩ := integrable_and_integral_prod_normSq_add b hc.le h
  refine ⟨hi.re.congr (ae_of_all _ fun z => Complex.ofReal_re _), ?_⟩
  rw [he, integral_complex_ofReal, Complex.ofReal_re]
  rfl

variable {b : Matrix (Fin (n + 1)) κ ℂ} {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

omit [DecidableEq κ] in
theorem drop (h : Model c b D) (i : Fin (n + 1)) : Model c (erase b i) (delMat i D) := by
  intro j k
  simp [delMat, erase, h _ _]

omit [DecidableEq κ] in
theorem minor (h : Model c b D) (hc : 0 < c) (j k : Fin (n + 1)) :
    Integrable (fun z => cofactor c (b *ᵥ z) j k) (stdComplexGaussian κ) ∧
    (∫ z, cofactor c (b *ᵥ z) j k ∂stdComplexGaussian κ) = permHessian D j k := by
  let s := Real.sqrt c
  have hs : s^2 = c := Real.sq_sqrt hc.le
  have hDg : ∀ p q, D p q = ∑ r, augGram b s p r * star (augGram b s q r) := by
    intro p q
    rw [augGram_gram b s p q, hs, h p q]
  have hw := integral_wick (fun a => augGram b s (k.succAbove a))
    (fun a => augGram b s (j.succAbove a))
  have hiw := integrable_wick (fun a => augGram b s (k.succAbove a))
    (fun a => augGram b s (j.succAbove a))
  have hM : (Matrix.of fun a a' => ∑ r, augGram b s (k.succAbove a) r *
      star (augGram b s (j.succAbove a') r)) = D.submatrix k.succAbove j.succAbove := by
    ext a a'; simp [hDg]
  have hpt : ∀ w : κ ⊕ Fin (n+1) → ℂ,
      ∏ a, (∑ r, augGram b s (k.succAbove a) r * w r) *
        star (∑ r, augGram b s (j.succAbove a) r * w r) =
      ∏ l, (if l = k then 1 else ∑ r, augGram b s l r * w r) *
        (if l = j then 1 else star (∑ r, augGram b s l r * w r)) := by
    intro w
    rw [prod_mul_distrib, prod_mul_distrib,
      Fin.prod_univ_succAbove (fun l => if l = k then (1 : ℂ) else ∑ r, augGram b s l r * w r) k,
      Fin.prod_univ_succAbove
        (fun l => if l = j then (1 : ℂ) else star (∑ r, augGram b s l r * w r)) j]
    simp [Fin.succAbove_ne]
  obtain ⟨hi, he⟩ := integral_augGram_split b s (· = k) (· = j) (hiw.congr (ae_of_all _ hpt))
  rw [hs] at hi he
  refine ⟨hi, ?_⟩
  rw [permHessian, of_apply, ← hM, ← hw]
  simp_rw [hpt]
  exact he.symm

omit [DecidableEq κ] in
theorem quadratic (h : Model c b D) (hc : 0 < c) (u : Fin (n + 1) → ℂ) :
    Integrable (fun z => (quad c (b *ᵥ z) u).re) (stdComplexGaussian κ) ∧
    (∫ z, (quad c (b *ᵥ z) u).re ∂stdComplexGaussian κ) =
      (star u ⬝ᵥ (permHessian D *ᵥ u)).re := by
  have hi : Integrable (fun z => quad c (b *ᵥ z) u) (stdComplexGaussian κ) :=
    integrable_finsetSum _ fun j _ => (integrable_finsetSum _ fun k _ =>
      ((h.minor hc j k).1.mul_const _)).const_mul _
  refine ⟨hi.re, (integral_re hi).trans (congrArg Complex.re ?_)⟩
  unfold quad
  rw [integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun k _ =>
    ((h.minor hc j k).1.mul_const _)).const_mul _]
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => (h.minor hc j k).1.mul_const _]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, (h.minor hc j k).2]

end Model
end Lieb.Information
