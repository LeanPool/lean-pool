/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Construct
import Mathlib.Tactic.LinearCombination

/-! # Evaluation over the complex numbers

Real and imaginary parts preserve the homogeneous degree.
Complex evaluations at the two points of a conjugate pair determine
the evaluation of the real part without making any choice of basis. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Division
open scoped ComplexConjugate

/-- Ternary polynomials with complex coefficients. -/
abbrev CForm := Poly ℂ
/-- The complex affine plane with coordinates in the chart `Z = 1`. -/
abbrev CPoint := ℂ × ℂ

/-- The ring homomorphism extending real coefficients of ternary polynomials to complex ones. -/
def extend : Form →+* CForm := MvPolynomial.map Complex.ofRealHom

/-- The inclusion of the real affine plane in the complex affine plane. -/
def realPoint (p : Point) : CPoint := (p.1, p.2)
/-- Complex conjugation in both affine coordinates. -/
def conjugate (z : CPoint) : CPoint := (conj z.1, conj z.2)
/-- Evaluation of a real ternary polynomial at the complex point `(z₁, z₂, 1)`. -/
def atC (z : CPoint) : Form →ₐ[ℝ] ℂ := aeval (pt z)

theorem atC_extend (z : CPoint) (f : Form) : eval (pt z) (extend f) = atC z f := by
  rw [extend, eval_map, atC, aeval_def]
  rfl

theorem atC_real (p : Point) (f : Form) : atC (realPoint p) f = (onChart f p : ℂ) := by
  rw [← atC_extend]
  induction f using MvPolynomial.induction_on with
  | C c => simp [extend, onChart]
  | add a b h k => simp only [map_add, h, k, onChart, Complex.ofReal_add]
  | mul_X a i h =>
    rw [map_mul, map_mul, h]
    fin_cases i <;> simp [onChart, extend, realPoint, pt, affine]

theorem atC_conj (z : CPoint) (f : Form) : atC (conjugate z) f = conj (atC z f) := by
  rw [← atC_extend, ← atC_extend]
  induction f using MvPolynomial.induction_on with
  | C c => simp [extend]
  | add a b h k => simp only [map_add, h, k]
  | mul_X a i h =>
    rw [map_mul, map_mul, h]
    fin_cases i <;> simp [extend, conjugate, pt]

/-- The determinant of the two affine gradients of `f` and `g` at a complex point. -/
def jacC (f g : Form) (z : CPoint) : ℂ :=
  atC z (pderiv 0 f) * atC z (pderiv 1 g) - atC z (pderiv 1 f) * atC z (pderiv 0 g)

theorem jacC_real (f g : Form) (p : Point) :
    jacC f g (realPoint p) = (jacobian f g p : ℂ) := by
  simp only [jacC, jacobian, atC_real, Complex.ofReal_mul, Complex.ofReal_sub]

theorem jacC_conj (f g : Form) (z : CPoint) :
    jacC f g (conjugate z) = conj (jacC f g z) := by
  simp only [jacC, atC_conj, map_mul, map_sub]

theorem split_complex {n : ℕ} {p : CForm} (hp : p.IsHomogeneous n) :
    ∃ a b : Form, a.IsHomogeneous n ∧ b.IsHomogeneous n ∧
      p = extend a + C Complex.I * extend b := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨a, b, ha, hb, hp⟩ := hp
    obtain ⟨c, d, hc, hd, hq⟩ := hq
    refine ⟨a + c, b + d, ha.add hc, hb.add hd, ?_⟩
    rw [hp, hq, map_add, map_add]
    ring
  | monomial d z hd =>
    have he : d.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hd
    refine ⟨monomial d z.re, monomial d z.im, isHomogeneous_monomial _ he,
      isHomogeneous_monomial _ he, ?_⟩
    simp only [extend, map_monomial, Complex.ofRealHom_eq_coe, C_mul_monomial,
      ← map_add, mul_comm Complex.I, Complex.re_add_im]

/-- At a conjugation-stable assignment of complex values it suffices to
retain the real part of an interpolating polynomial. -/
theorem real_part {n : ℕ} {p : CForm} (hp : p.IsHomogeneous n) :
    ∃ a : Form, a.IsHomogeneous n ∧ ∀ z : CPoint, ∀ w : ℂ, eval (pt z) p = w →
      eval (pt (conjugate z)) p = conj w → atC z a = w := by
  obtain ⟨a, b, ha, _, rfl⟩ := split_complex hp
  refine ⟨a, ha, ?_⟩
  intro z w h h'
  simp only [map_add, map_mul, eval_C, atC_extend, atC_conj] at h h'
  have he := congrArg (conj : ℂ → ℂ) h'
  simp only [map_add, map_mul, starRingEnd_self_apply, Complex.conj_I] at he
  linear_combination h / 2 + he / 2

end ForgetDB.Harmonics.Signed
