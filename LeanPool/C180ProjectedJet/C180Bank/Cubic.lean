/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180ReviewModel.ProjectedJet
import Mathlib.Tactic.Abel
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! The full mixed cubic in two independent lattice coordinates. The
payload on the first line is a finite Laurent polynomial, not a single
harmonic. The selected target m need not be primitive. -/

@[expose] public section

noncomputable section
open AddMonoidAlgebra Finset Complex
open scoped ComplexConjugate

namespace C180.Bank

/-- Two integer Fourier coordinates for a row plane. -/
abbrev Freq := ℤ × ℤ
/-- Finite Fourier coefficient array on the row plane. -/
abbrev PlanePoly := FourierPoly Freq

/-- The second-coordinate frequency is fixed on every nonzero coefficient. -/
def degree (k : ℤ) (P : PlanePoly) : Prop := ∀ j : Freq, P.coeff j ≠ 0 → j.2 = k

/-- Additive map extracting the constant Fourier coefficient. -/
def meanTerm {G : Type*} [Zero G] : FourierPoly G →+ ℂ where
  toFun P := P.coeff 0
  map_zero' := by simp
  map_add' := by simp

theorem degree_single (k : Freq) (c : ℂ) : degree k.2 (single k c) := by
  classical
  intro h hh
  by_contra! d
  exact hh (by rw [coeff_single, Finsupp.single_eq_of_ne (fun p => d (congrArg Prod.snd p))])

theorem degree_add {i : ℤ} {P Q : PlanePoly} (p : degree i P) (q : degree i Q) :
    degree i (P + Q) := by
  intro k hk
  by_contra! h
  exact hk (by simp [show P.coeff k = 0 from not_not.mp (mt (p k) h),
    show Q.coeff k = 0 from not_not.mp (mt (q k) h)])

theorem degree_mul {i j : ℤ} {P Q : PlanePoly} (p : degree i P) (q : degree j Q) :
    degree (i + j) (P * Q) := by
  classical
  intro k hk
  have h : k ∈ (P * Q).coeff.support := Finsupp.mem_support_iff.mpr hk
  have e := support_coeff_mul_subset P Q h
  rcases Finset.mem_image.mp e with ⟨⟨a, b⟩, h, eq⟩
  have s := Finset.mem_product.mp h
  have aa := p a (Finsupp.mem_support_iff.mp s.1)
  have bb := q b (Finsupp.mem_support_iff.mp s.2)
  change a + b = k at eq
  rw [←eq]
  exact congrArg₂ (·+·) aa bb

theorem mean_term_vanish {k : ℤ} {P : PlanePoly} (ne : k ≠ 0) (h : degree k P) :
    meanTerm P = 0 := by
  by_contra! nz
  exact ne (h 0 nz).symm

/-- The two oriented reference frequencies with positive second coordinate. -/
def positiveBank (m : ℤ) (a b : ℂ) : PlanePoly := single (0, 1) a + single (m, 1) b
/-- The reflected reference frequencies with conjugate coefficients. -/
def negativeBank (m : ℤ) (a b : ℂ) : PlanePoly := single (0, -1) (conj a) + single (-m, -1)
  (conj b)

theorem canceled_cube_terms {P U W : PlanePoly} (p : degree 0 P) (u : degree 1 U) (w : degree
  (-1) W) :
    meanTerm ((P + U + W) ^ 3) - meanTerm (P ^ 3) = 6 * meanTerm (P * U * W) := by
  have split : (P + U + W) ^ 3 =
      P ^ 3 + U * U * U + W * W * W +
      (3 : ℕ) • (P * P * U) + (3 : ℕ) • (P * P * W) +
      (3 : ℕ) • (P * U * U) + (3 : ℕ) • (P * W * W) +
      (3 : ℕ) • (U * U * W) + (3 : ℕ) • (U * W * W) + (6 : ℕ) • (P * U * W) := by
    simp only [nsmul_eq_mul]
    ring
  rw [split]
  have uuu := mean_term_vanish (by norm_num : (1 + 1 + 1 : ℤ) ≠ 0) (degree_mul (degree_mul u u) u)
  have www := mean_term_vanish (by norm_num : (-1 + -1 + -1 : ℤ) ≠ 0) (degree_mul (degree_mul w
    w) w)
  have ppu := mean_term_vanish (by norm_num : (0 + 0 + 1 : ℤ) ≠ 0) (degree_mul (degree_mul p p) u)
  have ppw := mean_term_vanish (by norm_num : (0 + 0 + -1 : ℤ) ≠ 0) (degree_mul (degree_mul p p) w)
  have puu := mean_term_vanish (by norm_num : (0 + 1 + 1 : ℤ) ≠ 0) (degree_mul (degree_mul p u) u)
  have pww := mean_term_vanish (by norm_num : (0 + -1 + -1 : ℤ) ≠ 0) (degree_mul (degree_mul p
    w) w)
  have uuw := mean_term_vanish (by norm_num : (1 + 1 + -1 : ℤ) ≠ 0) (degree_mul (degree_mul u u) w)
  have uww := mean_term_vanish (by norm_num : (1 + -1 + -1 : ℤ) ≠ 0) (degree_mul (degree_mul u
    w) w)
  simp only [map_add, map_nsmul, uuu, www, ppu, ppw, puu, pww, uuw, uww, nsmul_zero, add_zero]
  rw [nsmul_eq_mul]
  ring

theorem mean_shift (P : PlanePoly) (k : Freq) (c : ℂ) :
    meanTerm (P * single k c) = P.coeff (-k) * c := by
  change (P * single k c).coeff 0 = P.coeff (-k) * c
  rw [coeff_mul_single_eq_coeff_mul (-k)]
  intro m _
  simpa only [zero_sub] using (eq_sub_iff_add_eq (a := m) (b := 0) (c := k)).symm

theorem two_conjugate_re (z : ℂ) : z + conj z = ((2 * z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp; ring

theorem compared_cubic (P : PlanePoly) (m : ℤ) (a b : ℂ) (p : degree 0 P)
    (p0 : P.coeff 0 = 0) (realMode : P.coeff (-m, 0) = conj (P.coeff (m, 0))) :
    meanTerm ((P + tone (0, 1) a + tone (m, 1) b) ^ 3) - meanTerm (P ^ 3) =
      ((12 * (P.coeff (m, 0) * a * conj b).re : ℝ) : ℂ) := by
  let U := positiveBank m a b
  let W := negativeBank m a b
  have u : degree 1 U := degree_add (degree_single _ _) (degree_single _ _)
  have w : degree (-1) W := degree_add (degree_single _ _) (degree_single _ _)
  have form : P + tone (0, 1) a + tone (m, 1) b = P + U + W := by
    unfold tone U W positiveBank negativeBank
    have e : (-(0, 1) : Freq) = (0, -1) := rfl
    have f : (-(m, 1) : Freq) = (-m, -1) := rfl
    rw [e, f]
    abel
  rw [form, canceled_cube_terms p u w]
  have h : meanTerm (P * U * W) = (P.coeff (m, 0) * a * conj b) + conj (P.coeff (m, 0) * a *
    conj b) := by
    dsimp only [U, W, positiveBank, negativeBank]
    simp only [mul_add, add_mul, mul_assoc, single_mul_single, map_add, mean_shift]
    simp only [Prod.mk_add_mk, Prod.neg_mk, Int.zero_add, Int.add_zero,
      Int.add_right_neg, Int.neg_neg]
    norm_num
    rw [show (0, 0) = (0 : Freq) by rfl, p0, realMode]
    simp
    ring
  rw [h, two_conjugate_re, Complex.ofReal_mul, Complex.ofReal_mul]
  push_cast
  ring

theorem tone_no_cubic (k : Freq) (a : ℂ) (hk : k.2 = 1) :
    meanTerm ((tone k a) ^ 3) = 0 := by
  have ep : degree 1 (single k a : PlanePoly) := hk ▸ degree_single k a
  have en : degree (-1) (single (-k) (conj a) : PlanePoly) := by
    simpa [hk] using degree_single (-k) (conj a)
  have e := canceled_cube_terms (P := 0) (U := single k a) (W := single (-k) (conj a))
    (by simp [degree]) ep en
  simpa [tone] using e

end C180.Bank
