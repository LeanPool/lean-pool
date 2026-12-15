/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185General.Buckets
public import Mathlib.Algebra.Polynomial.Div

/-! Native signed fourth coefficients on the literal ternary polynomial
fit. A disconnected wildcard test can only inherit a changed run across
a side with no positive letter. -/

@[expose] public section

noncomputable section
open C185General C185Grade MeasureTheory Polynomial Finset
namespace C185Changed

/-- Every letter of the cell is zero. -/
def zeroword {m : ℕ} (a : Cell m) : Prop := ∀ i, a i=0

instance zeroDecision {m : ℕ} (a : Cell m) : Decidable (zeroword a) :=
  inferInstanceAs (Decidable (∀ i, a i=0))

/-- The coefficient of degree four in the first polynomial minus the second. -/
def fourth (p q : ℝ[X]) : ℝ := (p-q).coeff 4

/-- Observation polynomial for a cell under the selected material. -/
def test (P : Pair) (v : Bool) {m : ℕ} (a : Cell m) : ℝ[X] :=
  testPoly (P v).μ (P v).slope a

/-- The fourth-order observation gap of a cell, true material minus false material. -/
def gap (P : Pair) {m : ℕ} (a : Cell m) : ℝ := fourth (test P true a) (test P false a)

/-- The true-minus-false fourth-order gap of the observation polynomial for a run. -/
def runGap (P : Pair) {m : ℕ} (w : Word m) : ℝ :=
  fourth (runPoly w (P true).μ (P true).slope) (runPoly w (P false).μ (P false).slope)

theorem zero_split {m : ℕ} (a : Cell m) (j : Fin m) (h : a j = 0) :
    zeroword a ↔ zeroword (leftPart a j) ∧ zeroword (rightPart a j) := by
  constructor
  · intro z
    exact ⟨fun i => z _, fun i => z _⟩
  · rintro ⟨L,R⟩ i
    rcases lt_trichotomy i.val j.val with l|e|r
    · exact L ⟨i.val,l⟩
    · rwa [Fin.ext e]
    · let i' : Fin (m-j.val-1) := ⟨i.val-j.val-1,by have := i.isLt;omega⟩
      have e : (⟨j.val+1+i'.val,by have :=i'.isLt;omega⟩ : Fin m)=i := by
        apply Fin.ext; dsimp [i']; omega
      simpa only [rightPart,e] using R i'

theorem run_constant {m : ℕ} (w : Word m) (μ : Measure ℝ) (c : ℝ) :
    (runPoly w μ c).coeff 0 = if m=0 then 1 else 0 := by
  by_cases h : m=0
  · simp [runPoly,h]
  · have k := positive_cost w (by omega)
    by_cases h4 : e w ≤ 4
    · by_cases ex : exceptional w
      · simp [runPoly,h,h4,ex,k.ne'.symm]
      · simp [runPoly,h,h4,ex,k.ne'.symm]
    · simp [runPoly,h,h4]

theorem test_constant (P : Pair) (v : Bool) :
    ∀ m (a : Cell m), (test P v a).coeff 0 = if zeroword a then 1 else 0 := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro a
    by_cases hz : ∃ j, a j=0
    · let j := hz.choose
      have hj := hz.choose_spec
      rw [test,testPoly,dite_eq_left hz,mul_coeff_zero]
      change (test P v (leftPart a j)).coeff 0 * (test P v (rightPart a j)).coeff 0 = _
      rw [ih _ j.isLt,ih _ (by have :=j.isLt;omega)]
      by_cases l : zeroword (leftPart a j) <;> by_cases r : zeroword (rightPart a j) <;> simp
        [l,r,zero_split a j hj]
    · rw [test,testPoly,dite_eq_right hz,run_constant]
      by_cases hm : m=0
      · subst m
        have z : zeroword a := fun i=>Fin.elim0 i
        simp [z]
      · have z : ¬zeroword a := fun h=>hz ⟨⟨0,by omega⟩,h _⟩
        simp [hm,z]

/-- Stronger than low-coefficient agreement: the entire connected run
difference is exactly a single degree-four monomial, or is zero. -/
theorem run_diff_monomial (P : Pair) (M : submatch P) {m : ℕ} (w : Word m) :
    ∃ a : ℝ, runPoly w (P true).μ (P true).slope -
      runPoly w (P false).μ (P false).slope = C a*X^4 := by
  by_cases hm : m=0
  · exact ⟨0,by simp [runPoly,hm]⟩
  by_cases h4 : e w ≤ 4
  · by_cases h : e w=4
    · by_cases ex : exceptional w
      · refine ⟨alpha w (P true).μ (P true).slope-alpha w (P false).μ (P false).slope -
          (alpha mate (P true).μ (P true).slope/3-alpha mate (P false).μ (P false).slope/3),?_⟩
        simp only [runPoly,ite_eq_right hm,h,le_refl,ite_true,ite_eq_left ex,C_sub]
        ring
      · refine ⟨alpha w (P true).μ (P true).slope-alpha w (P false).μ (P false).slope,?_⟩
        simp only [runPoly,ite_eq_right hm,h,le_refl,ite_true,ite_eq_right ex,sub_zero,C_sub]
        ring
    · have a := M m (by omega) w (by omega)
      by_cases ex : exceptional w
      · refine ⟨alpha mate (P false).μ (P false).slope/3-alpha mate (P true).μ (P true).slope/3,?_⟩
        simp only [runPoly,ite_eq_right hm,ite_eq_left h4,ite_eq_left ex,a,C_sub]
        ring
      · exact ⟨0,by simp [runPoly,hm,h4,ex,a]⟩
  · exact ⟨0,by simp [runPoly,hm,h4]⟩

theorem test_divisible (P : Pair) (M : submatch P) :
    ∀ m (a : Cell m), (X:ℝ[X])^4 ∣ test P true a-test P false a := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro a
    by_cases hz : ∃ j,a j=0
    · let j := hz.choose
      simp only [test]
      rw [testPoly,testPoly,dite_eq_left hz,dite_eq_left hz]
      change (X:ℝ[X])^4 ∣ test P true (leftPart a j)*test P true (rightPart a j) -
        test P false (leftPart a j)*test P false (rightPart a j)
      rw [show test P true (leftPart a j)*test P true (rightPart a j) -
        test P false (leftPart a j)*test P false (rightPart a j) =
        (test P true (leftPart a j)-test P false (leftPart a j))*test P true (rightPart a j)+
        test P false (leftPart a j)*(test P true (rightPart a j)-test P false (rightPart a j))
          by ring]
      exact dvd_add (dvd_mul_of_dvd_left (ih _ j.isLt _) _)
        (dvd_mul_of_dvd_right (ih _ (by have :=j.isLt;omega) _) _)
    · simp only [test]
      rw [testPoly,testPoly,dite_eq_right hz,dite_eq_right hz]
      obtain ⟨u,h⟩ := run_diff_monomial P M (decode a)
      rw [h]
      exact dvd_mul_left ..

theorem fourth_product {p q r t : ℝ[X]} (a : X ^ 4 ∣ p - q) (b : X ^ 4 ∣ r - t) :
    fourth (p*r) (q*t) = fourth p q * r.coeff 0 + q.coeff 0 * fourth r t := by
  obtain ⟨A,hA⟩ := a
  obtain ⟨B,hB⟩ := b
  unfold fourth
  rw [show p*r-q*t=(p-q)*r+q*(r-t) by ring,hA,hB,coeff_add]
  have coeff4 (x : ℝ[X]) : (X^4*x).coeff 4 = x.coeff 0 := by
    rw [Polynomial.coeff_X_pow_mul']; norm_num
  rw [mul_assoc,coeff4,mul_left_comm q,coeff4,coeff4,coeff4,mul_coeff_zero,mul_coeff_zero]

/-- Exact chronological decomposition, with no claim that a wildcard
was a measured zero. Only the polynomial test itself is split here. -/
theorem gap_split (P : Pair) (M : submatch P) {m : ℕ} (a : Cell m)
    (hz : ∃ j, a j = 0) :
    let j := hz.choose
    gap P a =
      (if zeroword (rightPart a j) then gap P (leftPart a j) else 0) +
      (if zeroword (leftPart a j) then gap P (rightPart a j) else 0) := by
  classical
  intro j
  conv_lhs => unfold gap test; rw [testPoly,testPoly,dite_eq_left hz,dite_eq_left hz]
  change fourth (test P true (leftPart a j)*test P true (rightPart a j))
    (test P false (leftPart a j)*test P false (rightPart a j))=_
  rw [fourth_product (test_divisible P M _ _) (test_divisible P M _ _),
    test_constant,test_constant]
  by_cases l : zeroword (leftPart a j) <;> by_cases r : zeroword (rightPart a j) <;>
    simp [l,r,gap]

end C185Changed
