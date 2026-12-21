/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzgCapOrigin

/-! Supports the binary-movie formalization, beginning with `mixture`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge A62U12.Family A62U12.Window A62U12.Accuracy A62U12.Mark
  MeasureTheory Set
open scoped ENNReal NNReal
/-- Discrete register measurable structure used for capped-window movie weights. -/
local instance spaceCappedMovie (k : ℕ) : MeasurableSpace (Reg k) := ⊤
local instance singlesCappedMovie (k : ℕ) : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
/-- Initial tape expectation under the size-biased marked interval and uniform within-interval
origin. -/
def mixture (k c hc) (P : Tape (Reg k) → ℝ≥0∞) :=
  initial ((clockBase (Reg k)).prod uniformFraction) (fun z : Marked (Reg k)×Fraction =>
    (z.1.2:ℝ≥0∞))
    (fun z => draw (pRow k) (idealVisit k (s2 k c hc)) z.1) (origin Prod.fst) P
theorem start_phase (k c hc) (θ : Fraction) (P : Tape (Reg k) → ℝ≥0∞) (mP : Measurable P) :
    (∫⁻ z,
        ((z.2 : ℝ≥0∞) * draw (pRow k) (idealVisit k (s2 k c hc)) z) *
          P (origin Prod.fst (z, θ)) ∂clockBase (Reg k)) =
      ∑ b : Bool, (2 : ℝ≥0∞)⁻¹ * stateValue k c hc b 0 θ P := by
  let R (z : Marked (Reg k)) := (z.2 : ℝ≥0∞) * P (origin Prod.fst (z, θ))
  have mR : Measurable R :=
    (by fun_prop : Measurable (fun z : Marked (Reg k) => (z.2 : ℝ≥0∞))).mul
      (mP.comp ((origin_meas _ (measurable_of_countable _)).comp measurable_prodMk_right))
  have eq (z : Marked (Reg k)) :
    ((z.2 : ℝ≥0∞) * draw (pRow k) (idealVisit k (s2 k c hc)) z) * P (origin Prod.fst (z, θ)) =
      (pRow k z.1 * idealVisit k (s2 k c hc) z) * R z :=
    by unfold draw R; ring
  simp_rw [eq]; rw [sum_marks _ _ _ R mR, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro b _
  unfold stateValue;
  rw [expectation_zero k c hc b
      (fun x v => (v 0 : ℝ≥0∞) * P (attachReg b x v (residualTime (v 0) θ)))
      (fun x =>
        (by fun_prop : Measurable (fun v : Block 0 => (v 0 : ℝ≥0∞))).mul
          ((state_test_meas b x P mP).comp measurable_prodMk_right)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  have on0 : on b 0 = b := by cases b <;> decide
  have pr : pRow k (b, x) = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (unif (Buffer k)) := by
    unfold pRow palmRow
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)), one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat]
  rw [pr, mul_assoc]
  apply congrArg (fun z => (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (unif (Buffer k)) * z))
  change
    (∫⁻ t, (t : ℝ≥0∞) * P (residualTime t θ, (b, x), fun _ => b) ∂holding k c hc (b, x)) = _
  simp only [attachReg, story, lastReg, Nat.cast_zero, on0]
theorem mixture_disintegrated (k c hc) (P : Tape (Reg k) → ℝ≥0∞) (mP : Measurable P) :
    mixture k c hc P =
      ∑ b : Bool, (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ, stateValue k c hc b 0 θ P ∂uniformFraction := by
  let G (z : Marked (Reg k) × Fraction) :=
    ((z.1.2 : ℝ≥0∞) * draw (pRow k) (idealVisit k (s2 k c hc)) z.1) * P (origin Prod.fst z)
  have mG : Measurable G :=
    ((by fun_prop : Measurable (fun z : Marked (Reg k) × Fraction => (z.1.2 : ℝ≥0∞))).mul
          ((draw_meas _ _ (mark_density_meas ..)).comp measurable_fst)).mul
      (mP.comp (origin_meas _ (measurable_of_countable _)))
  change (∫⁻ z, G z ∂(clockBase (Reg k)).prod uniformFraction) = _
  rw [lintegral_prod_symm G mG.aemeasurable]
  simp only [G, start_phase _ _ _ _ _ mP]
  have ms (b : Bool) : Measurable (fun θ => stateValue k c hc b 0 θ P) := by
    unfold stateValue expectation
    apply Finset.measurable_fun_sum; intro x _
    exact
      measurable_const.mul
        (((by fun_prop : Measurable (fun p : Fraction × Block 0 => (p.2 0 : ℝ≥0∞))).mul
            ((state_test_meas b x P mP).comp measurable_swap)).lintegral_prod_right')
  rw [lintegral_finsetSum Finset.univ (f := fun b θ =>
      (2 : ℝ≥0∞)⁻¹ * stateValue k c hc b 0 θ P) (fun b _ => measurable_const.mul (ms b))]
  simp only [lintegral_const_mul _ (ms _)]
theorem capped_movie (k c hc) (W : ℝ) (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) (n : ℕ) :
    mixture k c hc (trunc k c hc W E n)=∑ b : Bool,(2:ℝ≥0∞)⁻¹*
      ∫⁻ p,reward b n W E (first n p.1,(p.1 0:ℝ)-p.2) ∂ordinary k c hc b := by
  rw [mixture_disintegrated _ _ _ _ (trunc_meas _ _ _ W mE n)]
  simp only [cap_ordinary _ _ _ _ _ _ _ mE]
end A62U12.Ideal
