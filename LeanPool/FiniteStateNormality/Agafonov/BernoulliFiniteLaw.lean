/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.DoobSelection.Measure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The real finite product weights and the actual Bernoulli product measure agree. -/
@[expose] public section
noncomputable section
namespace Agafonov.BernoulliFinite
open MeasureTheory
open scoped BigOperators ENNReal
variable {A : Type*} [Fintype A] [DecidableEq A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Build the letter measure from a normalized nonnegative real probability vector. -/
def letterPMF (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), hsum, ENNReal.ofReal_one])

omit [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] in
@[simp] theorem letterPMF_apply (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) (a : A) : letterPMF p hp hsum a = ENNReal.ofReal (p a) := rfl

omit [DecidableEq A] in
theorem letterPMF_singleton (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1) (a : A) :
    (letterPMF p hp hsum).toMeasure {a} = ENNReal.ofReal (p a) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), letterPMF_apply]

omit [DecidableEq A] in
/-- Bernoulli prefix cylinders have exactly their real product mass. -/
theorem bernoulli_atom (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (n : ℕ) (w : Fin n → A) :
    DoobSelection.bernoulli (letterPMF p hp hsum).toMeasure (DoobSelection.atom n w) =
      ENNReal.ofReal (∏ i, p (w i)) := by
  classical
  rw [DoobSelection.bernoulli_atom]
  simp only [DoobSelection.wordMass, List.map_ofFn, List.prod_ofFn, letterPMF_singleton]
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => hp (w i))).symm

omit [DecidableEq A] in
/-- Every finite-prefix event is the sum of the masses of its constituent words. -/
theorem bernoulli_prefix_predicate (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (n : ℕ) (P : (Fin n → A) → Prop) [DecidablePred P] :
    DoobSelection.bernoulli (letterPMF p hp hsum).toMeasure
      {x | P (DoobSelection.prefixVector n x)} =
      ENNReal.ofReal (∑ w ∈ Finset.univ.filter P, ∏ i, p (w i)) := by
  classical
  let s := Finset.univ.filter P
  have he : {x | P (DoobSelection.prefixVector n x)} =
      DoobSelection.prefixVector n ⁻¹' (s : Set (Fin n → A)) := by
    ext x
    simp [s]
  rw [he, ← sum_measure_preimage_singleton s (fun w _ => DoobSelection.measurableSet_atom n w)]
  change (∑ w ∈ s, DoobSelection.bernoulli _ (DoobSelection.atom n w)) = _
  simp_rw [bernoulli_atom]
  exact (ENNReal.ofReal_sum_of_nonneg (fun w _ => Finset.prod_nonneg (fun i _ => hp (w i)))).symm

end Agafonov.BernoulliFinite
end
