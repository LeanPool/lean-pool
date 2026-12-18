/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.MeanSquare
public import LeanPool.OrdinaryChowla.ErdosGRH.Bridge.Orthogonality

/-!
# Dirichlet characters for the prescribed congruence

Attach to an index-prime pair the weight χ(a) times the inverse of
χ raised to the designated power and evaluated at the prime. The
vanishing on nonunits enforces both coprimality restrictions.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {b : ℕ} [NeZero b] {ι κ : Type*}

/-- The congruence and both unit restrictions. -/
def Matches (d : ℕ) (a c p q : ZMod b) : Prop :=
  IsUnit p ∧ IsUnit q ∧ c * p ^ d = a * q ^ d

/-- Character weight of one index-prime pair. -/
def residueWeight (χ : DirichletCharacter ℂ b) (d : ℕ) (a p : ZMod b) : ℂ :=
  χ a * (χ ^ d)⁻¹ p

theorem conj_char (χ : DirichletCharacter ℂ b) (a : ZMod b) :
    conj (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · have hn : ‖χ a‖ = 1 := χ.unit_norm_eq_one ha.unit
    have hp : χ a ≠ 0 := (ha.map χ).ne_zero
    rw [MulChar.inv_apply_eq_inv']
    apply mul_left_cancel₀ hp
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, mul_inv_cancel₀ hp]
    simp
  · rw [χ.map_nonunit ha, (χ⁻¹).map_nonunit ha, map_zero]

theorem conj_char_unit (χ : DirichletCharacter ℂ b) {a : ZMod b} (ha : IsUnit a) :
    conj (χ a) = χ a⁻¹ := by
  have hp : χ a ≠ 0 := (ha.map χ).ne_zero
  rw [conj_char, MulChar.inv_apply_eq_inv']
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel₀ hp, ← map_mul, ZMod.mul_inv_of_unit _ ha, map_one]

omit [NeZero b] in
theorem char_pow_unit (χ : DirichletCharacter ℂ b) (d : ℕ) {a : ZMod b} (ha : IsUnit a) :
    (χ ^ d) a = χ (a ^ d) := by
  obtain ⟨a, rfl⟩ := ha
  rw [MulChar.pow_apply_coe, map_pow]

theorem residue_product (χ : DirichletCharacter ℂ b) (d : ℕ) {a c p q : ZMod b}
    (hc : IsUnit c) (hp : IsUnit p) (hq : IsUnit q) :
    residueWeight χ d a p * conj (residueWeight χ d c q) =
      χ (c * p ^ d)⁻¹ * χ (a * q ^ d) := by
  rw [residueWeight, residueWeight, ← conj_char, ← conj_char,
    char_pow_unit χ d hp, char_pow_unit χ d hq, ← conj_char_unit χ (hc.mul (hp.pow d))]
  simp only [map_mul, starRingEnd_self_apply]
  ring

open scoped Classical in
theorem sum_residue_product (d : ℕ) {a c p q : ZMod b} (hc : IsUnit c) :
    ∑ χ : DirichletCharacter ℂ b, residueWeight χ d a p * conj (residueWeight χ d c q) =
      if Matches d a c p q then (b.totient : ℂ) else 0 := by
  by_cases hp : IsUnit p
  · by_cases hq : IsUnit q
    · simp_rw [residue_product _ d hc hp hq]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hc.mul (hp.pow d))]
      simp [Matches, hp, hq]
    · simp [residueWeight, MulChar.map_nonunit _ hq, Matches, hq]
  · simp [residueWeight, MulChar.map_nonunit _ hp, Matches, hp]

/-- The location of a pair in logarithmic coordinates. -/
def pairLog (x : ι → ℝ) (r : ι × ℕ) : ℝ := Real.log (x r.1) + Real.log r.2

/-- Character weight associated to a label and a prime. -/
def pairWeight (χ : DirichletCharacter ℂ b) (d : ℕ) (a : ι → ZMod b) (r : ι × ℕ) : ℂ :=
  residueWeight χ d (a r.1) r.2

/-- Dirichlet sum over labels with frequencies given by their logarithmic positions. -/
def labelSum (S : Finset ι) (x : ι → ℝ) (a : ι → ZMod b)
    (χ : DirichletCharacter ℂ b) (t : ℝ) : ℂ :=
  series S (χ ∘ a) (Real.log ∘ x) t

/-- Character sum over primes twisted by the imaginary power of frequency `t`. -/
def primeSum (P : Finset ℕ) (χ : DirichletCharacter ℂ b) (t : ℝ) : ℂ :=
  ∑ p ∈ P, χ p * (p : ℂ) ^ ((t : ℂ) * I)

/-- Dirichlet sum over all pairs of a label and a prime. -/
def pairSum (S : Finset ι) (P : Finset ℕ) (x : ι → ℝ) (a : ι → ZMod b)
    (χ : DirichletCharacter ℂ b) (d : ℕ) (t : ℝ) : ℂ :=
  series (S ×ˢ P) (pairWeight χ d a) (pairLog x) t

omit [NeZero b] in
theorem pairSum_eq (S : Finset ι) {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (x : ι → ℝ) (a : ι → ZMod b) (χ : DirichletCharacter ℂ b) (d : ℕ) (t : ℝ) :
    pairSum S P x a χ d t = labelSum S x a χ t * primeSum P (χ ^ d)⁻¹ t := by
  rw [pairSum, labelSum, primeSum, series, series, sum_product, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  dsimp only [pairWeight, pairLog, residueWeight, Function.comp_apply]
  rw [osc_add, osc_log_nat t (hP p hp)]
  ring

omit [NeZero b] in
theorem norm_pair_product (S : Finset ι) (T : Finset κ) {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (χ : DirichletCharacter ℂ b) (d : ℕ) (t : ℝ) :
    ‖pairSum S P x a χ d t * conj (pairSum T P y c χ d t)‖ =
      ‖labelSum S x a χ t‖ * ‖labelSum T y c χ t‖ * ‖primeSum P (χ ^ d)⁻¹ t‖ ^ 2 := by
  rw [norm_mul, norm_conj, pairSum_eq S hP, pairSum_eq T hP, norm_mul, norm_mul]
  ring

end Chowla.PrimeTwist.Spectrum
