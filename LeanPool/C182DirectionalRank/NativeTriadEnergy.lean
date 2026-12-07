/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.CyclicGram
public import LeanPool.C182DirectionalRank.U22V.BandCoefficientBound
import Mathlib.Tactic

/-! # Native Triad Energy -/

@[expose] public section
noncomputable section

open U22V
open scoped ComplexConjugate

namespace C182FiniteTag

/-- The scalar synthesis energy of all three printed analyzer tags. -/
def nativeTriadEnergy (phase : ℂ) (c : Fin 3 → ℂ) : ℝ :=
  ∑ s : Fin 3, ‖∑ i : Fin 3, unitPhaseTag phase i s * c i‖ ^ 2

private theorem nativeTriadEnergy_expand (phase : ℂ) (c : Fin 3 → ℂ) :
    nativeTriadEnergy phase c =
      (Complex.normSq (c 0 + c 1) + Complex.normSq (c 1 + c 2) +
        Complex.normSq (phase * c 0 + c 2)) / 2 := by
  let r : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have half : Complex.normSq r = 1/2 := by
    have sq : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    simp only [r, Complex.normSq_ofReal]
    nlinarith
  have sums (s : Fin 3) :
      (∑ i : Fin 3, unitPhaseTag phase i s * c i) =
        r * (![c 0 + c 1, c 1 + c 2, phase * c 0 + c 2] : Fin 3 → ℂ) s := by
    rw [Fin.sum_univ_three]
    fin_cases s
    · change r * 1 * c 0 + r * 1 * c 1 + r * 0 * c 2 = r * (c 0 + c 1)
      ring
    · change r * 0 * c 0 + r * 1 * c 1 + r * 1 * c 2 = r * (c 1 + c 2)
      ring
    · change r * phase * c 0 + r * 0 * c 1 + r * 1 * c 2 = r * (phase * c 0 + c 2)
      ring
  unfold nativeTriadEnergy
  simp only [sums, Complex.sq_norm, Complex.normSq_mul, half, Fin.sum_univ_three]
  change (1/2) * Complex.normSq (c 0 + c 1) + (1/2) * Complex.normSq (c 1 + c 2) +
    (1/2) * Complex.normSq (phase * c 0 + c 2) = _
  ring

/-- Rewrite the literal finite tag energy as the phased cyclic energy.
The comparison family uses the same gauge at its singular phase. -/
theorem nativeTriadEnergy_cyclic (q x y z : ℂ) (hq : Complex.normSq q = 1) :
    nativeTriadEnergy (-(q^3)) ![x, -q*y, q^2*z] = cyclicEnergy q x y z ∧
    nativeTriadEnergy (-1) ![x, -y, z] = cyclicEnergy 1 x y z := by
  have esc :
      (-q * y + q^2 * z) = -q * (y - q * z) := by ring
  have last :
      (-(q^3) * x + q^2 * z) = q^2 * (z - q * x) := by ring
  constructor
  · rw [nativeTriadEnergy_expand]
    change (Complex.normSq (x + -q*y) + Complex.normSq (-q*y + q^2*z) +
      Complex.normSq (-(q^3)*x + q^2*z)) / 2 = _
    rw [esc, last, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg,
      pow_two, Complex.normSq_mul, hq, one_mul, one_mul, one_mul]
    unfold cyclicEnergy
    simp only [neg_mul, sub_eq_add_neg]
  · rw [nativeTriadEnergy_expand]
    change (Complex.normSq (x + -y) + Complex.normSq (-y+z) +
      Complex.normSq (-1*x+z)) / 2 = _
    simp only [cyclicEnergy, one_mul, neg_one_mul]
    have id : -y+z = -(y-z) := by ring
    rw [id, Complex.normSq_neg, add_comm (-x) z]
    simp only [sub_eq_add_neg]

end C182FiniteTag
