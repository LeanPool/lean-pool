/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Gieseking’s constant and the mod-three character

The mod-three character series at two defines Gieseking's constant.
The series converges absolutely and multiplication by its nonzero algebraic factor
relates the transcendence and rationality questions for the two values.
-/

@[expose] public section

namespace SerieDoTres

/-- A regra do 3. -/
def chi3 (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- A série do caráter quadrático módulo 3 no ponto 2. -/
noncomputable def L3 : ℝ := ∑' n : ℕ, chi3 n / (n : ℝ) ^ 2

/-- A constante de Gieseking. -/
noncomputable def G : ℝ := 3 * √3 / 4 * L3

lemma abs_chi3 (n : ℕ) : |chi3 n| ≤ 1 := by
  unfold chi3; split_ifs <;> simp

/-- Dividing a bounded real sequence by the square of the index gives a summable series. -/
theorem summable_div_nat_sq_of_abs_le {f : ℕ → ℝ} (bound : ℝ)
    (hf : ∀ n, |f n| ≤ bound) : Summable (fun n : ℕ ↦ f n / (n : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left bound) ?_
  intro n
  have nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg nonneg, div_eq_mul_inv, one_div]
  exact mul_le_mul_of_nonneg_right (hf n) (inv_nonneg.mpr nonneg)

/-- A série converge (pelos termos, que não passam de 1/n²). -/
theorem L3_converge : Summable fun n : ℕ => chi3 n / (n : ℝ) ^ 2 :=
  summable_div_nat_sq_of_abs_le 1 abs_chi3

/-! ## A dicotomia -/

/-- **G é algébrico ou transcendental.** Qual dos dois, ninguém sabe. -/
theorem G_um_ou_outro : IsAlgebraic ℤ G ∨ Transcendental ℤ G := em _

/-- **E não pode ser os dois.** -/
theorem G_nao_os_dois : ¬ (IsAlgebraic ℤ G ∧ Transcendental ℤ G) := fun h => h.2 h.1

lemma sqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma fator_algebrico : IsAlgebraic ℤ (3 * √3 / 4 : ℝ) := by
  have h3 : IsAlgebraic ℤ (3 : ℝ) := by simpa using isAlgebraic_natCast (R := ℤ) (A := ℝ) 3
  have h4 : IsAlgebraic ℤ (4 : ℝ) := by simpa using isAlgebraic_natCast (R := ℤ) (A := ℝ) 4
  have hs : IsAlgebraic ℤ (√3 : ℝ) := IsAlgebraic.of_pow two_pos (by rw [sqrt3_sq]; exact h3)
  rw [div_eq_mul_inv]
  exact (h3.mul hs).mul h4.inv

/-- **G é transcendental se e só se a série do 3 é.** -/
theorem G_transcendental_iff : Transcendental ℤ G ↔ Transcendental ℤ L3 := by
  constructor
  · intro hG hL
    exact hG (fator_algebrico.mul hL)
  · intro hL hG
    apply hL
    have h0 : (3 * √3 / 4 : ℝ) ≠ 0 := by positivity
    have e : L3 = (3 * √3 / 4)⁻¹ * G := by rw [G, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    rw [e]
    exact fator_algebrico.inv.mul hG

/-- **G é racional se e só se a série do 3 é um racional vezes √3.** -/
theorem G_racional_iff : (∃ q : ℚ, G = q) ↔ ∃ q : ℚ, L3 = q * √3 := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨4 * q / 9, ?_⟩
    unfold G at hq
    push_cast
    linear_combination (4 / 9 * √3) * hq - (L3 / 3) * sqrt3_sq
  · rintro ⟨q, hq⟩
    refine ⟨9 * q / 4, ?_⟩
    unfold G
    rw [hq]
    push_cast
    linear_combination (3 / 4 * (q : ℝ)) * sqrt3_sq

end SerieDoTres
