/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Logarithmic expansion of the Appendix A certificate

This module separates the scalar contributions of the literal ceiling, powers, and factorial
in (A1)–(A2) from the finite-product estimate for `W` in Appendix A.4.
-/

@[expose] public section

namespace C153.Memory

open Asymptotics Filter
open scoped BigOperators

/-- The number of sampled Fourier nodes in Appendix A. -/
def witnessNodes (R q : ℕ) : ℕ := (q + 1) * (R * q + 1)

/-- The order of the spatial quotient, with the literal Appendix A ceiling. -/
noncomputable def witnessModulus (R : ℕ) (D : ℝ) (q : ℕ) : ℕ :=
  ⌈((128 : ℕ) : ℝ) * (1 + D) * (q : ℝ) * (witnessNodes R q : ℝ) ^ 2⌉₊

/-- The minimum product of integer distances in (A1) occurs in the denominator of `K`. -/
noncomputable def witnessK (R : ℕ) (D W : ℝ) (q : ℕ) : ℝ :=
  ((2 : ℕ) : ℝ) * witnessNodes R q * (q + 1) * q.factorial *
    (witnessModulus R D q : ℝ) ^ (witnessNodes R q + q - 1) / W

/-- The quantitative error floor from (A2) using the supplied minimum product `W`. -/
noncomputable def witnessError (R : ℕ) (D W : ℝ) (q : ℕ) : ℝ :=
  (((2 : ℕ) : ℝ) * witnessK R D W q * (((32 : ℕ) : ℝ) * (witnessModulus R D q : ℝ) * q) ^ q *
    (((2 : ℕ) : ℝ) ^ q - 1))⁻¹

private theorem nodes_lower {R q : ℕ} (hR : 0 < R) :
    (q : ℝ) ^ 2 ≤ (witnessNodes R q : ℝ) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h : (q : ℝ) ≤ R * (q : ℝ) + 1 := by nlinarith
  push_cast [witnessNodes]
  nlinarith

private theorem nodes_upper {R q : ℕ} (hq : 0 < q) :
    (witnessNodes R q : ℝ) ≤ (2 * ((R : ℝ) + 1)) * (q : ℝ) ^ 2 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  push_cast [witnessNodes]
  calc
    _ ≤ (2 * (q : ℝ)) * (((R : ℝ) + 1) * (q : ℝ)) := by
      gcongr <;> linarith
    _ = _ := by ring

/-- The literal ceiling has logarithm `5 log q + O(1)` for fixed positive radius and diffusion. -/
theorem modulus_log_bounds {R : ℕ} (hR : 0 < R) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 0 < q →
      0 ≤ Real.log (witnessModulus R D q) - 5 * Real.log q ∧
      Real.log (witnessModulus R D q) - 5 * Real.log q ≤ C := by
  let A : ℝ := 2 * ((R : ℝ) + 1)
  let B : ℝ := 128 * (1 + D) * A ^ 2 + 1
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith [show 0 ≤ 128 * (1 + D) * A ^ 2 by positivity]
  refine ⟨Real.log B, Real.log_nonneg hB, ?_⟩
  intro q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let x : ℝ := 128 * (1 + D) * (q : ℝ) * (witnessNodes R q : ℝ) ^ 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hlo : (q : ℝ) ^ 5 ≤ (witnessModulus R D q : ℝ) := calc
    _ = (q : ℝ) * ((q : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ x := by
      dsimp [x]
      gcongr
      · nlinarith
      · exact nodes_lower hR
    _ ≤ _ := Nat.le_ceil x
  have hhi : (witnessModulus R D q : ℝ) ≤ B * (q : ℝ) ^ 5 := calc
    _ ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
    _ ≤ 128 * (1 + D) * (q : ℝ) * (A * (q : ℝ) ^ 2) ^ 2 + (q : ℝ) ^ 5 := by
      dsimp [x]
      gcongr
      · exact nodes_upper hq
      · exact one_le_pow₀ hq1
    _ = _ := by dsimp [B]; ring
  have hm : 0 < (witnessModulus R D q : ℝ) := (pow_pos hq' _).trans_le hlo
  have hl := Real.log_le_log (pow_pos hq' 5) hlo
  have hu := Real.log_le_log hm hhi
  rw [Real.log_pow] at hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hu
  norm_num at hl hu
  exact ⟨by linarith, by linarith⟩

private theorem log_factorial_bounds {q : ℕ} (hq : 0 < q) :
    0 ≤ Real.log (q.factorial : ℝ) ∧ Real.log (q.factorial : ℝ) ≤ (q : ℝ) ^ 2 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hfact : (1 : ℝ) ≤ q.factorial := by exact_mod_cast Nat.factorial_pos q
  refine ⟨Real.log_nonneg hfact, ?_⟩
  calc
    Real.log (q.factorial : ℝ) = ∑ n ∈ Finset.Ioc 0 q, Real.log (n : ℝ) :=
      (Real.sum_log_eq_log_factorial (N := q)).symm
    _ ≤ (q : ℝ) * Real.log (q : ℝ) := by
      simpa using Real.sum_log_le' (x := (q : ℝ)) (by exact_mod_cast hq)
    _ ≤ (q : ℝ) ^ 2 := by nlinarith [Real.log_le_self hq'.le]

private theorem log_inverse_error {R q : ℕ} (hR : 0 < R) (hq : 0 < q)
    {D W : ℝ} (hD : 0 < D) (hW : 0 < W) :
    Real.log (witnessError R D W q)⁻¹ =
      ((R : ℝ) * (q : ℝ) ^ 2 + ((R : ℝ) + 3) * q) * Real.log (witnessModulus R D q) -
        Real.log W + (Real.log 4 + Real.log (witnessNodes R q) + Real.log ((q : ℝ) + 1) +
          Real.log (q.factorial : ℝ) + (q : ℝ) * (Real.log 32 + Real.log q) +
          Real.log ((2 : ℝ) ^ q - 1)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : 0 < (witnessNodes R q : ℝ) := by unfold witnessNodes; positivity
  have hm : 0 < (witnessModulus R D q : ℝ) := by
    unfold witnessModulus
    exact (by positivity : (0 : ℝ) < 128 * (1 + D) * (q : ℝ) *
      (witnessNodes R q : ℝ) ^ 2).trans_le (Nat.le_ceil _)
  have h2q : 0 < (2 : ℝ) ^ q - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hq))
  have hc : (witnessNodes R q + q - 1 : ℕ) = R * q ^ 2 + (R + 2) * q := by
    have hh : witnessNodes R q + q = (R * q ^ 2 + (R + 2) * q) + 1 := by
      unfold witnessNodes
      ring
    omega
  simp only [witnessError, witnessK, inv_inv, hc, Nat.cast_ofNat]
  rw [show
    2 * (2 * (witnessNodes R q : ℝ) * ((q : ℝ) + 1) * (q.factorial : ℝ) *
        (witnessModulus R D q : ℝ) ^ (R * q ^ 2 + (R + 2) * q) / W) *
        (32 * (witnessModulus R D q : ℝ) * (q : ℝ)) ^ q * ((2 : ℝ) ^ q - 1) =
      4 * (witnessNodes R q : ℝ) * ((q : ℝ) + 1) * (q.factorial : ℝ) *
        (witnessModulus R D q : ℝ) ^ (R * q ^ 2 + (R + 2) * q) *
        (32 * (witnessModulus R D q : ℝ) * (q : ℝ)) ^ q * ((2 : ℝ) ^ q - 1) / W by ring]
  rw [Real.log_div (by positivity) hW.ne']
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_pow, Real.log_pow]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

/-- The certificate log expansion follows from the Appendix A.4 estimate on `log W`.

The supplied `W` is the sequence of minimum products at the fixed radius. This theorem proves
all ceiling, node-count, factorial, and power contributions from their literal definitions. -/
theorem witness_error_log_expansion {R : ℕ} (hR : 0 < R) {D : ℝ} (hD : 0 < D)
    (W : ℕ → ℝ) (hW : ∀ᶠ q in atTop, 0 < W q)
    (hWexp : (fun q : ℕ => Real.log (W q) - (R : ℝ) * (q : ℝ) ^ 2 * Real.log q)
      =O[atTop] (fun q : ℕ => (q : ℝ) ^ 2)) :
    (fun q : ℕ => Real.log (witnessError R D (W q) q)⁻¹ -
        4 * (R : ℝ) * (q : ℝ) ^ 2 * Real.log q)
      =O[atTop] (fun q : ℕ => (q : ℝ) ^ 2) := by
  obtain ⟨Cm, hCm, hm⟩ := modulus_log_bounds hR hD
  obtain ⟨Cw, hCw, hw⟩ := hWexp.exists_nonneg
  let A : ℝ := 2 * ((R : ℝ) + 1)
  let C : ℝ := Real.log 4 + A + 2 + 1 + Real.log 32 + 1 + Real.log 2
  refine IsBigO.of_bound (Cw + Cm * ((R : ℝ) + (R + 3)) + 5 * (R + 3) + C) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hW, hw.bound] with q hq hWq hWb
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (q : ℝ))] at hWb ⊢
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by positivity
  have hq2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hq2' : (1 : ℝ) ≤ (q : ℝ) ^ 2 := hq1.trans hq2
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hlq' : Real.log (q : ℝ) ≤ q := Real.log_le_self hq0.le
  have hN : 1 ≤ (witnessNodes R q : ℝ) := hq2'.trans (nodes_lower hR)
  have h2q0 : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ q from hq))
  have h2q : 1 ≤ (2 : ℝ) ^ q - 1 := by linarith
  have hlogN : Real.log (witnessNodes R q) ≤ A * (q : ℝ) ^ 2 :=
    (Real.log_le_self (by linarith)).trans (nodes_upper hq)
  have hlq1 : Real.log ((q : ℝ) + 1) ≤ 2 * (q : ℝ) ^ 2 := by
    linarith [Real.log_le_self (show 0 ≤ (q : ℝ) + 1 by positivity)]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl2q : Real.log ((2 : ℝ) ^ q - 1) ≤ Real.log 2 * (q : ℝ) ^ 2 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ q) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 * (q : ℝ) := by rw [Real.log_pow, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq2 hlog2
  obtain ⟨hfact0, hfact⟩ := log_factorial_bounds hq
  obtain ⟨hm0, hm1⟩ := hm q hq
  let M : ℝ := (R : ℝ) * (q : ℝ) ^ 2 + ((R : ℝ) + 3) * q
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hM : M ≤ ((R : ℝ) + (R + 3)) * (q : ℝ) ^ 2 := by
    dsimp only [M]
    nlinarith
  let T : ℝ := Real.log 4 + Real.log (witnessNodes R q) + Real.log ((q : ℝ) + 1) +
    Real.log (q.factorial : ℝ) + (q : ℝ) * (Real.log 32 + Real.log q) +
    Real.log ((2 : ℝ) ^ q - 1)
  have hT0 : 0 ≤ T := by
    dsimp only [T]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (Real.log_nonneg (by norm_num)) (Real.log_nonneg hN))
      (Real.log_nonneg (by linarith))) hfact0)
      (mul_nonneg hq0.le (add_nonneg (Real.log_nonneg (by norm_num)) hlq))) (Real.log_nonneg h2q)
  have h32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hT : T ≤ C * (q : ℝ) ^ 2 := by
    dsimp only [T, C]
    nlinarith [mul_le_mul_of_nonneg_left hlq' hq0.le,
      mul_le_mul_of_nonneg_left hq2 h32, mul_le_mul_of_nonneg_left hq2' h4]
  rw [log_inverse_error hR hq hD hWq]
  change |M * Real.log (witnessModulus R D q) - Real.log (W q) + T -
      4 * (R : ℝ) * (q : ℝ) ^ 2 * Real.log q| ≤ _
  rw [show M * Real.log (witnessModulus R D q) - Real.log (W q) + T -
      4 * (R : ℝ) * (q : ℝ) ^ 2 * Real.log q =
    M * (Real.log (witnessModulus R D q) - 5 * Real.log q) +
      (5 * ((R : ℝ) + 3)) * ((q : ℝ) * Real.log q) + T -
      (Real.log (W q) - (R : ℝ) * (q : ℝ) ^ 2 * Real.log q) by dsimp [M]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity)]
  have hmterm := (mul_le_mul_of_nonneg_left hm1 hM0).trans (mul_le_mul_of_nonneg_right hM hCm)
  have hqterm := mul_le_mul_of_nonneg_left hlq' hq0.le
  have hqterm' := mul_le_mul_of_nonneg_left hqterm (show (0 : ℝ) ≤ 5 * (R + 3) by positivity)
  nlinarith

end C153.Memory
