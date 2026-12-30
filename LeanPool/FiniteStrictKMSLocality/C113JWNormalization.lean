/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113JWLinearCAR
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Normalized physical boundary jumps. -/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace C113
namespace JW

private theorem pauliWord_trace_zero_of_x_ne_zero {n : ℕ} {x z : SpinConfig n}
    (hx : x ≠ 0) : (pauliWordMatrix x z).trace = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro u hu
  change (if u = x + u then binarySign (spinDot z u) else 0) = 0
  apply ite_eq_right
  intro h
  apply hx
  exact add_right_cancel (h.symm.trans (zero_add u).symm)

theorem physicalMajorana_trace_zero (n : ℕ) (j : Fin (2 * n + 1 + 1)) :
    (physicalMajorana n j).trace = 0 := by
  let r : Fin (2 * (n + 1)) := Fin.cast (by omega) j
  change (jwMajoranaMatrix (n + 1) r).trace = 0
  unfold jwMajoranaMatrix
  rw [Matrix.trace_smul, pauliWord_trace_zero_of_x_ne_zero, smul_zero]
  intro h
  have he := congrFun h (jwMajoranaSite r)
  simp [jwMajoranaX_apply] at he

/-- Linear Majorana jumps are centered in the normalized-trace convention. -/
theorem physicalMajoranaCombination_trace_zero (n : ℕ) (v : Fin (2 * n + 1 + 1) → ℂ) :
    (majoranaCombination (physicalMajorana n) v).trace = 0 := by
  change Matrix.traceLinearMap _ ℂ ℂ (∑ i, v i • physicalMajorana n i) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  change (v i • physicalMajorana n i).trace = 0
  rw [Matrix.trace_smul, physicalMajorana_trace_zero, smul_zero]

/-- The normalized Hilbert-Schmidt norm is one when the coefficient norm is one. -/
theorem physicalMajoranaCombination_normalized_hilbertSchmidt (n : ℕ)
    (v : Fin (2 * n + 1 + 1) → ℂ) (hv : (∑ i, v i * star (v i)) = 1) :
    let L := majoranaCombination (physicalMajorana n) v
    Real.sqrt ((Lᴴ * L).trace.re / (2 : ℝ) ^ (n + 1)) = 1 := by
  dsimp only
  let L := majoranaCombination (physicalMajorana n) v
  have ht := congrArg Matrix.trace (physicalMajoranaCombination_normalized_car n v hv)
  change (L * Lᴴ + Lᴴ * L).trace = ((2 : ℂ) • (1 : SpinMatrix (n + 1))).trace at ht
  rw [Matrix.trace_add, Matrix.trace_mul_comm L Lᴴ, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul] at ht
  have htrace : (Lᴴ * L).trace = (Fintype.card (SpinConfig (n + 1)) : ℂ) := by
    linear_combination ht / 2
  have hcard : Fintype.card (SpinConfig (n + 1)) = 2 ^ (n + 1) := by
    simp [SpinConfig, ZMod.card]
  change Real.sqrt ((Lᴴ * L).trace.re / (2 : ℝ) ^ (n + 1)) = 1
  rw [htrace, Complex.natCast_re, hcard, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity), Real.sqrt_one]

/-- The operator-norm part of (14), with the actual L² operator norm. -/
theorem physicalMajoranaCombination_norm_le_sqrt_two (n : ℕ)
    (v : Fin (2 * n + 1 + 1) → ℂ) (hv : (∑ i, v i * star (v i)) = 1) :
    ‖majoranaCombination (physicalMajorana n) v‖ ≤ Real.sqrt 2 := by
  let L := majoranaCombination (physicalMajorana n) v
  have hs : star L * L + L * star L = (2 : SpinMatrix (n + 1)) := by
    change Lᴴ * L + L * Lᴴ = 2
    rw [add_comm (Lᴴ * L)]
    convert physicalMajoranaCombination_normalized_car n v hv using 1
    norm_num [two_smul]
  have hm : star L * L ≤ (2 : SpinMatrix (n + 1)) := by
    rw [← hs]
    exact le_add_of_nonneg_right (mul_star_self_nonneg L)
  have hd : ‖star L * L‖ ≤ (2 : ℝ) := by
    simpa using (CStarAlgebra.norm_le_natCast_iff_of_nonneg (star L * L) 2
      (star_mul_self_nonneg L)).mpr (by simpa using hm)
  rw [CStarRing.norm_star_mul_self] at hd
  change ‖L‖ ≤ Real.sqrt 2
  nlinarith [norm_nonneg L, Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]

end JW
end C113
