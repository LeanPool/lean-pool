/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval

/-! # Exact nodes and multiplicities of the C153 finite witness -/

@[expose] public section

open scoped BigOperators

namespace C153.ConfluentFourier

noncomputable section

/-- The exact signed Laurent frequency band in Appendix A.3. -/
def band (Q R : ℕ) : Finset ℤ :=
  Finset.Icc (-(R * Q : ℕ) : ℤ) (R * Q : ℕ)

/-- The triangular multiplicities in Eq. (A1). -/
def multiplicity (Q R : ℕ) (r : ℤ) : ℕ := Q + 1 - (r.natAbs ⌈/⌉ R)

/-- The multiplicity condition is exactly the Laurent support condition in Appendix A.2. -/
theorem lt_multiplicity_iff (Q R : ℕ) (hR : 0 < R) (r : ℤ) (k : ℕ) :
    k < multiplicity Q R r ↔ k ≤ Q ∧ r.natAbs ≤ R * (Q - k) := by
  unfold multiplicity
  rw [← ceilDiv_le_iff_le_mul hR]
  omega

/-- Membership in the frequency band is equivalent to the absolute frequency bound. -/
theorem mem_band_iff_natAbs_le {Q R : ℕ} {r : ℤ} :
    r ∈ band Q R ↔ r.natAbs ≤ R * Q := by
  simp only [band, Finset.mem_Icc]
  omega

/-- The interpolation matrix has exactly the number of samples printed in Appendix A. -/
theorem sum_multiplicity_band (Q R : ℕ) (hR : 0 < R) :
    ∑ r ∈ band Q R, multiplicity Q R r = (Q + 1) * (R * Q + 1) := by
  have hfilter (r : ℤ) :
      (Finset.range (Q + 1)).filter (fun k => r.natAbs ≤ R * (Q - k)) =
        Finset.range (multiplicity Q R r) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, lt_multiplicity_iff Q R hR]
    omega
  calc
    _ = ∑ r ∈ band Q R, ((Finset.range (Q + 1)).filter (fun k => r.natAbs ≤ R * (Q - k))).card := by
      simp only [hfilter, Finset.card_range]
    _ = ∑ k ∈ Finset.range (Q + 1), ((band Q R).filter (fun r => r.natAbs ≤ R * (Q - k))).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ k ∈ Finset.range (Q + 1), (2 * (R * (Q - k)) + 1) := by
      apply Finset.sum_congr rfl
      intro k _
      have heq : (band Q R).filter (fun r => r.natAbs ≤ R * (Q - k)) = band (Q - k) R := by
        ext r
        rw [Finset.mem_filter, mem_band_iff_natAbs_le, mem_band_iff_natAbs_le]
        exact and_iff_right_of_imp (fun h => h.trans (Nat.mul_le_mul_left R (Nat.sub_le _ _)))
      rw [heq, band, Int.card_Icc]
      omega
    _ = _ := by
      have hsum : ∑ k ∈ Finset.range (Q + 1), (Q - k) = ∑ k ∈ Finset.range (Q + 1), k := by
        simpa using Finset.sum_range_reflect (fun k : ℕ => k) (Q + 1)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have htriangle := Finset.sum_range_id_mul_two (Q + 1)
      rw [show Q + 1 - 1 = Q by omega] at htriangle
      calc
        _ = R * ((∑ k ∈ Finset.range (Q + 1), k) * 2) + (Q + 1) := by
          rw [← mul_assoc, mul_comm (2 : ℕ) R, mul_assoc, mul_comm (2 : ℕ), Nat.cast_id]
        _ = _ := by rw [htriangle]; ring

/-- The actual step size `2π/m`. -/
def step (m : ℝ) : ℝ := 2 * Real.pi / m

/-- The actual Fourier interpolation node `a_r`. -/
def node (m : ℝ) (r : ℤ) : ℂ := Complex.exp (Complex.I * ((r : ℝ) * step m : ℝ))

/-- The Fourier nodes lie on the unit circle. -/
theorem norm_node (m : ℝ) (r : ℤ) : ‖node m r‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem chord (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ =
      2 * |Real.sin ((x - y) / 2)| := by
  have hx : Complex.exp (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [hx, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]

/-- The spacing condition in A.3 holds at the actual Fourier nodes. -/
theorem node_separation (m : ℝ) (hm : 0 < m) (r s : ℤ)
    (hrs : |(r : ℝ) - (s : ℝ)| ≤ m / 2) :
    4 / m * |(r : ℝ) - (s : ℝ)| ≤ ‖node m r - node m s‖ := by
  let x := ((r : ℝ) - (s : ℝ)) * (Real.pi / m)
  have hx : |x| ≤ Real.pi / 2 := by
    have hπm : 0 < Real.pi / m := div_pos Real.pi_pos hm
    rw [show |x| = |(r : ℝ) - (s : ℝ)| * (Real.pi / m) by simp [x, abs_mul, abs_of_pos hπm]]
    calc
      _ ≤ (m / 2) * (Real.pi / m) := mul_le_mul_of_nonneg_right hrs hπm.le
      _ = _ := by field_simp
  have harg : (((r : ℝ) * step m) - ((s : ℝ) * step m)) / 2 = x := by
    unfold x step
    ring
  rw [node, node, chord, harg]
  calc
    4 / m * |(r : ℝ) - (s : ℝ)| = 2 * (2 / Real.pi * |x|) := by
      rw [show |x| = |(r : ℝ) - (s : ℝ)| * (Real.pi / m) by
        simp [x, abs_mul, abs_of_pos (div_pos Real.pi_pos hm)]]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hx) (by norm_num)

/-- Taking a sample point to an integer Laurent power yields the same node phase. -/
theorem node_pow (m : ℝ) (r : ℤ) (j : ℕ) :
    (node m r) ^ j = (Complex.exp (Complex.I * ((j : ℝ) * step m : ℝ))) ^ r := by
  rw [node, ← Complex.exp_natCast_mul, ← Complex.exp_intCast_mul]
  push_cast
  congr 1
  ring

end

end C153.ConfluentFourier
