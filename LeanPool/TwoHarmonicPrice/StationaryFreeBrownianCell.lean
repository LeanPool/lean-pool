/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.StationaryCellExactFrontier
public import LeanPool.TwoHarmonicPrice.NativeUpperCellMidpointMarkov

/-! Exact independent-exponential readback of the Brownian atom at fixed mobility. -/
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped NNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.StationaryExp

open scoped ComplexConjugate

/-- Gives the constant transverse density equal to one. -/
def unitDensity (L : ℝ) : AddCircle L →ᵇ ℝ :=
  BoundedContinuousFunction.const _ 1

theorem stationary_free_mode (L : ℝ) [hL : Fact (0 < L)] {m e : ℝ} (hm : 0 < m) (he : 0 ≤ e)
    (n : ℕ) :
    nativeStationaryCorrelation L (unitDensity L) zero_lt_one (fun _ => le_rfl) 0 m e
        (n : ℤ) =
      (1 + (m + e) * (n : ℝ) ^ 2)⁻¹ := by
  let a := 1 + (m + e) * (n : ℝ) ^ 2
  have ha : 0 < a := by unfold a; positivity
  let f (t : ℝ) := (a : ℂ)⁻¹ * Cell.phase n t
  let p (t : ℝ) := ((m : ℂ) * Complex.I * n * (a : ℂ)⁻¹) * Cell.phase n t
  have hf :
    CellEnergy.Solves m 0 (fun _ => 1 + e * (n : ℝ) ^ 2) (fun t => (1 : ℝ) • Cell.phase n t) L
      f p := by
    constructor
    · intro t _
      have d :=
        ((SmoothCell.phase_hasDerivAt n t).const_mul (a : ℂ)⁻¹).hasDerivWithinAt (s :=
          Icc 0 L)
      convert d using 1
      unfold p
      rw [Complex.real_smul]
      push_cast
      field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne']
    · intro t _
      have d :=
        ((SmoothCell.phase_hasDerivAt n t).const_mul
              ((m : ℂ) * Complex.I * n * (a : ℂ)⁻¹)).hasDerivWithinAt
          (s := Icc 0 L)
      convert d using 1
      simp only [neg_zero, zero_div, zero_smul, zero_add, one_smul, f, Complex.real_smul]
      push_cast
      have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp
      unfold a
      push_cast
      ring_nf
      simp [Complex.I_sq]
  have ft : f L = Cell.phase n L * f 0 := by simp [f, mul_comm]
  have pt : p L = Cell.phase n L * p 0 := by
    simp only [p, SmoothCell.phase_zero, mul_one]
    ring
  have mass : (∫ _ : ℝ in 0..L, (1 : ℝ)) = L := by simp
  rw [stationaryCorrelation_eq_smoothObservable L 0 m e hm he (unitDensity L) zero_lt_one
      (fun _ => le_rfl) (ρ := fun _ => 1) continuous_const (fun _ => rfl) mass n hf ft pt]
  have val (t : ℝ) : (1 : ℝ) • (f t * conj (Cell.phase n t)) = (a : ℂ)⁻¹ := by
    unfold f
    rw [one_smul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      SmoothCell.phase_norm]
    simp
  unfold SmoothCell.observable
  simp_rw [val]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    inv_mul_cancel_left₀ (show (L : ℂ) ≠ 0 by exact_mod_cast hL.out.ne'), ←
    Complex.ofReal_inv, Complex.ofReal_re]

theorem stationary_brownian_limit (L : ℝ) [Fact (0 < L)] {m : ℕ → ℝ} (hm : ∀ k, 0 < m k)
    (hm0 : Tendsto m atTop (𝓝 0)) (n : ℕ) :
    Tendsto
      (fun k =>
        (1 -
            nativeStationaryCorrelation L (unitDensity L) zero_lt_one (fun _ => le_rfl) 0
              (m k / 2) (m k / 2) (n : ℤ)) /
          m k)
      atTop (𝓝 ((n : ℝ) ^ 2)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hm0.mul_const ((n : ℝ) ^ 2))
  rw [zero_mul, add_zero] at h
  have lim := (tendsto_const_nhds (x := (n : ℝ) ^ 2)).div h one_ne_zero
  rw [div_one] at lim
  refine lim.congr' (Eventually.of_forall fun k => ?_)
  have pos := hm k
  simp only [Pi.div_apply]
  rw [stationary_free_mode L (by positivity) (by positivity), add_halves]
  have hne : 1 + m k * (n : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

end C201.AppendixB.StationaryExp
