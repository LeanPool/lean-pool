/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11WeakWindowModes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.L2Space

/-! Exact finite-time integrals of the kernel-checked modal formula. -/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace C187.PassB

theorem integrated_shifted_mode (a b ℓ : ℝ) (hab : a ≤ b) :
    (∫ t in Ioc a b, ℓ * Real.exp (-(t*ℓ))) =
      Real.exp (-(a*ℓ)) - Real.exp (-(b*ℓ)) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => -Real.exp (-(t*ℓ)))
      (ℓ * Real.exp (-(x*ℓ))) x := by
    have h₀ : HasDerivAt (fun t : ℝ => -(t*ℓ)) (-ℓ) x := by
      convert ((hasDerivAt_id x).mul_const ℓ).neg using 1
      · ext y; rfl
      · ring
    have h := h₀.exp.neg
    convert h using 1; ring
  have hc : Continuous (fun t : ℝ => ℓ * Real.exp (-(t*ℓ))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (hc.intervalIntegrable a b)]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem integral_heat_window_of_modes
    (R : H →L[ℝ] H) (hc : IsCompactOperator R) (hs : R.IsSymmetric)
    (s E : ℝ) (u : H) (U : ℝ → H) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hInt : IntegrableOn U (Ioc a b))
    (hModes : ∀ t ∈ Ioc a b, ∀ (r : ℝ) (v : H), R v = r • v →
      ⟪U t, v⟫_ℝ = if 0 < r then
        (r⁻¹ - s - E) * Real.exp (-(t * (r⁻¹ - s - E))) * ⟪u, v⟫_ℝ else 0) :
    (∫ t in Ioc a b, U t) =
      Real.exp (a * E) • compactResolventHeat R hc hs s a.toNNReal u -
      Real.exp (b * E) • compactResolventHeat R hc hs s b.toNNReal u := by
  apply eq_of_inner_resolvent_modes R hc hs
  intro r v hv
  let S := compactResolventHeat R hc hs s
  change ⟪∫ t in Ioc a b, U t, v⟫_ℝ =
    ⟪Real.exp (a * E) • S a.toNNReal u - Real.exp (b * E) • S b.toNNReal u, v⟫_ℝ
  have hPair : ⟪∫ t in Ioc a b, U t, v⟫_ℝ = ∫ t in Ioc a b, ⟪U t,v⟫_ℝ := by
    simpa only [real_inner_comm v] using (integral_inner hInt v).symm
  have hSym (t : ℝ≥0) : ⟪S t u, v⟫_ℝ = ⟪u,S t v⟫_ℝ :=
    compactResolventHeat_isSymmetric R hc hs s t u v
  rw [hPair, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hSym, hSym]
  by_cases hr : 0 < r
  · let ℓ := r⁻¹ - s - E
    have hEv (t : ℝ) (ht : 0 ≤ t) :
        Real.exp (t*E) * ⟪u,S t.toNNReal v⟫_ℝ = Real.exp (-(t*ℓ)) * ⟪u, v⟫_ℝ := by
      have he := compactResolventHeat_apply_positive_eigenvector R hc hs s t.toNNReal hr hv
      change S t.toNNReal v = _ at he
      rw [he, real_inner_smul_right, Real.coe_toNNReal _ ht, ← mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [ℓ]
      ring
    rw [hEv a ha, hEv b (ha.trans hab), ← sub_mul]
    calc
      _ = ∫ t in Ioc a b, (ℓ * Real.exp (-(t*ℓ))) * ⟪u, v⟫_ℝ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        simpa only [hr, ite_true, ℓ] using hModes t ht r v hv
      _ = _ := by rw [integral_mul_const, integrated_shifted_mode a b ℓ hab]
  · have hEv (t : ℝ≥0) : S t v = 0 := by
      simpa only [S, resolventHeatWeight, hr, ite_false, zero_smul] using
        compactResolventHeat_apply_eigenvector R hc hs s t hv
    rw [hEv, hEv, inner_zero_right, mul_zero, mul_zero, sub_zero]
    have hh : (∫ t in Ioc a b, ⟪U t,v⟫_ℝ) = ∫ _ : ℝ in Ioc a b, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc
        (fun t ht => by simpa only [hr, ite_false] using hModes t ht r v hv)
    rw [hh, integral_zero]

end C187.PassB
