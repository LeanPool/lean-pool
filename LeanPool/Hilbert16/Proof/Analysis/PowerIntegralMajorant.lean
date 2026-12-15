/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A power-integral majorant for the normalized forward saddle passage

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4, expanding the corrected forward
passage argument in `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4,
proof of Lemma 2.3, lines 265–267. DAG node: `G09C_PowerIntegralMajorant`.

The orbit envelope `(s / y) ^ c` is bounded by a power with exponent `eta < 1`.
This gives a uniform bound through `c = 1`. All integrals are proper interval
integrals with positive lower endpoint; no value or regularity at zero is used.
-/

@[expose] public section

noncomputable section

open Set

namespace Hilbert16

/-- A positive power envelope controls its integral and the weighted error integrals.

Source: `coord/PROOF_ROUTE.md`, Section 2, item 4; manuscript §2.4, lines 265–267.
DAG node: `G09C_PowerIntegralMajorant`. This is the quantitative majorant used by
`G09C_LogPassageEstimate`, with the positive normalized orbit as `f` and the mixed
error or its spatial variation as `g`.

Proof, following the eight steps of the DAG:

1. Put `delta = 1 - eta`. The hypotheses give `delta > 0`, and for every
`y ∈ [s,b]` we have `y > 0` and `0 < s/y ≤ 1`. All divisions below therefore
have positive denominators. Only `s ≤ b`, rather than `s < b`, is needed.

2. Put `a = s ^ eta`, `k(y) = y ^ (-eta)` and `m(y) = a * k(y)`.
The positive-base formula `y ^ r = exp(log y * r)` shows that `k` and `m`
are continuous on `[s,b]`; also `a > 0`. They, `f`, and the zero function
are interval integrable by `ContinuousOn.intervalIntegrable_of_Icc`.
Their integrability on `(s,b]` is the first conjunct of `IntervalIntegrable`.
Continuity at zero is not asserted or needed.

3. Since `eta ≤ c` and `0 < s/y ≤ 1`, exponent antitonicity gives
`(s/y)^c ≤ (s/y)^eta`. The quotient-power identity rewrites the right side as
`s^eta / y^eta`. The positive-base exponential formula and `exp(-z) = 1/exp(z)`
give `y^(-eta) = (y^eta)⁻¹`, hence `0 ≤ f(y) ≤ m(y)` on `[s,b]`.

4. Restrict these inequalities to the measurable set `(s,b]`, and apply
`MeasureTheory.setIntegral_mono_on` with the established integrability.
For `s ≤ b`, `intervalIntegral.integral_of_le` identifies the set integrals
with the corresponding interval integrals. Comparing first `0` with `f`,
then `f` with `m`, gives `0 ≤ ∫_s^b f ≤ ∫_s^b m`.

5. Pull out `a` by `intervalIntegral.integral_const_mul`. Apply
`intervalIntegral.integral_rpow` at exponent `-eta`; its hypothesis `-1 < -eta`
follows from `eta < 1`. Thus
`∫_s^b m = s^eta * (b^(1-eta) - s^(1-eta)) / (1-eta)`.
There is no division by `c-1`, even at the resonant value `c = 1`.

6. Apply exponent antitonicity with base `b`, larger exponent `delta > 0`,
and smaller exponent `0`. It gives `b^delta ≤ b^0 = 1`. Positivity of
`s^delta` implies `b^delta - s^delta ≤ 1`. Multiplying by `s^eta > 0` and
dividing by `delta > 0` yields the stated uniform upper bound.

7. Given `M ≥ 0` and `g` as in the last clause, divide its pointwise bound by
`y > 0` to obtain `0 ≤ |g(y)|/y ≤ M*f(y)`. The functions `|g(y)|/y`, `g(y)/y`
and `M*f(y)` are continuous on `[s,b]`, hence interval integrable. Use the
same set-integral comparison and ordered-interval conversion as in step 4,
then pull out `M`. The bound from step 6 gives
`∫_s^b |g(y)|/y ≤ M * ∫_s^b f ≤ M*s^eta/(1-eta)`.

8. Apply `MeasureTheory.abs_integral_le_integral_abs` to `g(y)/y` with
Lebesgue measure restricted to `(s,b]`. Convert back to interval integrals.
On this set `|g(y)/y| = |g(y)|/y` since `y > 0`, so step 7 gives the final
bound on the absolute value of the signed integral.

Edge checks: `s = b`, including `s = b = 1`, gives zero integrals and a zero
endpoint difference. `eta = c`, `c = 1` and `M = 0` are allowed. At `eta = c`
the choice `f(y) = (s/y)^eta` attains the first upper bound. `eta = 1` is
excluded; no bound uniform as `eta` tends to `1` is asserted. Hypotheses on
`f` and `g` concern only `[s,b]`, so arbitrary extensions outside it are harmless.
-/
theorem powerIntegralMajorant
    (s b c eta : ℝ)
    (hs : 0 < s) (hsb : s ≤ b) (hb : b ≤ 1)
    (heta : 0 < eta) (heta_one : eta < 1) (heta_c : eta ≤ c)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc s b))
    (hf_nonneg : ∀ y ∈ Icc s b, 0 ≤ f y)
    (hf_le : ∀ y ∈ Icc s b, f y ≤ (s / y) ^ c) :
    0 ≤ (∫ y in s..b, f y) ∧
      (∫ y in s..b, f y) ≤
        s ^ eta * (b ^ (1 - eta) - s ^ (1 - eta)) / (1 - eta) ∧
      s ^ eta * (b ^ (1 - eta) - s ^ (1 - eta)) / (1 - eta) ≤
        s ^ eta / (1 - eta) ∧
      ∀ (M : ℝ) (g : ℝ → ℝ),
        0 ≤ M → ContinuousOn g (Icc s b) →
        (∀ y ∈ Icc s b, |g y| ≤ M * y * f y) →
        (∫ y in s..b, |g y| / y) ≤ M * s ^ eta / (1 - eta) ∧
          |∫ y in s..b, g y / y| ≤ M * s ^ eta / (1 - eta) := by
  have hypos (y : ℝ) (hy : y ∈ Icc s b) : 0 < y := hs.trans_le hy.1
  have hs_power : 0 < s ^ eta := Real.rpow_pos_of_pos hs eta
  have heta_range : eta ∈ Ioo (0 : ℝ) 1 := ⟨heta, heta_one⟩
  have hden : 0 < 1 - eta := sub_pos.mpr heta_range.2
  have hf_int := hf.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hsb
  have hlog : ContinuousOn Real.log (Icc s b) :=
    continuousOn_id.log (fun y hy ↦ (hypos y hy).ne')
  have hk : ContinuousOn (fun y : ℝ ↦ y ^ (-eta)) (Icc s b) :=
    ((hlog.mul_const (-eta)).rexp).congr
      (fun y hy ↦ Real.rpow_def_of_pos (hypos y hy) (-eta))
  have hm_int := (hk.const_mul (s ^ eta)).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) hsb
  have hmajor (y : ℝ) (hy : y ∈ Icc s b) : f y ≤ s ^ eta * y ^ (-eta) := by
    calc
      f y ≤ (s / y) ^ c := hf_le y hy
      _ ≤ (s / y) ^ eta := Real.rpow_le_rpow_of_exponent_ge
        (div_pos hs (hypos y hy)) ((div_le_one (hypos y hy)).mpr hy.1) heta_c
      _ = s ^ eta * y ^ (-eta) := by
        rw [Real.div_rpow hs.le (hypos y hy).le,
          Real.rpow_def_of_pos (hypos y hy) eta,
          Real.rpow_def_of_pos (hypos y hy) (-eta), mul_neg, Real.exp_neg,
          div_eq_mul_inv]
  have hzero : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) MeasureTheory.volume s b :=
    continuousOn_const.intervalIntegrable_of_Icc hsb
  have hnonneg : 0 ≤ (∫ y in s..b, f y) := by
    rw [intervalIntegral.integral_of_le hsb]
    simpa only [MeasureTheory.integral_zero] using
      MeasureTheory.setIntegral_mono_on hzero.1 hf_int.1 measurableSet_Ioc
        (fun y hy ↦ hf_nonneg y ⟨hy.1.le, hy.2⟩)
  have hcompare : (∫ y in s..b, f y) ≤ ∫ y in s..b, s ^ eta * y ^ (-eta) := by
    rw [intervalIntegral.integral_of_le hsb, intervalIntegral.integral_of_le hsb]
    exact MeasureTheory.setIntegral_mono_on hf_int.1 hm_int.1 measurableSet_Ioc
      (fun y hy ↦ hmajor y ⟨hy.1.le, hy.2⟩)
  have heval : (∫ y in s..b, s ^ eta * y ^ (-eta)) =
      s ^ eta * (b ^ (1 - eta) - s ^ (1 - eta)) / (1 - eta) := by
    -- The integral formula is in the root namespace, despite the earlier DAG attribution.
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (show -1 < -eta by linarith)),
      show -eta + 1 = 1 - eta by ring, mul_div_assoc]
  have hmain := hcompare.trans_eq heval
  have hb_power : b ^ (1 - eta) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge (hs.trans_le hsb) hb hden.le
  have hend : s ^ eta * (b ^ (1 - eta) - s ^ (1 - eta)) / (1 - eta) ≤
      s ^ eta / (1 - eta) := by
    apply (div_le_div_iff_of_pos_right hden).mpr
    have hdiff : b ^ (1 - eta) - s ^ (1 - eta) ≤ 1 :=
      (sub_le_self _ (Real.rpow_pos_of_pos hs (1 - eta)).le).trans hb_power
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff hs_power.le
  refine ⟨hnonneg, hmain, hend, ?_⟩
  intro M g hM hg hg_bound
  have hg_abs_int :=
    (hg.abs.div continuousOn_id (fun y hy ↦ (hypos y hy).ne')).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hsb
  have hMf_int := (hf.const_mul M).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) hsb
  have hg_major (y : ℝ) (hy : y ∈ Icc s b) : |g y| / y ≤ M * f y := by
    apply (div_le_iff₀ (hypos y hy)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hg_bound y hy
  have hweight : (∫ y in s..b, |g y| / y) ≤ M * s ^ eta / (1 - eta) := by
    calc
      (∫ y in s..b, |g y| / y) ≤ ∫ y in s..b, M * f y := by
        rw [intervalIntegral.integral_of_le hsb, intervalIntegral.integral_of_le hsb]
        exact MeasureTheory.setIntegral_mono_on hg_abs_int.1 hMf_int.1 measurableSet_Ioc
          (fun y hy ↦ hg_major y ⟨hy.1.le, hy.2⟩)
      _ = M * ∫ y in s..b, f y := intervalIntegral.integral_const_mul M f
      _ ≤ M * (s ^ eta / (1 - eta)) :=
        mul_le_mul_of_nonneg_left (hmain.trans hend) hM
      _ = M * s ^ eta / (1 - eta) := (mul_div_assoc _ _ _).symm
  refine ⟨hweight, ?_⟩
  calc
    |∫ y in s..b, g y / y| ≤ ∫ y in s..b, |g y / y| := by
      simp only [intervalIntegral.integral_of_le hsb]
      exact MeasureTheory.abs_integral_le_integral_abs
    _ = ∫ y in s..b, |g y| / y := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hsb] at hy
      change |g y / y| = |g y| / y
      rw [abs_div, abs_of_pos (hypos y hy)]
    _ ≤ M * s ^ eta / (1 - eta) := hweight

end Hilbert16
