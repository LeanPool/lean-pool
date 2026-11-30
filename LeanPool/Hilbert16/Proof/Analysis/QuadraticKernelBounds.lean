/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic kernel estimates

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, the proof of
`lem:melnikov`, lines 243–251, especially line 250. DAG node: `G07_QuadraticKernelBounds`.
See also `coord/PROOF_ROUTE.md`, Section 2, item 3.

These model Lebesgue integrals supply the square-root mass scale and logarithmic error
bound in `G07_Concentration`. The local quadratic comparison with the edge function and
the conversion of the edge measure to a positive local density are separate obligations.
The constants here depend only on the positive radius and quadratic coefficient.
-/

@[expose] public section

namespace Hilbert16

open Set MeasureTheory

/-- Exact weighted integral and quantitative bounds for a quadratic kernel.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, `lem:melnikov`,
lines 243–251, especially the quadratic rescaling and error estimate at line 250.
The following eight-step proof is the agent-written expansion recorded in
`G07_QuadraticKernelBounds`.

The local abbreviations `k` and `w` are explicit functions, and `B` is an explicit
constant depending only on `δ` and `κ`. The inverse in `k` is `1 / (1 + κ * T * u^2)`.
All measures are explicitly Lebesgue `volume`. Integrability is asserted on both the
closed and open intervals. The two endpoint equalities transfer the upper and lower
mass bounds and the exact weighted formula to the open interval; the logarithmic
inequality is also stated directly for both intervals.

The lower bound requires `1 ≤ δ * sqrt T`, including equality. Every denominator
and square root in a bound has a positive argument under the corresponding hypotheses.
The logarithmic estimate starts at `T = 2`, including that endpoint. In particular it
does not assert a bound by `log T / T` at `T = 1`. No derivative of `|u|` at zero is used.

Natural-language proof:

1. Fix `T > 0`, put `A = κ*T` and `b = sqrt A`, and write `f = k T`, `g = w T`.
   Then `A,b > 0`, `b^2 = A`, and `1 + A*u^2 ≥ 1` for all real `u`. Both `f` and
   `g` are continuous and nonnegative. They and constant functions are integrable
   on every compact interval used below by `G07_CompactContinuousIntegrable`.
   To use that node's finite-measure wording literally, restrict volume to
   `[-δ,δ]`; this is a finite Borel measure, and its restriction to a subinterval
   is that subinterval's restricted volume. The underlying Mathlib theorem also
   applies directly to locally finite volume. Restriction supplies integrability
   on the half-open intervals and hence oriented interval integrability.

2. By `M_G07_IntegralIccIoc`, deletion of the left Lebesgue-null endpoint identifies
   each closed set integral with its half-open set integral. Then
   `M_G07_IntervalIntegralOfLe` identifies it with the oriented integral for the
   ordered endpoints used here. This applies to the full interval, the two halves,
   and the central interval in the lower bound.

3. Algebra gives `f(u) = (1 + (b*u)^2)⁻¹`. Since `b > 0`,
   `M_G07_KernelWholeLineIntegrable` supplies whole-line integrability, and
   `M_G07_KernelWholeLineIntegral` gives its integral as `π/|b| = π/b`.
   Apply `M_G07_SetIntegralMonoSet` to the inclusion `[-δ,δ] ⊆ ℝ`, using
   nonnegativity of `f`. The resulting upper bound is
   `π / (sqrt κ * sqrt T)` because `sqrt (κ*T) = sqrt κ * sqrt T`.

4. If `1 ≤ δ * sqrt T`, put `r = 1 / sqrt T > 0`. Then `r ≤ δ`. For `|u| ≤ r`,
   `T*u^2 ≤ 1`, so `f(u) ≥ 1/(1+κ)`. By `G07_SetIntegralMono`, the integral
   on `[-r,r]` is at least the integral of this constant. By step 2 and
   `M_G09A4_IntervalIntegralConstant`, that integral is `2*r/(1+κ)`.
   Apply `M_G07_SetIntegralMonoSet` to `[-r,r] ⊆ [-δ,δ]` and use nonnegativity.
   The claimed lower bound `2 / ((1+κ)*sqrt T)` follows.

5. Define `H₊(u) = log(1+A*u^2)/(2*A)` and `H₋(u) = -log(1+A*u^2)/(2*A)`.
   The logarithm argument is at least one, so both primitives are continuous.
   The polynomial derivative is `2*A*u`. The logarithmic chain rule
   `M_C03_LogDerivative`, division by the nonzero constant `2*A`, and negation
   give `H₊'(u) = u/(1+A*u^2)` and `H₋'(u) = -u/(1+A*u^2)`.
   These equal `g(u)` on `[0,δ]` and `[-δ,0]`, respectively.

6. Apply `M_G09D_InteriorDerivativeIntegral` to `H₊` on `[0,δ]` and to `H₋`
   on `[-δ,0]`, using the continuity and derivatives from step 5 and integrability
   from step 1. Since `log 1 = 0` and `(-δ)^2 = δ^2`, each integral is
   `log(1+A*δ^2)/(2*A)`. Add the two integrals with
   `M_G07_IntervalIntegralAdjacent` and use step 2. The full weighted integral
   is therefore `log(1+κ*T*δ^2)/(κ*T)`. This evaluates the absolute-value
   numerator directly and requires no odd cancellation.

7. For `T ≥ 2`, let `c = κ*δ^2 > 0` and `ℓ = log(1+c) > 0`.
   `M_A05_LogStrictMono`, compared with `log 1 = 0`, gives `ℓ > 0` and
   `log 2 > 0`. Non-strict log monotonicity follows from the strict version by
   separating equality from strict inequality. Since `1+c*T ≤ T*(1+c)`,
   this monotonicity and `M_A05_LogMul` give
   `log(1+c*T) ≤ log T + ℓ`. Also `log T ≥ log 2 > 0`, so
   `ℓ ≤ (ℓ/log 2)*log T`. Thus
   `log(1+c*T) ≤ (1+ℓ/log 2)*log T`. Divide by `κ*T > 0` and apply step 6.
   This gives the weighted bound with the displayed `B`; its numerator and
   denominator are positive, so `B > 0`. Its positivity is independent of `T`.

8. `M_G07_IntegralIccIoo` gives the two closed/open integral equalities because
   Lebesgue measure has null singleton sets. Open-interval integrability follows
   by restriction from step 1. All formulas and bounds transfer, including the
   second logarithmic bound. This removes endpoints only for the model Lebesgue
   integrals and makes no atomlessness assertion about a general edge measure.
-/
theorem quadraticKernelBounds (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    let k : ℝ → ℝ → ℝ := fun T u ↦ (1 + κ * T * u ^ 2)⁻¹
    let w : ℝ → ℝ → ℝ := fun T u ↦ |u| / (1 + κ * T * u ^ 2)
    let B : ℝ := (1 + Real.log (1 + κ * δ ^ 2) / Real.log 2) / κ
    0 < B ∧
      (∀ T : ℝ, 0 < T →
        IntegrableOn (k T) (Icc (-δ) δ) volume ∧
        IntegrableOn (w T) (Icc (-δ) δ) volume ∧
        IntegrableOn (k T) (Ioo (-δ) δ) volume ∧
        IntegrableOn (w T) (Ioo (-δ) δ) volume ∧
        (∫ u in Icc (-δ) δ, k T u ∂volume) ≤ Real.pi / (Real.sqrt κ * Real.sqrt T) ∧
        (∫ u in Icc (-δ) δ, w T u ∂volume) =
          Real.log (1 + κ * T * δ ^ 2) / (κ * T) ∧
        (1 ≤ δ * Real.sqrt T →
          2 / ((1 + κ) * Real.sqrt T) ≤ ∫ u in Icc (-δ) δ, k T u ∂volume) ∧
        (∫ u in Ioo (-δ) δ, k T u ∂volume) = ∫ u in Icc (-δ) δ, k T u ∂volume ∧
        (∫ u in Ioo (-δ) δ, w T u ∂volume) = ∫ u in Icc (-δ) δ, w T u ∂volume) ∧
      (∀ T : ℝ, 2 ≤ T →
        (∫ u in Icc (-δ) δ, w T u ∂volume) ≤ B * Real.log T / T ∧
        (∫ u in Ioo (-δ) δ, w T u ∂volume) ≤ B * Real.log T / T) := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc : 0 < Real.log (1 + κ * δ ^ 2) :=
    Real.log_pos (by nlinarith [mul_pos hκ (sq_pos_of_pos hδ)])
  have hall (T : ℝ) (hT : 0 < T) :
      IntegrableOn (fun u : ℝ ↦ (1 + κ * T * u ^ 2)⁻¹) (Icc (-δ) δ) volume ∧
      IntegrableOn (fun u : ℝ ↦ |u| / (1 + κ * T * u ^ 2)) (Icc (-δ) δ) volume ∧
      (∫ u in Icc (-δ) δ, (1 + κ * T * u ^ 2)⁻¹) ≤
        Real.pi / (Real.sqrt κ * Real.sqrt T) ∧
      (∫ u in Icc (-δ) δ, |u| / (1 + κ * T * u ^ 2)) =
        Real.log (1 + κ * T * δ ^ 2) / (κ * T) ∧
      (1 ≤ δ * Real.sqrt T →
        2 / ((1 + κ) * Real.sqrt T) ≤
          ∫ u in Icc (-δ) δ, (1 + κ * T * u ^ 2)⁻¹) := by
    have hA : 0 < κ * T := mul_pos hκ hT
    have hd (u : ℝ) : 0 < 1 + κ * T * u ^ 2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA.le (sq_nonneg u))
    have hc : Continuous (fun u : ℝ ↦ 1 + κ * T * u ^ 2) := by fun_prop
    have hk : Continuous (fun u : ℝ ↦ (1 + κ * T * u ^ 2)⁻¹) :=
      hc.inv₀ (fun u ↦ ne_of_gt (hd u))
    have hw : Continuous (fun u : ℝ ↦ |u| / (1 + κ * T * u ^ 2)) :=
      continuous_abs.div hc (fun u ↦ ne_of_gt (hd u))
    have hki : IntegrableOn (fun u : ℝ ↦ (1 + κ * T * u ^ 2)⁻¹) (Icc (-δ) δ) volume :=
      hk.continuousOn.integrableOn_compact isCompact_Icc
    have hwi : IntegrableOn (fun u : ℝ ↦ |u| / (1 + κ * T * u ^ 2)) (Icc (-δ) δ) volume :=
      hw.continuousOn.integrableOn_compact isCompact_Icc
    refine ⟨hki, hwi, ?_, ?_, ?_⟩
    · have heq : (fun u : ℝ ↦ (1 + κ * T * u ^ 2)⁻¹) =
          (fun u : ℝ ↦ (1 + (Real.sqrt (κ * T) * u) ^ 2)⁻¹) := by
        funext u
        rw [mul_pow, Real.sq_sqrt hA.le]
      have hint := integrable_inv_one_add_mul_sq (ne_of_gt (Real.sqrt_pos.2 hA))
      have hbound := setIntegral_mono_set hint.integrableOn
        (ae_of_all _ (fun u ↦ inv_nonneg.mpr (by positivity :
          0 ≤ 1 + (Real.sqrt (κ * T) * u) ^ 2)))
        (ae_of_all volume (fun u (_ : u ∈ Icc (-δ) δ) ↦ mem_univ u))
      rw [heq]
      simpa only [Measure.restrict_univ, integral_univ_inv_one_add_mul_sq,
        Real.sqrt_mul hκ.le, abs_mul, abs_of_nonneg (Real.sqrt_nonneg κ),
        abs_of_nonneg (Real.sqrt_nonneg T)] using hbound
    · have hprim (u : ℝ) : HasDerivAt
          (fun x : ℝ ↦ Real.log (1 + κ * T * x ^ 2) / (2 * (κ * T)))
          (u / (1 + κ * T * u ^ 2)) u := by
        convert ((((hasDerivAt_id u).pow 2).const_mul (κ * T)).const_add 1 |>.log
          (ne_of_gt (hd u))).div_const (2 * (κ * T)) using 1 <;> dsimp
        field_simp
      have hpcont : Continuous
          (fun u : ℝ ↦ Real.log (1 + κ * T * u ^ 2) / (2 * (κ * T))) :=
        (hc.log (fun u ↦ ne_of_gt (hd u))).div_const _
      have hwpos : IntervalIntegrable (fun u : ℝ ↦ |u| / (1 + κ * T * u ^ 2))
          volume 0 δ := hw.continuousOn.intervalIntegrable_of_Icc hδ.le
      have hwneg : IntervalIntegrable (fun u : ℝ ↦ |u| / (1 + κ * T * u ^ 2))
          volume (-δ) 0 := hw.continuousOn.intervalIntegrable_of_Icc (by linarith)
      have hpos : (∫ u in (0 : ℝ)..δ, |u| / (1 + κ * T * u ^ 2)) =
          Real.log (1 + κ * T * δ ^ 2) / (2 * (κ * T)) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.le
          hpcont.continuousOn
          (fun u (hu : u ∈ Ioo 0 δ) ↦ by
            simpa only [abs_of_pos hu.1] using hprim u)
          hwpos
        simpa using hftc
      have hneg : (∫ u in (-δ)..(0 : ℝ), |u| / (1 + κ * T * u ^ 2)) =
          Real.log (1 + κ * T * δ ^ 2) / (2 * (κ * T)) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -δ ≤ 0)
          hpcont.neg.continuousOn
          (fun u (hu : u ∈ Ioo (-δ) 0) ↦ by
            simpa only [abs_of_neg hu.2, neg_div] using (hprim u).neg)
          hwneg
        simpa using hftc
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
        ← intervalIntegral.integral_add_adjacent_intervals
          hwneg hwpos, hpos, hneg]
      ring
    · intro hsize
      have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
      let r := (Real.sqrt T)⁻¹
      have hr : 0 < r := inv_pos.mpr hs
      have hrδ : r ≤ δ := by
        dsimp [r]
        rw [inv_eq_one_div]
        exact (div_le_iff₀ hs).2 hsize
      have hsub : Icc (-r) r ⊆ Icc (-δ) δ := by
        intro u hu
        exact ⟨le_trans (neg_le_neg hrδ) hu.1, le_trans hu.2 hrδ⟩
      have hsmall (u : ℝ) (hu : u ∈ Icc (-r) r) :
          (1 + κ)⁻¹ ≤ (1 + κ * T * u ^ 2)⁻¹ := by
        have hu2 : u ^ 2 ≤ r ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ r + u by linarith [hu.1])]
        have hr2 : T * r ^ 2 = 1 := by
          dsimp [r]
          rw [inv_pow, Real.sq_sqrt hT.le, mul_inv_cancel₀ hT.ne']
        have huT : T * u ^ 2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hu2 hT.le]
        apply inv_anti₀ (hd u)
        nlinarith [mul_le_mul_of_nonneg_left huT hκ.le]
      have hcmp := setIntegral_mono_on (μ := volume)
        (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
        (hk.continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc hsmall
      have hmono := setIntegral_mono_set hki
        (ae_of_all _ (fun u ↦ inv_nonneg.mpr (hd u).le)) (ae_of_all _ hsub)
      have hconst : (∫ _u in Icc (-r) r, (1 + κ)⁻¹) =
          2 / ((1 + κ) * Real.sqrt T) := by
        rw [integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
          intervalIntegral.integral_const]
        dsimp [r]
        rw [div_eq_mul_inv, mul_inv_rev]
        ring
      rw [hconst] at hcmp
      exact hcmp.trans hmono
  refine ⟨div_pos (by positivity) hκ, ?_, ?_⟩
  · intro T hT
    rcases hall T hT with ⟨hk, hw, hupper, hexact, hlower⟩
    exact ⟨hk, hw, hk.mono_set Ioo_subset_Icc_self, hw.mono_set Ioo_subset_Icc_self,
      hupper, hexact, hlower, integral_Icc_eq_integral_Ioo.symm,
      integral_Icc_eq_integral_Ioo.symm⟩
  · intro T hT
    have hTpos : 0 < T := by linarith
    have hbase : 0 < 1 + κ * δ ^ 2 := by positivity
    have harg : 0 < 1 + κ * T * δ ^ 2 := by positivity
    have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    have hlog : Real.log (1 + κ * T * δ ^ 2) ≤
        (1 + Real.log (1 + κ * δ ^ 2) / Real.log 2) * Real.log T := by
      have h₁ : Real.log (1 + κ * T * δ ^ 2) ≤
          Real.log T + Real.log (1 + κ * δ ^ 2) := by
        rw [← Real.log_mul hTpos.ne' hbase.ne']
        exact Real.log_le_log harg (by nlinarith)
      have h₂ := mul_le_mul_of_nonneg_left hlogT (div_nonneg hlogc.le hlog2.le)
      have hcanc : Real.log (1 + κ * δ ^ 2) / Real.log 2 * Real.log 2 =
          Real.log (1 + κ * δ ^ 2) := div_mul_cancel₀ _ hlog2.ne'
      nlinarith
    have hbound : (∫ u in Icc (-δ) δ, |u| / (1 + κ * T * u ^ 2)) ≤
        (1 + Real.log (1 + κ * δ ^ 2) / Real.log 2) / κ * Real.log T / T := by
      rw [(hall T hTpos).2.2.2.1]
      calc
        _ ≤ ((1 + Real.log (1 + κ * δ ^ 2) / Real.log 2) * Real.log T) /
            (κ * T) := div_le_div_of_nonneg_right hlog (mul_pos hκ hTpos).le
        _ = _ := by ring
    exact ⟨hbound, by rw [← integral_Icc_eq_integral_Ioo]; exact hbound⟩

end Hilbert16
