/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar integrating-factor jump across two half-orbits

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–248,
the normal equation and integrating-factor step in `lem:melnikov`;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG node: `G06C_IntegratingFactorJump`.

This is the scalar analytic step used after the actual separatrix variations and
their weighted endpoint limits have been constructed. It assumes those limits and
absolute integrability explicitly. The two half-line solutions may have different
values at zero; neither is required to be differentiable there.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace Hilbert16.Melnikov

/-- The unstable-minus-stable jump equals the full-line weighted forcing integral.

Source: §2.3, lines 243–248 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
DAG node `G06C_IntegratingFactorJump`. The source gives the scalar normal equation;
the seven-step proof below expands its omitted half-line boundary calculation.

`HasDerivAt` on each open half-line encodes both differentiability and the equation
`z' = k z + B`. The `ContinuousOn` assumptions include the finite endpoint from its
respective side, without identifying the two endpoint values. `Integrable` means
absolute Lebesgue integrability of `E * B`; it imposes no full-line integrability on
`k`, `E`, or either solution. Both limits are of the weighted solutions. The local
`let` fixes `E` to the normalized exponential of an oriented interval integral,
including at negative times; it is not a freely supplied coefficient.

Proof (to be formalized in stage 3):

1. Put `H(t) = integral from 0 to t of k`. Continuity of `k` gives interval
   integrability on every `0..t`, strong measurability at `nhds t`, and continuity
   at `t`. `intervalIntegral.integral_hasDerivAt_right` gives `H'(t) = k(t)` for
   every real `t`, including zero and negative times.
2. Negation, `Real.hasDerivAt_exp` and the scalar chain rule give
   `E'(t) = E(t) * (-k(t)) = -k(t) * E(t)`. Thus `E` is continuous. The equal-endpoint
   integral is zero, so `E(0) = exp(0) = 1`.
3. Write `f = E * B`, `gU = E * zU` and `gS = E * zS`. Restrict the assumed
   integrability of `f` to `Iic 0` and `Ioi 0`. Products with the continuous `E`
   give continuity of `gU` on `Iic 0` and of `gS` on `Ici 0`, hence the required
   one-sided endpoint continuity. The two limits are the supplied hypotheses.
4. On each open half-line the product rule and the corresponding ODE give
   `(E*z)' = (-k*E)*z + E*(k*z+B) = E*B = f`. This uses only real-ring cancellation;
   no derivative at zero is used.
5. Apply `MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto` to `gU`, derivative
   `f`, endpoint zero and limit zero. Its conclusion is
   `integral over Iic 0 of f = gU(0) - 0 = zU(0)`.
6. Apply `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto` to `gS`, derivative
   `f`, endpoint zero and limit zero. Its conclusion is
   `integral over Ioi 0 of f = 0 - gS(0) = -zS(0)`. This fixes the stable sign.
7. `Iic 0` and `Ioi 0` are disjoint measurable sets whose union is the real line.
   `MeasureTheory.setIntegral_union` adds the two integrals to give
   `integral of f = zU(0) - zS(0)`. Reverse this equality. The sets partition zero
   exactly, so no extra endpoint contribution or atomlessness argument is needed.
-/
theorem integratingFactorJump (k B zU zS : ℝ → ℝ)
    (hk : Continuous k) (_hB : Continuous B)
    (hzU : ContinuousOn zU (Iic 0)) (hzS : ContinuousOn zS (Ici 0))
    (hodeU : ∀ t ∈ Iio (0 : ℝ), HasDerivAt zU (k t * zU t + B t) t)
    (hodeS : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt zS (k t * zS t + B t) t) :
    let E : ℝ → ℝ := fun t ↦ Real.exp (-(∫ u in (0 : ℝ)..t, k u))
    Integrable (fun t ↦ E t * B t) →
      Tendsto (fun t ↦ E t * zU t) atBot (𝓝 0) →
      Tendsto (fun t ↦ E t * zS t) atTop (𝓝 0) →
      zU 0 - zS 0 = ∫ t, E t * B t := by
  intro E hEB hlimU hlimS
  have hE (t : ℝ) : HasDerivAt E (E t * (-k t)) t := by
    exact ((intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
      hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).neg).exp
  have hEcont : Continuous E := continuous_iff_continuousAt.mpr
    (fun t ↦ (hE t).continuousAt)
  have hEzero : E 0 = 1 := by simp [E]
  have hU : ∀ t ∈ Iio (0 : ℝ),
      HasDerivAt (fun t ↦ E t * zU t) (E t * B t) t := by
    intro t ht
    convert (hE t).mul (hodeU t ht) using 1
    ring
  have hS : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ E t * zS t) (E t * B t) t := by
    intro t ht
    convert (hE t).mul (hodeS t ht) using 1
    ring
  have hleft := integral_Iic_of_hasDerivAt_of_tendsto
    ((hEcont.continuousOn.mul hzU) 0 (by simp)) hU hEB.integrableOn hlimU
  have hright := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hEcont.continuousOn.mul hzS) 0 (by simp)) hS hEB.integrableOn hlimS
  have hsum := setIntegral_union (Iic_disjoint_Ioi (a := (0 : ℝ)) le_rfl)
    measurableSet_Ioi (hEB.integrableOn (s := Iic 0))
    (hEB.integrableOn (s := Ioi 0))
  simpa only [Iic_union_Ioi, setIntegral_univ, hleft, hright, Pi.mul_apply, hEzero,
    one_mul, sub_zero, zero_sub, ← sub_eq_add_neg] using hsum.symm

end Hilbert16.Melnikov
