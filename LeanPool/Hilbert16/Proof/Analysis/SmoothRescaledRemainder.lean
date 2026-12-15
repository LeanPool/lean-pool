/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.Hilbert16.Proof.Analysis.SmoothFixedIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth extension of a rescaled remainder

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, proof of
`lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
DAG node: `G09A2B1A_SmoothRescaledRemainder`.

This is an agent-written analytic detail of the parameter-dependent Lyapunov–Perron
construction expanding the manuscript's invariant-manifold step. The integral below
extends `theta⁻¹ • R p (theta • w)` through zero scaling. At positive exponential
scales it is exactly the remainder used in weighted superposition.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Hilbert16

/-- A remainder vanishing at the state origin has a smooth rescaled integral extension.

Source: §2.4, proof of `lem:dulac`, lines 265–267, expanded by the nine proof steps of
`G09A2B1A_SmoothRescaledRemainder` and `coord/PROOF_ROUTE.md`, Section 2, item 4.
This is an analytic detail of the chosen source route, not a quoted manuscript theorem
or an additional hypothesis on the final target.

The let-bound `H` is the explicit total Bochner interval integral of the ordinary state
Fréchet derivative evaluated at `w`. It does not divide by `theta` or contain deferred
data. Smoothness and identities are asserted only for `p ∈ V`; there is no assumption
on the total extension of `R` outside `V`. The product for joint smoothness is
`(Q × E) × ℝ`, with the parameter, state and scale in that order. `F` is an arbitrary
real Banach space, including infinite-dimensional spaces. No global derivative bound,
Lipschitz condition or zero state differential is assumed in the main hypotheses.
The zero-differential hypothesis occurs only in the last, conditional conclusion.

Proof to be formalized in stage 3:

1. Put `r(p,z)=R p z`, `W=V × E`, `P=(Q × E) × ℝ`, `U=W × ℝ` and
   `Omega=U × ℝ`. These are open domains, `P` is finite-dimensional and
   `U × [0,1] ⊆ Omega`. Write `A(p,z)=fderiv ℝ (R p) z` and
   `f(((p,w),theta),s)=A(p,(s*theta) • w) w`. The integral of `f` is exactly
   the let-bound total `H` below. Only restrictions to these domains are used.

2. Let `i : E →L[ℝ] (Q × E)` send `v` to `(0,v)`. By
   `M_C11_ContDiffFrechetDerivative`, the joint differential `Dr` is smooth on
   the open `W`, also at order infinity since infinity plus one is infinity.
   The constant operator `i` is smooth. `M_G09D_ContDiffOperatorComposition`
   makes `L(p,z)=(Dr(p,z)).comp i` a smooth operator-valued function on `W`.

3. For `p ∈ V`, the affine map `z ↦ (p,z)` has derivative `i`, since its
   increment is exactly `i` of the increment. Joint smoothness on the open `W`
   gives an ordinary derivative of `r` at `(p,z)`. The chain rule
   `M_G09D_FrechetChainRule` and uniqueness of the Fréchet derivative identify
   `A(p,z)=L(p,z)`. Equality on `W` transfers smoothness to the actual state
   differential `A`. No equality outside `W` is required.

4. The polynomial map `(((p,w),theta),s) ↦ (p,(s*theta) • w)` is smooth and
   maps `Omega` into `W`: its parameter remains in `V` and the state is unrestricted.
   Use `M_C11_ContDiffComposition` to compose it with `A`, and
   `M_C11_ContDiffCLMEvaluation` to evaluate at the smooth projection `w`.
   Thus `f` is jointly smooth on `Omega` for all real `theta` and `s`.

5. At fixed `p ∈ V`, `w` and `theta`, the time inclusion stays in `Omega`.
   The integrand is therefore continuous on `[0,1]`, and
   `M_G09D_ContinuousIntervalIntegrable` supplies its interval integrability
   with respect to real volume, including at zero scaling.

6. Apply the infinity clause of `G09B_SmoothFixedIntervalIntegral` to parameter
   space `P`, open sets `U` and `Omega`, Banach codomain `F` and integrand `f`.
   Steps 1 and 4 give all its hypotheses. Its integral is exactly `H`, so `H`
   is jointly smooth on the original full `U`. There is no infinite-time integral
   or intersection of neighborhoods depending on derivative order.

7. Fix `p ∈ V`, `w` and `theta`. The curve `s ↦ (s*theta) • w` has derivative
   `theta • w`. By `M_C11_CurveChainRule`, the derivative of
   `gamma(s)=R p ((s*theta) • w)` is `A(p,(s*theta) • w) (theta • w)`, hence
   `theta • f(((p,w),theta),s)` by linearity. The curve and its derivative are
   continuous on `[0,1]`; the latter is interval integrable by
   `M_G09D_ContinuousIntervalIntegrable`. Apply `M_G09D_InteriorDerivativeIntegral`
   to obtain the derivative integral `gamma(1)-gamma(0)=R p (theta • w)`,
   using `R p 0=0`. `M_G09A2B1A_IntervalIntegralSMul` pulls out `theta`, giving
   `theta • H p w theta = R p (theta • w)` without cancelling `theta`.

8. For any `c : F`, the curve `s ↦ s • c` is continuous with constant derivative
   `c`, which is interval integrable by `M_G09D_ContinuousIntervalIntegrable`.
   `M_G09D_InteriorDerivativeIntegral` therefore gives `integral_0^1 c = c`.
   At `theta=0`, the integrand defining `H` is constantly `A(p,0) w`, proving
   the asserted zero-scale value. At `w=0`, every differential sends the input
   zero to zero, so the integrand is constantly zero and `H p 0 theta=0`.
   This argument applies to arbitrary Banach `F` and does not rely on a scalar-only
   statement of the constant-integral identity.

9. If `theta ≠ 0`, multiply the identity from step 7 by `theta⁻¹` and use the
   scalar-action laws to obtain the quotient formula. Under the optional hypothesis
   `fderiv ℝ (R p) 0=0` throughout `V`, step 8 gives `H p w 0=0`.

All clauses allow negative scaling, empty `V` and zero-dimensional `Q` or `E`.
For a smooth linear state map `R p w=L p w`, the extension equals `L p w` at
every scale, including zero; its zero-scale value need not vanish. For scalar
`R(w)=w²`, the integral is `theta*w²`, confirming the scaling sign and value at zero.
-/
theorem smoothRescaledRemainder
    {Q E F : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : Set Q) (hV : IsOpen V) (R : Q → E → F)
    (hR : ContDiffOn ℝ ∞ (fun z : Q × E ↦ R z.1 z.2) (V ×ˢ univ))
    (hRzero : ∀ p ∈ V, R p 0 = 0) :
    let H : Q → E → ℝ → F := fun p w theta ↦
      ∫ s in (0 : ℝ)..1, (fderiv ℝ (R p) ((s * theta) • w)) w
    (∀ p ∈ V, ∀ w : E, ∀ theta : ℝ,
      IntervalIntegrable (fun s ↦ (fderiv ℝ (R p) ((s * theta) • w)) w) volume 0 1) ∧
    ContDiffOn ℝ ∞ (fun z : (Q × E) × ℝ ↦ H z.1.1 z.1.2 z.2)
      ((V ×ˢ univ) ×ˢ univ) ∧
    (∀ p ∈ V, ∀ w : E, ∀ theta : ℝ, theta • H p w theta = R p (theta • w)) ∧
    (∀ p ∈ V, ∀ w : E, H p w 0 = (fderiv ℝ (R p) 0) w) ∧
    (∀ p ∈ V, ∀ theta : ℝ, H p 0 theta = 0) ∧
    (∀ p ∈ V, ∀ w : E, ∀ theta : ℝ,
      theta ≠ 0 → H p w theta = theta⁻¹ • R p (theta • w)) ∧
    ((∀ p ∈ V, fderiv ℝ (R p) 0 = 0) → ∀ p ∈ V, ∀ w : E, H p w 0 = 0) := by
  let H : Q → E → ℝ → F := fun p w theta ↦
    ∫ s in (0 : ℝ)..1, (fderiv ℝ (R p) ((s * theta) • w)) w
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  let W : Set (Q × E) := V ×ˢ univ
  let U : Set ((Q × E) × ℝ) := W ×ˢ univ
  have hW : IsOpen W := hV.prod isOpen_univ
  have hU : IsOpen U := hW.prod isOpen_univ
  let A : Q × E → E →L[ℝ] F := fun z ↦ fderiv ℝ (R z.1) z.2
  let L : Q × E → E →L[ℝ] F := fun z ↦
    (fderiv ℝ (fun z : Q × E ↦ R z.1 z.2) z).comp (ContinuousLinearMap.inr ℝ Q E)
  have hL : ContDiffOn ℝ ∞ L W :=
    (hR.fderiv_of_isOpen hW (by simp)).clm_comp contDiffOn_const
  have hslice : ∀ p ∈ V, ∀ w : E, HasFDerivAt (R p) (L (p, w)) w := by
    intro p hp w
    exact ((hR.contDiffAt (hW.mem_nhds ⟨hp, mem_univ w⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right p w)
  have hA : ContDiffOn ℝ ∞ A W :=
    hL.congr fun z hz ↦ (hslice z.1 hz.1 z.2).fderiv
  let f : ((Q × E) × ℝ) × ℝ → F := fun z ↦
    (A (z.1.1.1, (z.2 * z.1.2) • z.1.1.2)) z.1.1.2
  have hf : ContDiffOn ℝ ∞ f (U ×ˢ univ) := by
    let arguments (z : ((Q × E) × ℝ) × ℝ) : Q × E :=
      (z.1.1.1, (z.2 * z.1.2) • z.1.1.2)
    have hsmooth : ContDiffOn ℝ ∞ arguments (U ×ˢ univ) := by
      dsimp [arguments]
      fun_prop
    have hmaps : MapsTo arguments (U ×ˢ univ) W :=
      fun _ hz ↦ ⟨hz.1.1.1, mem_univ _⟩
    exact (hA.comp hsmooth hmaps).clm_apply (by fun_prop)
  have ht : ∀ p ∈ V, ∀ w : E, ∀ theta : ℝ,
      ContinuousOn (fun s ↦ (fderiv ℝ (R p) ((s * theta) • w)) w) (Icc 0 1) := by
    intro p hp w theta
    exact hf.continuousOn.comp
      ((continuous_const : Continuous (fun _ : ℝ ↦ ((p, w), theta))).prodMk
        continuous_id).continuousOn
      (fun s hs ↦ ⟨⟨⟨hp, mem_univ w⟩, mem_univ theta⟩, mem_univ s⟩)
  have hi : ∀ p ∈ V, ∀ w : E, ∀ theta : ℝ,
      IntervalIntegrable (fun s ↦ (fderiv ℝ (R p) ((s * theta) • w)) w) volume 0 1 := by
    intro p hp w theta
    exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (ht p hp w theta)
  have hH : ContDiffOn ℝ ∞ (fun z : (Q × E) × ℝ ↦ H z.1.1 z.1.2 z.2) U :=
    (SmoothFixedIntervalIntegral.smooth_fixed_interval_integral U (U ×ˢ univ)
      hU (hU.prod isOpen_univ) (fun z hz ↦ ⟨hz.1, mem_univ z.2⟩) f).2.1 hf
  have hscale : ∀ p ∈ V, ∀ w : E, ∀ theta : ℝ,
      theta • H p w theta = R p (theta • w) := by
    intro p hp w theta
    have hd : ∀ s : ℝ, HasDerivAt (fun s ↦ R p ((s * theta) • w))
        (theta • (fderiv ℝ (R p) ((s * theta) • w)) w) s := by
      intro s
      have hinner : HasDerivAt (fun s : ℝ ↦ (s * theta) • w) (theta • w) s := by
        simpa using ((hasDerivAt_id s).mul_const theta).smul_const w
      have hs := ((hslice p hp ((s * theta) • w)).differentiableAt.hasFDerivAt
        ).comp_hasDerivAt s hinner
      simpa only [Function.comp_def, map_smul] using hs
    have hcont : ContinuousOn (fun s ↦ R p ((s * theta) • w)) (Icc 0 1) :=
      fun s hs ↦ (hd s).continuousAt.continuousWithinAt
    have hint := ContinuousOn.intervalIntegrable_of_Icc (μ := volume)
      (by norm_num : (0 : ℝ) ≤ 1)
      ((ht p hp w theta).const_smul theta)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1) hcont (fun s hs ↦ hd s) hint
    simpa [H, intervalIntegral.integral_smul, hRzero p hp] using he
  have hc : ∀ c : F, (∫ s in (0 : ℝ)..1, c) = c := by
    intro c
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s • c) c s := by
      intro s
      simpa using (hasDerivAt_id s).smul_const c
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1) (by fun_prop : ContinuousOn (fun s : ℝ ↦ s • c) (Icc 0 1))
      (fun s hs ↦ hd s) (ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
        (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ ↦ c) (Icc 0 1)))
    simpa only [one_smul, zero_smul, sub_zero] using he
  have hzero : ∀ p ∈ V, ∀ w : E, H p w 0 = (fderiv ℝ (R p) 0) w := by
    intro p hp w
    simpa only [H, mul_zero, zero_smul] using hc ((fderiv ℝ (R p) 0) w)
  refine ⟨hi, hH, hscale, hzero, ?_, ?_, ?_⟩
  · intro p hp theta
    simp
  · intro p hp w theta htheta
    have h := congrArg (fun v : F ↦ theta⁻¹ • v) (hscale p hp w theta)
    simpa [smul_smul, htheta] using h
  · intro hjet p hp w
    change H p w 0 = 0
    rw [hzero p hp w, hjet p hp]
    rfl

end Hilbert16
