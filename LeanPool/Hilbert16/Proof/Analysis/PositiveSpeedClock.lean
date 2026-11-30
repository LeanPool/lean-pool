/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The normalized inverse clock of a given positive-speed trajectory

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213,
and §2.3, lines 243–249; DAG node `G06B_PositiveSpeedClock`.

This is the scalar calculus step converting the supplied complete orbit time to its
regular arc coordinate. The clock is the actual reciprocal-speed primitive based at
`θ 0`. Its regularity is asserted only inside the open unit interval. The hypotheses
require no extension of the speed to the endpoints.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16

/-- A complete scalar trajectory with positive smooth speed has its normalized
reciprocal integral as a smooth, strictly increasing inverse clock.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213,
and §2.3, lines 243–249; DAG node `G06B_PositiveSpeedClock`.
The following proof expands the scalar-coordinate calculation omitted in the source.

The trajectory `θ` is given, with range exactly `(0,1)`. The let-bound `τ` uses the
oriented interval integral with respect to real Lebesgue volume, and is normalized
at `θ 0`, which need not be `1/2`. Its total expression makes no regularity assertion
outside `(0,1)`. Smoothness means all finite orders, rather than analyticity.

Proof (to be formalized, following the ten steps of the DAG):

1. Put J=(0,1) and s0=theta(0). The range equality gives theta(t) in J for every real t, hence s0
   in J and a(theta(t))>0. The supplied HasDerivAt hypothesis gives differentiability, continuity
   and deriv theta t=a(theta(t)) everywhere. Apply M_C04_StrictMonoOfDerivPos on the convex set
   univ, whose interior is univ, to obtain StrictMono theta. Elementary: the restriction of
   continuity to univ and StrictMonoOn on univ are the corresponding global properties. This uses
   the original theta throughout.

2. Let b(u)=(a(u))^(-1) as a total real function. For u in J, positivity gives a(u) nonzero and
   b(u)>0. Smooth reciprocal composition (ContDiffOn.inv) gives b smooth on J; consequently b is
   continuous on J. Because J is open, this is ordinary continuity at each of its points. No
   property of a or b outside J follows or is needed. Define tau(s) to be the actual oriented
   interval integral of b from s0 to s, with respect to real Lebesgue volume. This is a total
   expression even where it is not an integral of an integrable function; all subsequent
   regularity and inverse claims are restricted to J.

3. Fix s in J. The closed segment [min(s0,s),max(s0,s)] is contained in J, since both endpoints
   lie strictly between 0 and 1. Restrict the continuity of b to that segment and apply
   M_G09D_ContinuousIntervalIntegrable with the endpoints in increasing order. If s<s0, symmetry
   of IntervalIntegrable reverses the endpoints, so in both orders b is IntervalIntegrable from s0
   to s. The same argument includes s=s0. Apply M_G14B1_LocalStrongMeasurability to the open set J
   and ContinuousOn b J to obtain StronglyMeasurableAtFilter b (nhds s) volume. Ordinary
   ContinuousAt b s was supplied in step 2. Elementary: segment containment, restriction and
   interval-integrability symmetry do not require any global measurability assumption.

4. Apply M_G14_IntegralPrimitiveDerivative with integrand b, lower endpoint s0 and upper endpoint
   s, using all three premises from step 3. This gives HasDerivAt tau (b(s)) s for every s in J,
   hence deriv tau s=b(s), DifferentiableOn tau J and ContinuousOn tau J. Elementary: the integral
   over equal endpoints is zero, so tau(s0)=0 exactly. At s0 the derivative is b(s0)>0; the zero
   value of the integral does not make this derivative zero.

5. For each natural n, smoothness of b gives ContDiffOn Real n b J. The derivative identity from
   step 4 and pointwise congruence transfer this to deriv tau on J.
   M_G09E_ScalarContDiffSuccessor, applied to the open set J and the differentiability from step
   4, gives ContDiffOn Real (n+1) tau J. Order zero follows from continuity, so
   M_G09D_ContDiffAllOrders gives ContDiffOn Real infinity tau J. These are finite orders on the
   same J; the analytic order omega is not used. Finally J is convex, its interior is itself, and
   deriv tau s=b(s)>0 on J. Apply M_C04_StrictMonoOfDerivPos with the established continuity to
   obtain StrictMonoOn tau J.

6. Induct on natural n to prove ContDiffOn Real n theta univ. The base case is the continuity from
   step 1. If the claim holds at n, restrict smooth a on J to order n and compose it with theta
   using MapsTo theta univ J, supplied by the range equality. The elementary smooth-composition
   rule gives a composed with theta of class Cn on univ. Since deriv theta t=a(theta(t))
   everywhere, deriv theta is Cn there. The differentiability from the given HasDerivAt hypothesis
   and M_G09E_ScalarContDiffSuccessor on the open set univ now give order n+1. Apply
   M_G09D_ContDiffAllOrders and the equivalence between ContDiffOn on univ and ContDiff to obtain
   global smoothness of theta. The domain stays univ at every induction order; no inverse
   differentiability or parameter-dependent ODE theorem is assumed.

7. At each t, theta(t) lies in J. Apply C08_ScalarChainRule to the supplied derivative of theta
   and the derivative of tau from step 4. The derivative of tau composed with theta is
   b(theta(t))*a(theta(t))=1, since a(theta(t)) is nonzero. Elementary subtraction of the
   derivative of t shows that h(t)=tau(theta(t))-t is differentiable with derivative zero
   everywhere. Apply M_G11A_ConstOnOpenOfDerivZero on univ, which is open and preconnected, to
   compare h(t) with h(0). Step 4 gives h(0)=tau(s0)=0. Therefore tau(theta(t))=t for every real
   t, with no free additive constant.

8. For s in J, the original range equality supplies t with theta(t)=s. Substituting into step 7
   gives tau(s)=t and therefore theta(tau(s))=s. For every real t, theta(t) belongs to J and has
   tau-image t by step 7. Thus tau image J=univ. Both identities concern only values of tau on J.
   There is no chosen inverse function and no new orbit parametrization.

9. Fix epsilon>0 and put delta=min(epsilon/2,1/2). Then 0<delta<1 and delta<epsilon. Surjectivity
   onto J supplies t_minus with theta(t_minus)=delta. For all t<=t_minus, monotonicity and the
   range bounds give 0<theta(t)<=delta<epsilon. This is theta tending to 0 at atBot. Similarly,
   1-delta belongs to J; choose t_plus with theta(t_plus)=1-delta. For t>=t_plus,
   1-delta<=theta(t)<1, so |theta(t)-1|<=delta<epsilon. This is theta tending to 1 at atTop. These
   epsilon/threshold inequalities directly verify the two filter limits and require no endpoint
   extension of a.

10. Fix any real B and set sB=theta(B), so 0<sB<1 and tau(sB)=B. If 0<s<sB then s and sB lie in J
   and StrictMonoOn tau J yields tau(s)<B. The interval (0,sB) is a neighborhood of 0 within
   (0,infinity), proving Tendsto tau (nhdsWithin 0 (Ioi 0)) atBot. Likewise sB<s<1 implies
   tau(s)>B; the interval (sB,1) is a neighborhood of 1 within (-infinity,1), proving Tendsto tau
   (nhdsWithin 1 (Iio 1)) atTop. Thus the exact one-sided filters in the parent conclusion are
   satisfied. These neighborhoods already lie inside J, so arbitrary off-J values are immaterial.
   Together with steps 1 and 4-9 this proves every clause of the unchanged statement.
-/
theorem positiveSpeedClock (a θ : ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a (Ioo (0 : ℝ) 1))
    (ha_positive : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < a s)
    (hθ_range : range θ = Ioo (0 : ℝ) 1)
    (hθ_deriv : ∀ t, HasDerivAt θ (a (θ t)) t) :
    let τ : ℝ → ℝ := fun s ↦ ∫ u in θ 0..s, (a u)⁻¹
    ContDiff ℝ ∞ θ ∧ ContDiffOn ℝ ∞ τ (Ioo 0 1) ∧
      StrictMono θ ∧ StrictMonoOn τ (Ioo 0 1) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt τ (a s)⁻¹ s) ∧
      (∀ t, τ (θ t) = t) ∧
      (∀ s ∈ Ioo 0 1, θ (τ s) = s) ∧
      τ '' Ioo 0 1 = univ ∧
      Tendsto θ atBot (𝓝 0) ∧ Tendsto θ atTop (𝓝 1) ∧
      Tendsto τ (𝓝[>] 0) atBot ∧ Tendsto τ (𝓝[<] 1) atTop := by
  let τ : ℝ → ℝ := fun s ↦ ∫ u in θ 0..s, (a u)⁻¹
  have hθmem (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 := by
    rw [← hθ_range]
    exact mem_range_self t
  have hθdiff : Differentiable ℝ θ := fun t ↦ (hθ_deriv t).differentiableAt
  have hθmono : StrictMono θ := by
    apply strictMonoOn_univ.mp
    apply strictMonoOn_of_deriv_pos convex_univ hθdiff.continuous.continuousOn
    intro t _
    rw [(hθ_deriv t).deriv]
    exact ha_positive _ (hθmem t)
  have hb : ContDiffOn ℝ ∞ (fun s ↦ (a s)⁻¹) (Ioo (0 : ℝ) 1) :=
    ha.inv (fun s hs ↦ ne_of_gt (ha_positive s hs))
  have hτderiv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt τ (a s)⁻¹ s := by
    have hint : IntervalIntegrable (fun u ↦ (a u)⁻¹) MeasureTheory.volume (θ 0) s := by
      rcases le_total (θ 0) s with hle | hle
      · apply ContinuousOn.intervalIntegrable_of_Icc hle
        exact hb.continuousOn.mono fun u hu ↦
          ⟨(hθmem 0).1.trans_le hu.1, hu.2.trans_lt hs.2⟩
      · apply IntervalIntegrable.symm
        apply ContinuousOn.intervalIntegrable_of_Icc hle
        exact hb.continuousOn.mono fun u hu ↦
          ⟨hs.1.trans_le hu.1, hu.2.trans_lt (hθmem 0).2⟩
    exact intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hb.continuousOn s hs)
      (hb.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hs))
  have hτdiff : DifferentiableOn ℝ τ (Ioo (0 : ℝ) 1) :=
    fun s hs ↦ (hτderiv s hs).differentiableAt.differentiableWithinAt
  have hτsmooth : ContDiffOn ℝ ∞ τ (Ioo (0 : ℝ) 1) := by
    apply contDiffOn_infty.mpr
    intro n
    cases n with
    | zero => exact contDiffOn_zero.mpr hτdiff.continuousOn
    | succ n =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨hτdiff, by simp, ?_⟩
      exact (contDiffOn_infty.mp hb n).congr fun s hs ↦ (hτderiv s hs).deriv
  have hτmono : StrictMonoOn τ (Ioo (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hτdiff.continuousOn
    intro s hs
    have hsJ : s ∈ Ioo (0 : ℝ) 1 := interior_subset hs
    rw [(hτderiv s hsJ).deriv]
    exact inv_pos.mpr (ha_positive s hsJ)
  have hθsmooth : ContDiff ℝ ∞ θ := by
    rw [← contDiffOn_univ, contDiffOn_infty]
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr hθdiff.continuous.continuousOn
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_univ]
      refine ⟨hθdiff.differentiableOn, by simp, ?_⟩
      exact ((contDiffOn_infty.mp ha n).comp ih (fun t _ ↦ hθmem t)).congr
        fun t _ ↦ (hθ_deriv t).deriv
  have hτzero : τ (θ 0) = 0 := by simp [τ]
  have hleft (t : ℝ) : τ (θ t) = t := by
    have hzero (u : ℝ) : HasDerivAt (fun v ↦ τ (θ v) - v) 0 u := by
      have hc : HasDerivAt (fun v ↦ τ (θ v)) 1 u := by
        simpa only [Function.comp_def,
          inv_mul_cancel₀ (ne_of_gt (ha_positive _ (hθmem u)))] using
          (hτderiv (θ u) (hθmem u)).comp u (hθ_deriv u)
      simpa only [sub_self, id_eq] using hc.fun_sub (hasDerivAt_id u)
    have heq := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun u _ ↦ (hzero u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ (hzero u).deriv) (mem_univ t) (mem_univ 0)
    have hsub : τ (θ t) - t = 0 := by simpa only [hτzero, sub_zero] using heq
    exact sub_eq_zero.mp hsub
  have hright (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : θ (τ s) = s := by
    rw [← hθ_range] at hs
    obtain ⟨t, rfl⟩ := hs
    rw [hleft]
  have hτrange : τ '' Ioo (0 : ℝ) 1 = univ := by
    apply eq_univ_of_forall
    intro t
    exact ⟨θ t, hθmem t, hleft t⟩
  have hθbot : Tendsto θ atBot (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      exact Eventually.of_forall fun t ↦ hl.trans (hθmem t).1
    · intro u hu
      obtain ⟨r, hr0, hru⟩ := exists_between (lt_min hu zero_lt_one)
      obtain ⟨t, ht⟩ := hθ_range ▸
        (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr0, hru.trans_le (min_le_right _ _)⟩)
      filter_upwards [eventually_le_atBot t] with v hv
      exact (hθmono.monotone hv).trans_lt (ht ▸ hru.trans_le (min_le_left _ _))
  have hθtop : Tendsto θ atTop (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      obtain ⟨r, hlr, hr1⟩ := exists_between (max_lt hl zero_lt_one)
      obtain ⟨t, ht⟩ := hθ_range ▸
        (show r ∈ Ioo (0 : ℝ) 1 from ⟨(le_max_right _ _).trans_lt hlr, hr1⟩)
      filter_upwards [eventually_ge_atTop t] with v hv
      exact (ht ▸ (le_max_left _ _).trans_lt hlr).trans_le (hθmono.monotone hv)
    · intro u hu
      exact Eventually.of_forall fun t ↦ (hθmem t).2.trans hu
  have hτbot : Tendsto τ (𝓝[>] 0) atBot := by
    apply tendsto_atBot.mpr
    intro B
    filter_upwards [Ioo_mem_nhdsGT (hθmem B).1] with s hs
    have hsJ : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hθmem B).2⟩
    exact (hτmono hsJ (hθmem B) hs.2).le.trans_eq (hleft B)
  have hτtop : Tendsto τ (𝓝[<] 1) atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [Ioo_mem_nhdsLT (hθmem B).2] with s hs
    have hsJ : s ∈ Ioo (0 : ℝ) 1 := ⟨(hθmem B).1.trans hs.1, hs.2⟩
    exact (hleft B) ▸ (hτmono (hθmem B) hsJ hs.1).le
  exact ⟨hθsmooth, hτsmooth, hθmono, hτmono, hτderiv, hleft, hright, hτrange,
    hθbot, hθtop, hτbot, hτtop⟩

end Hilbert16
