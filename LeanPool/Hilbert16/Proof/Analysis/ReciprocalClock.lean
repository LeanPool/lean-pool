/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.Hilbert16.Proof.Analysis.C1EndpointSpeedBound
public import LeanPool.Hilbert16.Proof.Analysis.ReciprocalIntegralDivergence

/-!
# The reciprocal clock of an endpoint-vanishing positive speed

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213,
where regular oriented boundary edges are asserted to be complete connections.
DAG node: `G03_ReciprocalClock`.

The integral clock is based at exactly `1/2`. Its properties are asserted on the open
unit interval, and both infinite endpoint times follow from the C¹ neighborhood
hypothesis. The integral is an actual oriented Lebesgue interval integral. Its total
definition imposes no integrability or regularity requirement outside `(0,1)`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- The reciprocal integral of a positive C¹ speed vanishing at both endpoints
maps the open unit interval increasingly onto all real times.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 209–213;
DAG node `G03_ReciprocalClock`. This supplies the separation-of-variables argument
omitted in the source's assertion that its regular edges are complete connections.

Proof, following the six steps of the DAG:

1. Apply `G03_C1EndpointSpeedBound` to a on U. For completeness, continuity of the
   ordinary derivative on U bounds `|a'|` on `[0,1]` by some `M > 0`. The mean
   value theorem on `[0,r]` and `[r,1]`, together with `a(0)=a(1)=0`, gives
   `|a(r)| ≤ M*r` and `|a(r)| ≤ M*(1-r)`. Thus on `J=(0,1)` the given positivity
   yields `0 < a(r) ≤ M*r` and `a(r) ≤ M*(1-r)`. Neither endpoint derivative
   needs to be nonzero.

2. Set `f(u)=(a(u))⁻¹`. Continuity of a and its positivity on J imply continuity
   of f there. The closed interval between `1/2` and any r in J lies in J.
   Use `M_G09D_ContinuousIntervalIntegrable` on that interval, with symmetry
   if r is below `1/2`, to obtain interval integrability from `1/2` to r.
   Since J is open, `M_G14B1_LocalStrongMeasurability` gives strong measurability
   at the neighborhood filter of r, and continuity on J gives continuity at r.
   These are separate premises; no global measurable extension is assumed.

3. For the actual primitive T in the conclusion, apply
   `M_G14_IntegralPrimitiveDerivative` using the three premises from step 2.
   This gives `HasDerivAt T (f(r)) r` for every r in J, including `r=1/2`.
   The derivatives imply continuity on J. The same-endpoint integral is zero,
   so `T(1/2)=0`, while the derivative at that point is still positive.

4. The interval J is convex and open. The derivative from step 3 satisfies
   `deriv T r = f(r) > 0` on J. Apply `M_C04_StrictMonoOfDerivPos` with this
   positivity and continuity to obtain `StrictMonoOn T J`.

5. Apply `G03_ReciprocalIntegralDivergence` with M from step 1 and continuity
   and positivity of a on J. Explicitly, on `[r,1/2]` for `0<r<1/2`, one has
   `1/a(u) ≥ (1/M)/u`. Interval integral comparison and orientation reversal
   give `-T(r) ≥ log((1/2)/r)/M`. On `[1/2,r]` for `1/2<r<1`, the inequality
   `1/a(u) ≥ (1/M)/(1-u)` gives `T(r) ≥ log((1/2)/(1-r))/M`, using the change
   of variable `v=1-u`. Every comparison interval stays strictly inside J.
   The logarithm tends to negative infinity at zero through positive values.
   The first comparison therefore gives `T → -∞` as r tends to 0 within J,
   and the second gives `T → +∞` as r tends to 1 within J. These are limits
   of finite interval integrals, with no integral taken across a zero endpoint.

6. For any real t, the two endpoint limits supply
   `0 < r_minus < 1/2 < r_plus < 1` with `T(r_minus) < t < T(r_plus)`.
   Each endpoint filter is nontrivial, so these choices are possible.
   Restrict continuity to `[r_minus,r_plus]` and use
   `M_G01H_ContinuousIntervalSurj` to obtain r in that interval with `T(r)=t`.
   Thus `SurjOn T J univ`, equivalently `T '' J = univ`. Strict monotonicity
   makes each preimage unique. Together with steps 3–5 this proves all clauses.

Higher-order or flat endpoint zeros are permitted. The derivative is the ordinary
Mathlib derivative at each interior point; no derivative, continuity, or
integrability conclusion is made at either endpoint or outside J.
-/
theorem reciprocalClock (a : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hU_domain : Icc (0 : ℝ) 1 ⊆ U) (ha : ContDiffOn ℝ 1 a U)
    (ha_zero : a 0 = 0) (ha_one : a 1 = 0)
    (ha_positive : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < a r) :
    let T : ℝ → ℝ := fun r ↦ ∫ u in (1 / 2 : ℝ)..r, (a u)⁻¹
    ContinuousOn T (Ioo 0 1) ∧ StrictMonoOn T (Ioo 0 1) ∧ T (1 / 2) = 0 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt T (a r)⁻¹ r) ∧
      SurjOn T (Ioo 0 1) univ ∧
      Tendsto T (𝓝[Ioo (0 : ℝ) 1] 0) atBot ∧
      Tendsto T (𝓝[Ioo (0 : ℝ) 1] 1) atTop := by
  let T : ℝ → ℝ := fun r ↦ ∫ u in (1 / 2 : ℝ)..r, (a u)⁻¹
  change ContinuousOn T (Ioo 0 1) ∧ StrictMonoOn T (Ioo 0 1) ∧ T (1 / 2) = 0 ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt T (a r)⁻¹ r) ∧
    SurjOn T (Ioo 0 1) univ ∧
    Tendsto T (𝓝[Ioo (0 : ℝ) 1] 0) atBot ∧
    Tendsto T (𝓝[Ioo (0 : ℝ) 1] 1) atTop
  have hac : ContinuousOn a (Ioo (0 : ℝ) 1) :=
    ha.continuousOn.mono (fun _ hr ↦ hU_domain ⟨hr.1.le, hr.2.le⟩)
  have hf : ContinuousOn (fun u ↦ (a u)⁻¹) (Ioo (0 : ℝ) 1) :=
    hac.inv₀ (fun r hr ↦ (ha_positive r hr).ne')
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt T (a r)⁻¹ r := by
    intro r hr
    have hint : IntervalIntegrable (fun u ↦ (a u)⁻¹) MeasureTheory.volume (1 / 2) r := by
      by_cases hle : (1 / 2 : ℝ) ≤ r
      · exact ContinuousOn.intervalIntegrable_of_Icc hle (hf.mono (by
          intro u hu
          exact ⟨lt_of_lt_of_le (by norm_num) hu.1, hu.2.trans_lt hr.2⟩))
      · have hle' : r ≤ (1 / 2 : ℝ) := (lt_of_not_ge hle).le
        exact (ContinuousOn.intervalIntegrable_of_Icc hle' (hf.mono (by
          intro u hu
          exact ⟨hr.1.trans_le hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩))).symm
    exact intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hf r hr)
      (hf.continuousAt (isOpen_Ioo.mem_nhds hr))
  have hcont : ContinuousOn T (Ioo (0 : ℝ) 1) :=
    fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn T (Ioo (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (0 : ℝ) 1) hcont
    intro r hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := interior_subset hr
    rw [(hderiv r hr').deriv]
    exact inv_pos.mpr (ha_positive r hr')
  obtain ⟨M, hM, hbound⟩ := c1EndpointSpeedBound a U hU hU_domain ha ha_zero ha_one
  have hleft : ∀ r ∈ Ioo (0 : ℝ) 1, a r ≤ M * r := by
    intro r hr
    exact (le_abs_self (a r)).trans (hbound r ⟨hr.1.le, hr.2.le⟩).1
  have hright : ∀ r ∈ Ioo (0 : ℝ) 1, a r ≤ M * (1 - r) := by
    intro r hr
    exact (le_abs_self (a r)).trans (hbound r ⟨hr.1.le, hr.2.le⟩).2
  obtain ⟨_, _, hbot, htop⟩ :=
    reciprocalIntegralDivergence a M hac hM ha_positive hleft hright
  change Tendsto T (𝓝[Ioo (0 : ℝ) 1] 0) atBot at hbot
  change Tendsto T (𝓝[Ioo (0 : ℝ) 1] 1) atTop at htop
  have hsurj : SurjOn T (Ioo (0 : ℝ) 1) univ := by
    have : NeBot (𝓝[Ioo (0 : ℝ) 1] 0) := left_nhdsWithin_Ioo_neBot (by norm_num)
    have : NeBot (𝓝[Ioo (0 : ℝ) 1] 1) := right_nhdsWithin_Ioo_neBot (by norm_num)
    have hmem₀ : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] 0, r ∈ Ioo (0 : ℝ) 1 :=
      self_mem_nhdsWithin
    have hmem₁ : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] 1, r ∈ Ioo (0 : ℝ) 1 :=
      self_mem_nhdsWithin
    have hnear₀ : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] 0, r < (1 / 2 : ℝ) :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
        nhdsWithin_le_nhds
    have hnear₁ : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] 1, (1 / 2 : ℝ) < r :=
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds
    intro t _
    obtain ⟨r₀, hr₀, hsmall, ht₀⟩ :=
      (hmem₀.and (hnear₀.and (hbot.eventually_lt_atBot t))).exists
    obtain ⟨r₁, hr₁, hlarge, ht₁⟩ :=
      (hmem₁.and (hnear₁.and (htop.eventually_gt_atTop t))).exists
    have hr01 : r₀ ≤ r₁ := (hsmall.trans hlarge).le
    have hsub : Icc r₀ r₁ ⊆ Ioo (0 : ℝ) 1 := by
      intro r hr
      exact ⟨hr₀.1.trans_le hr.1, hr.2.trans_lt hr₁.2⟩
    obtain ⟨r, hr, hrt⟩ := (hcont.mono hsub).surjOn_Icc
      (left_mem_Icc.mpr hr01) (right_mem_Icc.mpr hr01) ⟨ht₀.le, ht₁.le⟩
    exact ⟨r, hsub hr, hrt⟩
  exact ⟨hcont, hmono, by simp [T], hderiv, hsurj, hbot, htop⟩

end Hilbert16
