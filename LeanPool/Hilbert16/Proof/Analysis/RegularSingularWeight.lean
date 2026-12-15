/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.TwoSidedTaylorBound
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Endpoint weights for a scalar equation with a simple velocity zero

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, line 249,
the endpoint powers in the proof of `lem:melnikov`. DAG: `G06B_RegularSingularWeight`.
See also `coord/PROOF_ROUTE.md`, Section 2, item 3.

The manuscript states power comparisons for the Melnikov integrating factor. This
scalar lemma supplies the omitted bounded-remainder argument and proves the positive
limiting coefficient used by `G06B_EndpointWeights`. The velocity is signed, allowing
both outgoing and incoming endpoint coordinates. No saddle or connection data is
needed for this generic analytic statement.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- A positive scalar weight has a positive power-law coefficient and a linear log error.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, line 249,
expanded by the nine-step proof of DAG node `G06B_RegularSingularWeight`.

Here `α` is the actual derivative of the signed velocity, and `β = -k 0 / α`.
The functions `a` and `k` have the stated regularity on an open neighborhood `U` of
the closed interval. Their neighborhoods can always be intersected if initially
different. The weight `w` is only C¹ and positive on the open interval `(0,δ)`.
Its value at zero is unrestricted; it need not extend continuously there.
All limits are through positive reals, and all powers are real powers. No condition
`α > 0` or `β > 0`, or uniformity as these data vary, is asserted.

The four positive comparison constants can use the same radius `ε` as the log error
after shrinking the radius. Their order is recorded explicitly. These are actual
inequalities for the given `w` and `a`, rather than assumptions about unknown errors.

Proof, supplying the analytic step omitted by the manuscript:

1. Choose `0 < s < δ` with `[-s,s] ⊆ U`. The C² regularity of `a` makes `deriv a`
   C¹ by `ContDiffOn.deriv_of_isOpen`. Thus `a''` and `k'` are continuous on `U`
   by `ContDiffOn.continuousOn_deriv_of_isOpen`. The compact continuous-bound
   theorem gives nonnegative `A,B` bounding their absolute values on `[-s,s]`.
   Smoothness on the open domains supplies ordinary derivatives and continuity,
   including at zero for `a,k`, but only at positive interior points for `w`.

2. Apply the existing `two_sided_taylor_bound` to `a` on `U`, with radius `s`
   and bound `A`. Since `a 0 = 0`, it gives `|a r - α*r| ≤ A*r²` for `|r| ≤ s`.
   The real mean value theorem on `[0,r]` gives
   `|k r - k 0| ≤ B*r` for `0 < r ≤ s`; at zero this is immediate.

3. Set `ε₀ = min (s/2) (|α|/(4*(A+1))) > 0`. For `0 < r < ε₀` the reverse
   triangle inequality gives `|a r| ≥ |α|*r - A*r² ≥ |α|*r/2`.
   Hence `|r * a r| ≥ |α|*r²/2`. This uses `α ≠ 0` without choosing its sign,
   and the radius is valid even when `A = 0`.

4. Put `H r = log (w r) - β * log r`. Positivity permits the log chain rule;
   the ODE then gives `H' r = -k r / a r - β/r`. Since `k 0 + β*α = 0`,
   common-denominator algebra rewrites this as
   `(-r*(k r-k 0) - β*(a r-α*r)) / (r*a r)`.
   Steps 2 and 3 bound its absolute value by
   `M = 2*(B + |β|*A)/|α| ≥ 0` throughout `(0,ε₀)`.

5. For `0 < u < v < ε₀`, the real mean value theorem applied to `H` on `[u,v]`
   gives `|H v - H u| ≤ M*|v-u|`. Interchange the points for `v < u` and use
   equality for `u = v`. Thus `H` is Lipschitz on `(0,ε₀)` with constant `M`.
   There is no assertion about `H` or its derivative at zero in this step.

6. Apply `LipschitzOnWith.extend_real` to obtain a global real-valued extension
   `g` with the same constant. Put `ℓ = g 0`. For `0 < r < ε₀`, its Lipschitz
   inequality at `r,0` gives `|H r - ℓ| = |g r - g 0| ≤ M*r`.
   Continuity of `g`, and its equality with `H` on a right neighborhood of zero,
   give `H r → ℓ`. In particular this is a finite limit, not just boundedness.
   The totalized value `H 0` is not identified with `g 0`.

7. Define `L = exp ℓ > 0`, so `log L = ℓ`. For positive `r`, the formula
   `Real.rpow_def_of_pos` and `w r > 0` give `exp (H r) = w r / r^β`.
   Continuity of exp gives the second limit, with positive coefficient `L`.
   Step 6 gives the first limit and its error with `C = M` for every real `β`.

8. The right-hand derivative-slope limit of `a` at zero, using `a 0 = 0`, is
   `a r / r → α`. Absolute value and reciprocal continuity, since `|α| > 0`,
   give `r / |a r| → 1/|α|`. The displayed equality of reciprocal expressions
   holds for positive `r`; the sign of the velocity has not been discarded in
   the differential equation.

9. By the positive limits, on a sufficiently small positive interval
   `L/2 ≤ w r / r^β ≤ 3*L/2` and
   `1/(2*|α|) ≤ r/|a r| ≤ 3/(2*|α|)`.
   Multiplication by the positive `r^β` and division by `r` give the stated
   comparisons. Choose `ε > 0` smaller than both radii and `ε₀`, keeping `C = M`.
   All conclusions then hold with the same `ε < δ`.

For the exact model `a r = α*r`, `k r = -α*β`, `w r = c*r^β` with `c > 0`,
the log remainder is constant. If `k r = -α*β + d*r` instead, the solution
`w r = c*r^β*exp(-d*r/α)` has log error `-(d/α)*r`. Both models allow either
sign of `α`, zero or negative `β`, and arbitrary total extensions outside `(0,δ)`.
-/
theorem regularSingularWeight
    (a k w : ℝ → ℝ) (δ : ℝ) (U : Set ℝ)
    (hδ : 0 < δ) (hU : IsOpen U) (hδU : Icc 0 δ ⊆ U)
    (ha : ContDiffOn ℝ 2 a U) (hk : ContDiffOn ℝ 1 k U)
    (ha0 : a 0 = 0) (hα : deriv a 0 ≠ 0)
    (ha_ne : ∀ r ∈ Ioo 0 δ, a r ≠ 0)
    (hw : ContDiffOn ℝ 1 w (Ioo 0 δ))
    (hw_pos : ∀ r ∈ Ioo 0 δ, 0 < w r)
    (hode : ∀ r ∈ Ioo 0 δ, deriv w r = -(k r / a r) * w r) :
    let α : ℝ := deriv a 0
    let β : ℝ := -k 0 / α
    ∃ L ε C : ℝ, 0 < L ∧ 0 < ε ∧ ε < δ ∧ 0 ≤ C ∧
      Tendsto (fun r ↦ Real.log (w r) - β * Real.log r) (𝓝[>] 0) (𝓝 (Real.log L)) ∧
      Tendsto (fun r ↦ w r / r ^ β) (𝓝[>] 0) (𝓝 L) ∧
      (∀ r ∈ Ioo 0 ε, |Real.log (w r) - β * Real.log r - Real.log L| ≤ C * r) ∧
      Tendsto (fun r ↦ r / |a r|) (𝓝[>] 0) (𝓝 (1 / |α|)) ∧
      ∃ mW MW mA MA : ℝ, 0 < mW ∧ mW ≤ MW ∧ 0 < mA ∧ mA ≤ MA ∧
        ∀ r ∈ Ioo 0 ε,
          mW * r ^ β ≤ w r ∧ w r ≤ MW * r ^ β ∧
            mA / r ≤ |1 / a r| ∧ |1 / a r| ≤ MA / r := by
  let α := deriv a 0
  let β := -k 0 / α
  let H := fun r ↦ Real.log (w r) - β * Real.log r
  have hzero : (0 : ℝ) ∈ U := hδU ⟨le_rfl, hδ.le⟩
  have had (r : ℝ) (hr : r ∈ U) : HasDerivAt a (deriv a r) r :=
    ((ha.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hU.mem_nhds hr)).differentiableAt_one.hasDerivAt
  have hkd : HasDerivAt k (deriv k 0) 0 :=
    (hk.contDiffAt (hU.mem_nhds hzero)).differentiableAt_one.hasDerivAt
  obtain ⟨b, hb, hbU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
  let s := min (b / 2) (δ / 2)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsδ : s < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsU : Icc (-s) s ⊆ U := by
    intro r hr
    apply hbU
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hr).trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hda : ContDiffOn ℝ 1 (deriv a) U := ha.deriv_of_isOpen hU (by decide)
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hda.continuousOn_deriv_of_isOpen hU (by decide)).mono hsU)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨by linarith, hs.le⟩)
  have hTaylor (r : ℝ) (hr : |r| ≤ s) : |a r - α * r| ≤ A * r ^ 2 := by
    simpa only [ha0, sub_zero, α, mul_comm r (deriv a 0)] using
      (two_sided_taylor_bound a U s A hU hs.le hA0 ha hsU
        (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hA t ht) r hr).2
  have hslope : Tendsto (fun r ↦ a r / r) (𝓝[>] 0) (𝓝 α) := by
    simpa [ha0, div_eq_mul_inv, mul_comm] using (had 0 hzero).tendsto_slope_zero_right
  have hkslope : Tendsto (fun r ↦ (k r - k 0) / r) (𝓝[>] 0) (𝓝 (deriv k 0)) := by
    simpa [div_eq_mul_inv, mul_comm] using hkd.tendsto_slope_zero_right
  let B := |deriv k 0| + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hαpos : 0 < |α| := abs_pos.mpr hα
  -- Slope limits choose a common radius for the two linear endpoint estimates.
  have hevent : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ∈ Ioo 0 s ∧ |α| / 2 ≤ |a r / r| ∧ |(k r - k 0) / r| ≤ B := by
    filter_upwards [Ioo_mem_nhdsGT hs,
      hslope.abs.eventually (lt_mem_nhds (show |α| / 2 < |α| by linarith)),
      hkslope.abs.eventually (gt_mem_nhds (show |deriv k 0| < B by dsimp [B]; linarith))]
      with r hr hlow hup
    exact ⟨hr, hlow.le, hup.le⟩
  obtain ⟨e, he, hesub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  have heδ (r : ℝ) (hr : r ∈ Ioo 0 e) : r ∈ Ioo 0 δ :=
    ⟨hr.1, ((hesub hr).1.2).trans hsδ⟩
  have hbounda (r : ℝ) (hr : r ∈ Ioo 0 e) : |α| / 2 * r ≤ |a r| := by
    have h := (hesub hr).2.1
    rw [abs_div, abs_of_pos hr.1] at h
    exact (le_div_iff₀ hr.1).mp h
  have hboundk (r : ℝ) (hr : r ∈ Ioo 0 e) : |k r - k 0| ≤ B * r := by
    have h := (hesub hr).2.2
    rw [abs_div, abs_of_pos hr.1] at h
    exact (div_le_iff₀ hr.1).mp h
  have hHd (r : ℝ) (hr : r ∈ Ioo 0 e) :
      HasDerivAt H (-(k r / a r) - β / r) r := by
    have hdw := (hw.contDiffAt (isOpen_Ioo.mem_nhds (heδ r hr))).differentiableAt_one.hasDerivAt
    have hd := (hdw.log (ne_of_gt (hw_pos r (heδ r hr)))).sub
      ((Real.hasDerivAt_log (ne_of_gt hr.1)).const_mul β)
    convert hd using 1
    rw [hode r (heδ r hr)]
    field_simp [ne_of_gt (hw_pos r (heδ r hr))]
  let M := 2 * (B + |β| * A) / |α|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  -- Cancel the singular terms before applying the quadratic Taylor bound.
  have hHbound (r : ℝ) (hr : r ∈ Ioo 0 e) : |-(k r / a r) - β / r| ≤ M := by
    have har := ha_ne r (heδ r hr)
    have hrn := ne_of_gt hr.1
    have hcancel : -(k r / a r) - β / r =
        (-r * (k r - k 0) - β * (a r - α * r)) / (r * a r) := by
      dsimp [β]
      field_simp [show α ≠ 0 from hα]
      ring
    rw [hcancel, abs_div]
    have hnum : |-r * (k r - k 0) - β * (a r - α * r)| ≤
        (B + |β| * A) * r ^ 2 := calc
      _ ≤ |-r * (k r - k 0)| + |β * (a r - α * r)| := abs_sub _ _
      _ = r * |k r - k 0| + |β| * |a r - α * r| := by
        rw [abs_mul, abs_neg, abs_of_pos hr.1, abs_mul]
      _ ≤ r * (B * r) + |β| * (A * r ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hboundk r hr) hr.1.le)
          (mul_le_mul_of_nonneg_left
            (hTaylor r (by rw [abs_of_pos hr.1]; exact (hesub hr).1.2.le)) (abs_nonneg _))
      _ = _ := by ring
    have hden : |α| / 2 * r ^ 2 ≤ |r * a r| := by
      rw [abs_mul, abs_of_pos hr.1]
      nlinarith [mul_le_mul_of_nonneg_left (hbounda r hr) hr.1.le]
    apply (div_le_iff₀ (abs_pos.mpr (mul_ne_zero hrn har))).mpr
    calc
      _ ≤ (B + |β| * A) * r ^ 2 := hnum
      _ = M * (|α| / 2 * r ^ 2) := by dsimp [M]; field_simp
      _ ≤ M * |r * a r| := mul_le_mul_of_nonneg_left hden hM
  have hLip : LipschitzOnWith ⟨M, hM⟩ H (Ioo 0 e) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have h := (convex_Ioo (0 : ℝ) e).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hHd r hr).hasDerivWithinAt)
      (fun r hr ↦ show ‖-(k r / a r) - β / r‖ ≤ M by
        simpa only [Real.norm_eq_abs] using hHbound r hr) hy hx
    change |H x - H y| ≤ M * |x - y|
    simpa only [Real.norm_eq_abs] using h
  -- Extend only the logarithmic remainder; no value of w at zero is used.
  obtain ⟨g, hg, hgeq⟩ := hLip.extend_real
  have hHlim : Tendsto H (𝓝[>] 0) (𝓝 (g 0)) := by
    apply (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsGT he] with r hr
    exact (hgeq hr).symm
  have herror (r : ℝ) (hr : r ∈ Ioo 0 e) : |H r - g 0| ≤ M * r := by
    have h := hg.dist_le_mul r 0
    change dist (g r) (g 0) ≤ M * dist r 0 at h
    simpa only [← hgeq hr, Real.dist_eq, sub_zero, abs_of_pos hr.1] using h
  let L := Real.exp (g 0)
  have hL : 0 < L := Real.exp_pos _
  have hQ : Tendsto (fun r ↦ w r / r ^ β) (𝓝[>] 0) (𝓝 L) := by
    apply ((Real.continuous_exp.tendsto (g 0)).comp hHlim).congr'
    filter_upwards [Ioo_mem_nhdsGT he] with r hr
    dsimp only [H, Function.comp_apply]
    rw [Real.exp_sub, Real.exp_log (hw_pos r (heδ r hr)), Real.rpow_def_of_pos hr.1,
      mul_comm β (Real.log r)]
  have hV : Tendsto (fun r ↦ r / |a r|) (𝓝[>] 0) (𝓝 (1 / |α|)) := by
    have h := hslope.abs.inv₀ (ne_of_gt hαpos)
    rw [← one_div] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [abs_div, abs_of_pos hr, inv_div]
  have hcmp : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      L / 2 ≤ w r / r ^ β ∧ w r / r ^ β ≤ 2 * L ∧
      (1 / |α|) / 2 ≤ r / |a r| ∧ r / |a r| ≤ 2 * (1 / |α|) := by
    have hvpos : 0 < 1 / |α| := one_div_pos.mpr hαpos
    filter_upwards [hQ.eventually (lt_mem_nhds (show L / 2 < L by linarith)),
      hQ.eventually (gt_mem_nhds (show L < 2 * L by linarith)),
      hV.eventually (lt_mem_nhds (show (1 / |α|) / 2 < 1 / |α| by linarith)),
      hV.eventually (gt_mem_nhds (show 1 / |α| < 2 * (1 / |α|) by linarith))]
      with r h1 h2 h3 h4
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  obtain ⟨q, hq, hqsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hcmp
  let ε := min e (min q (δ / 2))
  have hε : 0 < ε := lt_min he (lt_min hq (by positivity))
  have hεe (r : ℝ) (hr : r ∈ Ioo 0 ε) : r ∈ Ioo 0 e :=
    ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hεq (r : ℝ) (hr : r ∈ Ioo 0 ε) : r ∈ Ioo 0 q :=
    ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  refine ⟨L, ε, M, hL, hε, ?_, hM, ?_, hQ, ?_, hV,
    L / 2, 2 * L, (1 / |α|) / 2, 2 * (1 / |α|), by positivity, by linarith,
    by positivity, ?_, ?_⟩
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  · simpa only [L, Real.log_exp] using hHlim
  · intro r hr
    simpa only [L, Real.log_exp] using herror r (hεe r hr)
  · have : 0 < 1 / |α| := one_div_pos.mpr hαpos
    linarith
  · intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hqsub (hεq r hr)
    have hp : 0 < r ^ β := Real.rpow_pos_of_pos hr.1 β
    refine ⟨(le_div_iff₀ hp).mp h1, (div_le_iff₀ hp).mp h2, ?_, ?_⟩
    all_goals
      have hid : |1 / a r| = (r / |a r|) / r := by
        rw [abs_div, abs_one]
        field_simp [ne_of_gt hr.1]
      rw [hid]
    · exact div_le_div_of_nonneg_right h3 hr.1.le
    · exact div_le_div_of_nonneg_right h4 hr.1.le

end Hilbert16
