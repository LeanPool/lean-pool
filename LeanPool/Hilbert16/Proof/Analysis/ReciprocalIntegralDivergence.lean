/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Divergence of the reciprocal clock at vanishing-speed endpoints

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2,
lines 209–213, where the regular oriented boundary edges are asserted to be
complete connections. DAG node: `G03_ReciprocalIntegralDivergence`.

This supplies the logarithmic comparison behind infinite endpoint time. The
clock is the actual oriented Lebesgue integral from `1/2`; all comparisons
take place on compact subintervals of `(0,1)`. Neither endpoint values nor
endpoint integrability of the speed are assumed.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Hilbert16

/-- A continuous positive speed bounded above by a linear function of the
distance to either endpoint has an integral clock tending to negative infinity
at zero and positive infinity at one, with the displayed logarithmic bounds.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2,
lines 209–213; DAG node `G03_ReciprocalIntegralDivergence`. This expands the
endpoint-time argument omitted in the source's assertion of complete edges.

Proof, following the seven steps of the DAG:

1. Put `h=1/2`, `f(u)=1/a(u)`, `k0(u)=(1/M)*(1/u)` and
   `k1(u)=(1/M)*(1/(1-u))`. Positivity of a, u and 1-u on J=(0,1)
   gives continuity of these functions there. On each `[b,c]` with
   `0<b≤c<1`, apply `M_G09D_ContinuousIntervalIntegrable` to their
   restrictions, and also to `1/u` and `1/(1-u)` as needed. The first
   conjunct of `IntervalIntegrable` gives integrability on `(b,c]`.
   No global measurable extension or integral touching an endpoint is used.

2. For integrable F,G from step 1, an inequality F≤G on `[b,c]` restricts
   to the measurable set `(b,c]`. Apply `G07_SetIntegralMono` with both
   integrability proofs, then `M_G07_IntervalIntegralOfLe` twice, using
   b≤c. This gives the corresponding ordered interval-integral comparison.

3. Fix `0<r<h`. For u in `[r,h]`, the bound `0<a(u)≤M*u` implies
   `k0(u)≤f(u)`. Step 2 compares their integrals. Pull out `1/M` with
   `M_G09A4_IntervalIntegralConstMul`; `M_G03_PositiveReciprocalIntegral`
   evaluates the remaining integral as `log(h/r)`. Thus
   `(1/M)*log(h/r)≤integral_r^h f`. Swapping the endpoints negates the
   oriented integral: this follows by reversing the subtraction in its
   definition as two set integrals. Hence `integral_r^h f=-T(r)`.

4. Fix `h<r<1`. On `[h,r]`, `0<a(u)≤M*(1-u)` gives `k1(u)≤f(u)`.
   Use step 2 and pull out `1/M` as above. Apply
   `M_G03_IntervalIntegralReflection` with d=1 and v↦1/v:
   `integral_h^r 1/(1-u)du=integral_(1-r)^(1-h) 1/v dv`.
   Here `1-h=h` and `0<1-r<h`; `M_G03_PositiveReciprocalIntegral`
   evaluates the right side as `log(h/(1-r))`, proving the second bound.

5. For every real q, `M_G03_LogAtZero` makes `log x<q` eventual as
   x tends to zero through positive values. Equivalently, first use the
   non-strict threshold q-1 and then transitivity. By
   `M_G12_PositiveNeighborhood`, there is δ0>0 such that `0<x<δ0`
   implies `log x<q`. Replace δ0 by `δ=min(δ0,1/4)>0`, so δ<h.

6. Let B be any real threshold. In step 5 choose `q=log(h)+M*B`.
   For `0<r<δ`, step 3 and `M_C03_LogQuotient` give
   `T(r)≤(log(r)-log(h))/M<B`, using M>0. The open neighborhood
   `(-δ,δ)` of zero intersects J only in such r. Thus T is eventually
   below every B along `nhdsWithin 0 J`, exactly the limit atBot.

7. For the upper endpoint use `q=log(h)-M*B` in step 5. If r∈J and
   `|r-1|<δ`, then `0<1-r<δ<h` and hence `h<r<1`. Step 4 and
   `M_C03_LogQuotient` yield `T(r)≥(log(h)-log(1-r))/M>B`.
   The neighborhood `(1-δ,1+δ)` of one intersects J only in such r,
   so every lower threshold is eventually exceeded. This is the limit
   atTop. Steps 3,4,6,7 give the four conclusions.

Higher-order endpoint vanishing is permitted; neither a nonzero endpoint
derivative nor an asymptotic equality with a logarithm is asserted. At r=1/2
the primitive and both logarithmic expressions are zero, although the two
comparison clauses need only the stated strict half intervals.
-/
theorem reciprocalIntegralDivergence (a : ℝ → ℝ) (M : ℝ)
    (ha : ContinuousOn a (Ioo (0 : ℝ) 1)) (hM : 0 < M)
    (ha_positive : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < a r)
    (ha_left : ∀ r ∈ Ioo (0 : ℝ) 1, a r ≤ M * r)
    (ha_right : ∀ r ∈ Ioo (0 : ℝ) 1, a r ≤ M * (1 - r)) :
    let T : ℝ → ℝ := fun r ↦ ∫ u in (1 / 2 : ℝ)..r, (a u)⁻¹
    (∀ r ∈ Ioo (0 : ℝ) (1 / 2), (1 / M) * Real.log ((1 / 2) / r) ≤ -T r) ∧
      (∀ r ∈ Ioo (1 / 2 : ℝ) 1,
        (1 / M) * Real.log ((1 / 2) / (1 - r)) ≤ T r) ∧
      Tendsto T (𝓝[Ioo (0 : ℝ) 1] 0) atBot ∧
      Tendsto T (𝓝[Ioo (0 : ℝ) 1] 1) atTop := by
  let T : ℝ → ℝ := fun r ↦ ∫ u in (1 / 2 : ℝ)..r, (a u)⁻¹
  change (∀ r ∈ Ioo (0 : ℝ) (1 / 2), _ ≤ -T r) ∧
    (∀ r ∈ Ioo (1 / 2 : ℝ) 1, _ ≤ T r) ∧
    Tendsto T (𝓝[Ioo (0 : ℝ) 1] 0) atBot ∧
    Tendsto T (𝓝[Ioo (0 : ℝ) 1] 1) atTop
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hf : ContinuousOn (fun u ↦ (a u)⁻¹) (Ioo (0 : ℝ) 1) :=
    ha.inv₀ (fun u hu ↦ (ha_positive u hu).ne')
  have hk0 : ContinuousOn (fun u : ℝ ↦ (1 / M) * (1 / u)) (Ioo (0 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun u hu ↦ hu.1.ne'))
  have hk1 : ContinuousOn (fun u : ℝ ↦ (1 / M) * (1 / (1 - u)))
      (Ioo (0 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.sub continuousOn_id) (fun u hu ↦ (sub_pos.mpr hu.2).ne'))
  have hmono (b c : ℝ) (hbc : b ≤ c) (hsub : Icc b c ⊆ Ioo (0 : ℝ) 1)
      (k : ℝ → ℝ) (hk : ContinuousOn k (Ioo (0 : ℝ) 1))
      (hle : ∀ u ∈ Icc b c, k u ≤ (a u)⁻¹) :
      (∫ u in b..c, k u) ≤ ∫ u in b..c, (a u)⁻¹ := by
    have hki := (hk.mono hsub).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hbc
    have hfi := (hf.mono hsub).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hbc
    rw [intervalIntegral.integral_of_le hbc, intervalIntegral.integral_of_le hbc]
    exact MeasureTheory.setIntegral_mono_on hki.1 hfi.1 measurableSet_Ioc
      (fun u hu ↦ hle u (Ioc_subset_Icc_self hu))
  have hleft : ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
      (1 / M) * Real.log ((1 / 2) / r) ≤ -T r := by
    intro r hr
    have hsub : Icc r (1 / 2) ⊆ Ioo (0 : ℝ) 1 := by
      intro u hu
      exact ⟨hr.1.trans_le hu.1, by linarith [hu.2]⟩
    have hcmp := hmono r (1 / 2) hr.2.le hsub _ hk0 (by
      intro u hu
      have h := one_div_le_one_div_of_le (ha_positive u (hsub hu))
        (ha_left u (hsub hu))
      simpa only [one_div, mul_inv_rev, mul_comm] using h)
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hr.1 hh] at hcmp
    simpa only [T, intervalIntegral.integral_symm (1 / 2) r] using hcmp
  have hright : ∀ r ∈ Ioo (1 / 2 : ℝ) 1,
      (1 / M) * Real.log ((1 / 2) / (1 - r)) ≤ T r := by
    intro r hr
    have hsub : Icc (1 / 2) r ⊆ Ioo (0 : ℝ) 1 := by
      intro u hu
      exact ⟨hh.trans_le hu.1, hu.2.trans_lt hr.2⟩
    have hcmp := hmono (1 / 2) r hr.1.le hsub _ hk1 (by
      intro u hu
      have h := one_div_le_one_div_of_le (ha_positive u (hsub hu))
        (ha_right u (hsub hu))
      simpa only [one_div, mul_inv_rev, mul_comm] using h)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ 1 / v) 1] at hcmp
    norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcmp
    rw [integral_one_div_of_pos (sub_pos.mpr hr.2) hh] at hcmp
    exact hcmp
  have hlog (q : ℝ) : ∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ, Real.log x < q := by
    exact mem_nhdsGT_iff_exists_Ioo_subset.mp
      (Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot q)
  refine ⟨hleft, hright, tendsto_atBot.mpr ?_, tendsto_atTop.mpr ?_⟩
  · intro B
    obtain ⟨δ, hδ, hlogδ⟩ := hlog (Real.log (1 / 2) + M * B)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh)] with r hr hrδ hrh
    have hcmp := hleft r ⟨hr.1, hrh⟩
    rw [Real.log_div hh.ne' hr.1.ne'] at hcmp
    have hbound := hlogδ r ⟨hr.1, hrδ⟩
    have hscale := mul_le_mul_of_nonneg_left hcmp hM.le
    have hcancel : M * (1 / M) = 1 := by field_simp
    rw [← mul_assoc, hcancel, one_mul] at hscale
    nlinarith
  · intro B
    obtain ⟨δ, hδ, hlogδ⟩ := hlog (Real.log (1 / 2) - M * B)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show 1 - δ < 1 by linarith)),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
      with r hr hrδ hrh
    have hcmp := hright r ⟨hrh, hr.2⟩
    rw [Real.log_div hh.ne' (sub_pos.mpr hr.2).ne'] at hcmp
    have hbound := hlogδ (1 - r)
      ⟨sub_pos.mpr hr.2, by linarith [show 1 - δ < r from hrδ]⟩
    have hscale := mul_le_mul_of_nonneg_left hcmp hM.le
    have hcancel : M * (1 / M) = 1 := by field_simp
    rw [← mul_assoc, hcancel, one_mul] at hscale
    nlinarith

end Hilbert16
