/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.QuadraticKernelBounds
public import LeanPool.Hilbert16.Proof.Analysis.LocalQuadraticError
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Order.Compact

/-!
# Vanishing multiplier error from local comparisons

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–251.
This isolates the finite localization step after local Taylor estimates.
-/

@[expose] public section

namespace Hilbert16

open Set MeasureTheory

/-- Logarithmic error from local linear vanishing and quadratic lower comparisons.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, proof of
`lem:melnikov`, lines 243–251, especially line 250. DAG: `G07_QuadraticComparisonError`.
This estimate needs neither a quadratic upper bound nor a positive lower density.
It permits an empty sample set and the identically zero multiplier. `K` is strictly
positive even in these degenerate cases. No signed cancellation is used.

Complete natural-language proof:

1. For `T≥0`, continuity and `1+T*Z≥1` on `[a,b]` imply integrability of
   `|Q|/(1+T*Z)` and of `|Q|` for the finite measure, by
   `G07_CompactContinuousIntegrable`. Choose the finite local witnesses. As in
   the mass estimate, shrink radii below one third of each inter-sample distance,
   keeping them positive and keeping all closed-interval bounds. Their open
   interiors `I_p` are pairwise disjoint and lie inside `(a,b)`.

2. Restrict each density identity to `I_p`, using the two restriction identities
   Measure.restrict_restrict_of_subset and MeasureTheory.restrict_withDensity.
   Relative density measurability follows from continuity, and ENNReal.ofReal
   is finite. By `G07_DensityIntegral`, the local absolute multiplier integral is
   the Lebesgue integral of `ρ_p*|Q|/(1+T*Z)`. The assumed nonnegativity of `ρ_p`
   identifies its ofReal/toReal value. Using `0≤ρ_p≤M_p`, `H_p≥0`,
   `|Q(x)|≤H_p*|x-p|` and `Z(x)≥α_p*(x-p)^2`,
   `G07_SetIntegralMono` bounds this integral by `M_p*H_p` times the integral of
   `|x-p|/(1+α_p*T*(x-p)^2)` on `I_p`. Integrability of every comparison follows
   from continuity on the containing closed interval.

3. Translate `u=x-p` using intervalIntegral.integral_comp_sub_right and the
   Lebesgue-null endpoint identities. For `T≥2`, `G07_QuadraticKernelBounds`
   bounds the translated weighted integral by `B_p*log(T)/T`, where
   `B_p=(1+log(1+α_p*δ_p^2)/log 2)/α_p>0`.
   Thus the local contribution is at most `D_p*log(T)/T`, with
   `D_p=M_p*H_p*B_p≥0`. This does not require `H_p>0` or a lower density bound.

4. Put `K₀=[a,b] \ ⋃ p∈P, I_p`. The finite union is open, so `K₀` is compact.
   It contains no sample, and the zero-set hypothesis implies `Z>0` there.
   By `G07_CompactPositiveLowerBound`, choose `z₀>0` with `Z≥z₀` on `K₀`.
   For `T>0`, the remainder contribution is at most `A/T`, where
   `A=(∫_{K₀}|Q| dμ)/z₀≥0` is finite. This uses only finite measure and
   continuity, so possible endpoint atoms cause no problem. For `T≥2`,
   logarithmic monotonicity and `log 2>0` give
   `A/T≤(A/log 2)*log(T)/T`.

5. The `I_p` and `K₀` form a finite measurable disjoint partition. Repeated
   `G07_SetIntegralUnion` and the preceding estimates give the desired bound
   with `K=1+Σ_p D_p+A/log 2>0` for every `T≥2`. If `P` is empty, use no local
   intervals: positivity of `Z` holds on the whole compact interval and step 4
   supplies the same proof. No sample-neighborhood shrinking changes the fixed
   cutoff 2; the coefficient may depend on all the chosen data.
-/
theorem quadraticComparisonError (a b : ℝ) (_hab : a < b)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (P : Finset ℝ)
    (Z Q : ℝ → ℝ) (hZcont : ContinuousOn Z (Icc a b))
    (hQcont : ContinuousOn Q (Icc a b))
    (hZnonneg : ∀ x ∈ Icc a b, 0 ≤ Z x)
    (hZzeros : ∀ x ∈ Icc a b, Z x = 0 ↔ x ∈ P)
    (hlocal : ∀ p ∈ P, ∃ (U : Set ℝ) (ρ : ℝ → ℝ) (δ α M H : ℝ),
      0 < δ ∧ 0 < α ∧ 0 < M ∧ 0 ≤ H ∧ IsOpen U ∧
      Icc (p - δ) (p + δ) ⊆ U ∧ U ⊆ Ioo a b ∧ ContinuousOn ρ U ∧
      μ.restrict U = (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      ∀ x : ℝ, |x - p| ≤ δ →
        α * (x - p) ^ 2 ≤ Z x ∧ 0 ≤ ρ x ∧ ρ x ≤ M ∧ |Q x| ≤ H * |x - p|) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T →
      (∫ x in Icc a b, |Q x| / (1 + T * Z x) ∂μ) ≤ K * Real.log T / T := by
  classical
  let ι := {p : ℝ // p ∈ P}
  have hloc : ∀ p : ι, ∃ δ D : ℝ, 0 < δ ∧
      Icc (p.val - δ) (p.val + δ) ⊆ Icc a b ∧ 0 ≤ D ∧
      ∀ T : ℝ, 2 ≤ T →
        (∫ x in Ioo (p.val - δ) (p.val + δ), |Q x| / (1 + T * Z x) ∂μ) ≤
          D * Real.log T / T := by
    intro p
    obtain ⟨U, ρ, δ, α, M, H, hδ, hα, hM, hH, hU, hsub, hUab, hρ, hμ, hb⟩ :=
      hlocal p.val p.property
    have hsubab : Icc (p.val - δ) (p.val + δ) ⊆ Icc a b :=
      hsub.trans (hUab.trans Ioo_subset_Icc_self)
    obtain ⟨D, hD, hbound⟩ := localQuadraticError p.val δ α M H hδ hα hM hH μ U ρ Z Q
      hU hsub hρ (hZcont.mono hsubab) (hQcont.mono hsubab) hμ hb
    exact ⟨δ, D, hδ, hsubab, hD, hbound⟩
  choose δ D hδ hsub hD hbound using hloc
  -- For this upper bound overlapping neighborhoods suffice: sum their nonnegative integrals.
  -- Thus the separation step in the natural-language proof can be omitted.
  let V : ι → Set ℝ := fun p ↦ Ioo (p.val - δ p) (p.val + δ p)
  have hVsub (p : ι) : V p ⊆ Icc a b := Ioo_subset_Icc_self.trans (hsub p)
  have hVopen (p : ι) : IsOpen (V p) := isOpen_Ioo
  let R := Icc a b \ ⋃ p : ι, V p
  have hRsub : R ⊆ Icc a b := sdiff_subset
  have hRcompact : IsCompact R := isCompact_Icc.diff (isOpen_iUnion hVopen)
  have hRpos : ∀ x ∈ R, 0 < Z x := by
    intro x hx
    refine lt_of_le_of_ne (hZnonneg x hx.1) ?_
    intro heq
    have hp : x ∈ P := (hZzeros x hx.1).mp heq.symm
    apply hx.2
    apply mem_iUnion.mpr
    refine ⟨⟨x, hp⟩, ?_⟩
    change x - δ ⟨x, hp⟩ < x ∧ x < x + δ ⟨x, hp⟩
    constructor <;> linarith [hδ ⟨x, hp⟩]
  obtain ⟨z, hz, hzlower⟩ := hRcompact.exists_forall_le' (hZcont.mono hRsub) hRpos
  let A := (∫ x in R, |Q x| ∂μ) / z
  have hAnonneg : 0 ≤ A := div_nonneg (integral_nonneg (fun x ↦ abs_nonneg _)) hz.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hDsum : 0 ≤ ∑ p : ι, D p := Finset.sum_nonneg (fun p _ ↦ hD p)
  refine ⟨1 + ∑ p : ι, D p + A / Real.log 2, by positivity, ?_⟩
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hlogT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlogTpos : 0 < Real.log T := hlog2.trans_le hlogT
  let f : ℝ → ℝ := fun x ↦ |Q x| / (1 + T * Z x)
  have hdenom (x : ℝ) (hx : x ∈ Icc a b) : 0 < 1 + T * Z x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hTpos.le (hZnonneg x hx))
  have hfcont : ContinuousOn f (Icc a b) :=
    hQcont.abs.div (continuousOn_const.add (continuousOn_const.mul hZcont))
      (fun x hx ↦ (hdenom x hx).ne')
  have hfint : IntegrableOn f (Icc a b) μ := hfcont.integrableOn_compact isCompact_Icc
  have hfnonneg (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ f x :=
    div_nonneg (abs_nonneg _) (hdenom x hx).le
  have hRint : IntegrableOn (fun x ↦ |Q x|) R μ :=
    (hQcont.abs.mono hRsub).integrableOn_compact hRcompact
  have hrest : (∫ x in R, f x ∂μ) ≤ (A / Real.log 2) * Real.log T / T := by
    calc
      _ ≤ ∫ x in R, |Q x| / z / T ∂μ := by
        apply setIntegral_mono_on (hfint.mono_set hRsub)
          ((hRint.div_const z).div_const T) hRcompact.measurableSet
        intro x hx
        change |Q x| / (1 + T * Z x) ≤ |Q x| / z / T
        rw [div_div]
        apply div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hz hTpos)
        have := mul_le_mul_of_nonneg_left (hzlower x hx) hTpos.le
        nlinarith
      _ = A / T := by rw [integral_div, integral_div]
      _ ≤ (A / Real.log 2) * Real.log T / T := by
        apply div_le_div_of_nonneg_right _ hTpos.le
        calc
          A = (A / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hlogT (div_nonneg hAnonneg hlog2.le)
  have hcover : (∫ x in Icc a b, f x ∂μ) ≤
      (∫ x in R, f x ∂μ) + ∑ p : ι, ∫ x in V p, f x ∂μ := by
    have hiR : Integrable (R.indicator f) (μ.restrict (Icc a b)) :=
      hfint.indicator hRcompact.measurableSet
    have hiV (p : ι) : Integrable ((V p).indicator f) (μ.restrict (Icc a b)) :=
      hfint.indicator (hVopen p).measurableSet
    have hisum : Integrable (fun x ↦ ∑ p : ι, (V p).indicator f x)
        (μ.restrict (Icc a b)) := integrable_finsetSum _ (fun p _ ↦ hiV p)
    have hmono : (∫ x in Icc a b, f x ∂μ) ≤
        ∫ x in Icc a b, R.indicator f x + ∑ p : ι, (V p).indicator f x ∂μ := by
      apply integral_mono_ae hfint (hiR.add hisum)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hn (p : ι) : 0 ≤ (V p).indicator f x := by
        by_cases hv : x ∈ V p
        · simpa only [indicator_of_mem hv] using hfnonneg x hx
        · simp only [indicator_of_notMem hv, le_refl]
      change f x ≤ R.indicator f x + ∑ p : ι, (V p).indicator f x
      by_cases hr : x ∈ R
      · rw [indicator_of_mem hr]
        exact le_add_of_nonneg_right (Finset.sum_nonneg (fun p _ ↦ hn p))
      · have hv : x ∈ ⋃ p : ι, V p := by
          by_contra h
          exact hr ⟨hx, h⟩
        obtain ⟨p, hp⟩ := mem_iUnion.mp hv
        rw [indicator_of_notMem hr, zero_add]
        calc
          f x = (V p).indicator f x := (indicator_of_mem hp f).symm
          _ ≤ _ := Finset.single_le_sum (fun p _ ↦ hn p) (Finset.mem_univ p)
    convert hmono using 1
    rw [integral_add hiR hisum, integral_finsetSum _ (fun p _ ↦ hiV p)]
    simp only [integral_indicator hRcompact.measurableSet,
      integral_indicator (hVopen _).measurableSet,
      Measure.restrict_restrict_of_subset hRsub,
      Measure.restrict_restrict_of_subset (hVsub _)]
  calc
    (∫ x in Icc a b, |Q x| / (1 + T * Z x) ∂μ) ≤
        (∫ x in R, f x ∂μ) + ∑ p : ι, ∫ x in V p, f x ∂μ := hcover
    _ ≤ (A / Real.log 2) * Real.log T / T + ∑ p : ι, D p * Real.log T / T :=
      add_le_add hrest (Finset.sum_le_sum (fun p _ ↦ hbound p T hT))
    _ = ((∑ p : ι, D p) + A / Real.log 2) * Real.log T / T := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
      ring
    _ ≤ (1 + ∑ p : ι, D p + A / Real.log 2) * Real.log T / T := by
      apply div_le_div_of_nonneg_right _ hTpos.le
      apply mul_le_mul_of_nonneg_right _ hlogTpos.le
      linarith

end Hilbert16
