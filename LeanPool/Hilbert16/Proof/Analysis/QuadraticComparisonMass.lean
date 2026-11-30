/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.QuadraticKernelBounds
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Order.Compact

/-!
# Mass concentration from local comparisons

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–251.
This isolates the finite localization step after local Taylor estimates.
-/

@[expose] public section

namespace Hilbert16

open Set MeasureTheory

private theorem continuous_shifted_quadratic_kernel (p T κ : ℝ) (hT : 0 ≤ T)
    (hκ : 0 ≤ κ) :
    Continuous (fun x : ℝ ↦ (1 + κ * T * (x - p) ^ 2)⁻¹) := by
  apply Continuous.inv₀ (by fun_prop)
  intro x
  positivity

private theorem one_le_mul_sqrt_of_inv_sq_le {δ T : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T) (hsq : (1 / δ) ^ 2 ≤ T) :
    1 ≤ δ * Real.sqrt T := by
  have hroot : 1 / δ ≤ Real.sqrt T := by
    nlinarith [Real.sq_sqrt hT, Real.sqrt_nonneg T, sq_nonneg (1 / δ + Real.sqrt T)]
  exact (div_le_iff₀ hδ).mp hroot |>.trans_eq (mul_comm _ _)

private theorem indicator_finite_cover_bound {P : Type*} [Fintype P]
    (S K : Set ℝ) (I : P → Set ℝ) (f : ℝ → ℝ)
    (hKsub : K ⊆ S) (hsub : ∀ q, I q ⊆ S)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x)
    (hcover : S \ K ⊆ ⋃ q, I q) (x : ℝ) :
    S.indicator f x ≤ K.indicator f x + ∑ q : P, (I q).indicator f x := by
  have hnonnegI (q : P) : 0 ≤ (I q).indicator f x := by
    by_cases hx : x ∈ I q
    · rw [indicator_of_mem hx]; exact hnonneg x (hsub q hx)
    · rw [indicator_of_notMem hx]
  have hnonnegK : 0 ≤ K.indicator f x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hnonneg x (hKsub hx)
    · rw [indicator_of_notMem hx]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun q _ ↦ hnonnegI q))
    · have hxV := hcover ⟨hx, hxK⟩
      obtain ⟨q, hq⟩ := mem_iUnion.mp hxV
      have hsingle := Finset.single_le_sum (fun r _ ↦ hnonnegI r) (Finset.mem_univ q)
      rw [indicator_of_mem hq] at hsingle
      exact hsingle.trans (le_add_of_nonneg_left hnonnegK)
  · rw [indicator_of_notMem hx]
    exact add_nonneg hnonnegK (Finset.sum_nonneg (fun q _ ↦ hnonnegI q))

/-- Mass concentration from local quadratic and density comparisons.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, proof of
`lem:melnikov`, lines 243–251, especially line 250. DAG: `G07_QuadraticComparisonMass`.
This is the measure-theoretic part of that argument after local Taylor comparison.
Only continuous `Z` and density functions, not derivatives, occur in the hypotheses.
The comparison intervals need not be disjoint initially. No endpoint density is assumed.

Complete natural-language proof:

1. For `T ≥ 0`, the denominator is at least one on `[a,b]`. Compact continuity and
   the finite measure imply integrability, by `G07_CompactContinuousIntegrable`.
   Fix the finitely many witnesses at the samples. Shrink their positive radii,
   preserving their closed-interval comparisons, so that the closed intervals lie
   in their supplied open sets and are pairwise disjoint. Indeed choose each new
   radius smaller than one third of every distance to another sample, as well as
   its original radius. Distances between distinct members of a finite set have
   a positive minimum; a singleton has no separation constraint. All intervals
   lie inside `(a,b)` by the assumed containment in `U`.

2. Let `I_p = (p-δ_p,p+δ_p)` be the shrunken intervals. Restrict the measure identity
   on `U_p` to `I_p`. Measure.restrict_restrict_of_subset and
   MeasureTheory.restrict_withDensity identify this with the density measure on `I_p`.
   Density continuity on the open set gives measurable density relative to its
   restricted volume; its values are finite. Apply `G07_DensityIntegral` to get
   the Lebesgue integrand `ρ_p(x)/(1+T*Z(x))`. On `I_p` the density is at least
   `m_p>0`, so ENNReal.ofReal followed by toReal recovers its actual value.
   `G07_SetIntegralMono` compares this between
   `m_p/(1+β_p*T*(x-p)^2)` and `M_p/(1+α_p*T*(x-p)^2)` for `T>0`.
   All integrands are integrable by continuity on the containing closed interval.

3. Translate `u=x-p` in these Lebesgue integrals; intervalIntegral.integral_comp_sub_right
   and the null-endpoint interval identities justify the change of variables.
   `G07_QuadraticKernelBounds` gives upper coefficient
   `C_p=M_p*π/sqrt(α_p)>0`, and gives lower coefficient
   `c_p=2*m_p/(1+β_p)>0` whenever `δ_p*sqrt(T)≥1`.
   Thus the local mass lies between `c_p/sqrt(T)` and `C_p/sqrt(T)` on that tail.

4. The remainder `K=[a,b] \ ⋃ p∈P, I_p` is compact and contains no sample.
   The exact zero-set hypothesis and nonnegativity imply `Z>0` on `K`.
   `G07_CompactPositiveLowerBound` supplies `z₀>0` with `Z≥z₀` there, including
   the empty-complement case. Hence the nonnegative remainder integral is at most
   `μ(K).toReal/(T*z₀)` for `T>0`, by pointwise integral comparison with a constant.
   Its measure is finite. This argument includes atoms at the original endpoints.

5. Pick any `p₀∈P`. Take `T₀` to be the maximum of 2 and the finitely many
   `δ_p^(-2)`. For `T≥T₀` every local lower-bound condition holds and
   `1/T≤1/sqrt(T)`. The disjoint intervals and `K` partition `[a,b]`;
   repeated `G07_SetIntegralUnion` adds their integrals. With
   `c=c_p₀` and `C=1+Σ_p C_p+μ(K).toReal/z₀`, both constants are positive.
   The upper estimate follows by addition. The lower estimate follows from the
   single chosen interval, since every other piece contributes nonnegative mass.
   All constants depend only on the fixed input data.
-/
theorem quadraticComparisonMass (a b : ℝ) (_hab : a < b)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (P : Finset ℝ) (hP : P.Nonempty) (_hPinterior : ∀ p ∈ P, p ∈ Ioo a b)
    (Z : ℝ → ℝ) (hZcont : ContinuousOn Z (Icc a b))
    (hZnonneg : ∀ x ∈ Icc a b, 0 ≤ Z x)
    (hZzeros : ∀ x ∈ Icc a b, Z x = 0 ↔ x ∈ P)
    (hlocal : ∀ p ∈ P, ∃ (U : Set ℝ) (ρ : ℝ → ℝ) (δ α β m M : ℝ),
      0 < δ ∧ 0 < α ∧ 0 < β ∧ 0 < m ∧ 0 < M ∧ IsOpen U ∧
      Icc (p - δ) (p + δ) ⊆ U ∧ U ⊆ Ioo a b ∧ ContinuousOn ρ U ∧
      μ.restrict U = (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      ∀ x : ℝ, |x - p| ≤ δ →
        α * (x - p) ^ 2 ≤ Z x ∧ Z x ≤ β * (x - p) ^ 2 ∧
        m ≤ ρ x ∧ ρ x ≤ M) :
    ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        c / Real.sqrt T ≤ ∫ x in Icc a b, (1 + T * Z x)⁻¹ ∂μ ∧
        (∫ x in Icc a b, (1 + T * Z x)⁻¹ ∂μ) ≤ C / Real.sqrt T := by
  classical
  -- Keep the supplied neighborhoods: a finite covering suffices for the upper bound.
  -- The lower bound uses just one neighborhood, so no separation step is needed.
  have hloc : ∀ p : P, ∃ δ c C t : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ 2 ≤ t ∧
      Icc ((p : ℝ) - δ) (p + δ) ⊆ Icc a b ∧
      ∀ T, t ≤ T →
        c / Real.sqrt T ≤ ∫ x in Icc ((p : ℝ) - δ) (p + δ),
          (1 + T * Z x)⁻¹ ∂μ ∧
        (∫ x in Icc ((p : ℝ) - δ) (p + δ), (1 + T * Z x)⁻¹ ∂μ) ≤
          C / Real.sqrt T := by
    intro p
    obtain ⟨U, ρ, δ, α, β, m, M, hδ, hα, hβ, hm, hM, hU, hIU, hUa,
      hρ, hμ, hcomp⟩ := hlocal p p.property
    let I := Icc ((p : ℝ) - δ) (p + δ)
    have hIa : I ⊆ Icc a b := fun x hx ↦ Ioo_subset_Icc_self (hUa (hIU hx))
    have hcomp' (x : ℝ) (hx : x ∈ I) := hcomp x (abs_le.mpr ⟨by
      dsimp [I] at hx; linarith [hx.1], by dsimp [I] at hx; linarith [hx.2]⟩)
    have hρI : ContinuousOn ρ I := hρ.mono hIU
    have hμI : μ.restrict I = (volume.restrict I).withDensity
        (fun x ↦ ENNReal.ofReal (ρ x)) := by
      rw [← Measure.restrict_restrict_of_subset hIU, hμ,
        restrict_withDensity measurableSet_Icc, Measure.restrict_restrict_of_subset hIU]
    refine ⟨δ, 2 * m / (1 + β), M * Real.pi / Real.sqrt α,
      max 2 ((1 / δ) ^ 2), hδ, by positivity, by positivity, le_max_left _ _, hIa, ?_⟩
    intro T hT
    have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
    have hTpos : 0 < T := by linarith
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
    have hsize : 1 ≤ δ * Real.sqrt T :=
      one_le_mul_sqrt_of_inv_sq_le hδ hTpos.le ((le_max_right _ _).trans hT)
    let f : ℝ → ℝ := fun x ↦ (1 + T * Z x)⁻¹
    have hd (x : ℝ) (hx : x ∈ I) : 0 < 1 + T * Z x := by
      have := hZnonneg x (hIa hx); positivity
    have hf : ContinuousOn f I := (continuousOn_const.add
      (continuousOn_const.mul (hZcont.mono hIa))).inv₀ (fun x hx ↦ (hd x hx).ne')
    have hρf : IntegrableOn (fun x ↦ ρ x * f x) I volume :=
      (hρI.mul hf).integrableOn_compact isCompact_Icc
    have heq : (∫ x in I, f x ∂μ) = ∫ x in I, ρ x * f x := by
      rw [hμI, integral_withDensity_eq_integral_toReal_smul₀
        (hρI.aestronglyMeasurable measurableSet_Icc).aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall (fun x ↦ ENNReal.ofReal_lt_top))]
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp only
      rw [ENNReal.toReal_ofReal (hm.le.trans (hcomp' x hx).2.2.1), smul_eq_mul]
    have hkernel (κ : ℝ) (hκ : 0 < κ) :=
      continuous_shifted_quadratic_kernel p T κ hTpos.le hκ.le
    have htranslate (κ : ℝ) :
        (∫ x in I, (1 + κ * T * (x - p) ^ 2)⁻¹) =
          ∫ u in Icc (-δ) δ, (1 + κ * T * u ^ 2)⁻¹ := by
      dsimp [I]
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (p : ℝ) - δ ≤ p + δ),
        intervalIntegral.integral_comp_sub_right
          (fun u : ℝ ↦ (1 + κ * T * u ^ 2)⁻¹)]
      have hl : (p : ℝ) - δ - p = -δ := by ring
      have hr : (p : ℝ) + δ - p = δ := by ring
      rw [hl, hr, intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
        ← integral_Icc_eq_integral_Ioc]
    have hlo : (∫ x in I, m * (1 + β * T * (x - p) ^ 2)⁻¹) ≤
        ∫ x in I, ρ x * f x := by
      apply setIntegral_mono_on
        ((continuous_const.mul (hkernel β hβ)).continuousOn.integrableOn_compact
          isCompact_Icc) hρf measurableSet_Icc
      intro x hx
      have hc := hcomp' x hx
      apply mul_le_mul
      · exact hc.2.2.1
      · apply inv_anti₀ (hd x hx)
        nlinarith [mul_le_mul_of_nonneg_left hc.2.1 hTpos.le]
      · positivity
      · exact hm.le.trans hc.2.2.1
    have hhi : (∫ x in I, ρ x * f x) ≤
        ∫ x in I, M * (1 + α * T * (x - p) ^ 2)⁻¹ := by
      apply setIntegral_mono_on hρf
        ((continuous_const.mul (hkernel α hα)).continuousOn.integrableOn_compact
          isCompact_Icc) measurableSet_Icc
      intro x hx
      have hc := hcomp' x hx
      apply mul_le_mul hc.2.2.2
      · apply inv_anti₀ (by positivity : 0 < 1 + α * T * (x - p) ^ 2)
        nlinarith [mul_le_mul_of_nonneg_left hc.1 hTpos.le]
      · exact inv_nonneg.mpr (hd x hx).le
      · exact hM.le
    rw [integral_const_mul, htranslate β] at hlo
    rw [integral_const_mul, htranslate α] at hhi
    have hβbound := ((quadraticKernelBounds δ β hδ hβ).2.1 T hTpos).2.2.2.2.2.2.1 hsize
    have hαbound := ((quadraticKernelBounds δ α hδ hα).2.1 T hTpos).2.2.2.2.1
    change _ ≤ ∫ x in I, f x ∂μ ∧ (∫ x in I, f x ∂μ) ≤ _
    rw [heq]
    constructor
    · calc
        _ = m * (2 / ((1 + β) * Real.sqrt T)) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hβbound hm.le).trans hlo
    · calc
        _ ≤ M * (Real.pi / (Real.sqrt α * Real.sqrt T)) :=
          hhi.trans (mul_le_mul_of_nonneg_left hαbound hM.le)
        _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  choose δ c C t hδ hc hC ht hsub hbounds using hloc
  let I (p : P) := Icc ((p : ℝ) - δ p) (p + δ p)
  let V := ⋃ p : P, Ioo ((p : ℝ) - δ p) (p + δ p)
  let K := Icc a b \ V
  have hV : IsOpen V := isOpen_iUnion (fun _ ↦ isOpen_Ioo)
  have hK : IsCompact K := isCompact_Icc.diff hV
  have hKa : K ⊆ Icc a b := sdiff_subset
  have hKpos (x : ℝ) (hx : x ∈ K) : 0 < Z x := by
    refine lt_of_le_of_ne (hZnonneg x hx.1) ?_
    intro heq
    have hxp : x ∈ P := (hZzeros x hx.1).mp heq.symm
    apply hx.2
    exact mem_iUnion.mpr ⟨⟨x, hxp⟩, by
      change x - δ ⟨x, hxp⟩ < x ∧ x < x + δ ⟨x, hxp⟩
      constructor <;> linarith [hδ ⟨x, hxp⟩]⟩
  obtain ⟨z, hz, hZz⟩ := hK.exists_forall_le' (hZcont.mono hKa) hKpos
  obtain ⟨p₀, hp₀⟩ := hP
  let p : P := ⟨p₀, hp₀⟩
  let A : ℝ := (μ K).toReal / z
  have hA : 0 ≤ A := div_nonneg ENNReal.toReal_nonneg hz.le
  have hsum : 0 ≤ ∑ q : P, C q := Finset.sum_nonneg (fun q _ ↦ (hC q).le)
  refine ⟨c p, 1 + (∑ q : P, C q) + A, max 2 (∑ q : P, t q), hc p,
    by positivity, le_max_left _ _, ?_⟩
  intro T hT
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hTpos : 0 < T := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
  have htT (q : P) : t q ≤ T :=
    (Finset.single_le_sum (fun r _ ↦ by linarith [ht r])
      (Finset.mem_univ q)).trans ((le_max_right _ _).trans hT)
  let f : ℝ → ℝ := fun x ↦ (1 + T * Z x)⁻¹
  have hd (x : ℝ) (hx : x ∈ Icc a b) : 0 < 1 + T * Z x := by
    have := hZnonneg x hx; positivity
  have hfnonneg (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ f x :=
    inv_nonneg.mpr (hd x hx).le
  have hfcont : ContinuousOn f (Icc a b) :=
    (continuousOn_const.add (continuousOn_const.mul hZcont)).inv₀
      (fun x hx ↦ (hd x hx).ne')
  have hfint : IntegrableOn f (Icc a b) μ := hfcont.integrableOn_compact isCompact_Icc
  have hfK : IntegrableOn f K μ := hfint.mono_set hKa
  have hfI (q : P) : IntegrableOn f (I q) μ := hfint.mono_set (hsub q)
  have hKbound : (∫ x in K, f x ∂μ) ≤ A / Real.sqrt T := by
    have hpoint (x : ℝ) (hx : x ∈ K) : f x ≤ (T * z)⁻¹ := by
      apply inv_anti₀ (mul_pos hTpos hz)
      have := mul_le_mul_of_nonneg_left (hZz x hx) hTpos.le
      linarith
    have hbound := setIntegral_mono_on hfK (integrableOn_const (C := (T * z)⁻¹))
      hK.measurableSet hpoint
    rw [setIntegral_const, smul_eq_mul] at hbound
    calc
      _ ≤ (μ K).toReal * (T * z)⁻¹ := hbound
      _ = A / T := by dsimp [A]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ A / Real.sqrt T := div_le_div_of_nonneg_left hA hs
        (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))
  have hcover : (∫ x in Icc a b, f x ∂μ) ≤
      (∫ x in K, f x ∂μ) + ∑ q : P, ∫ x in I q, f x ∂μ := by
    have hindK := hfK.integrable_indicator hK.measurableSet
    have hindI (q : P) := (hfI q).integrable_indicator measurableSet_Icc
    have hpoint := indicator_finite_cover_bound (Icc a b) K I f hKa
      hsub hfnonneg (by
        intro x hx
        have hxV : x ∈ V := by simpa [K, hx.1] using hx.2
        obtain ⟨q, hq⟩ := mem_iUnion.mp hxV
        exact mem_iUnion.mpr ⟨q, Ioo_subset_Icc_self hq⟩)
    have hmono := integral_mono
      (hfint.integrable_indicator measurableSet_Icc)
      (hindK.add (integrable_finsetSum _ (fun q _ ↦ hindI q))) hpoint
    simp only [Pi.add_apply] at hmono
    rw [integral_indicator measurableSet_Icc, integral_add hindK
      (integrable_finsetSum _ (fun q _ ↦ hindI q)), integral_indicator hK.measurableSet,
      integral_finsetSum _ (fun q _ ↦ hindI q)] at hmono
    simpa only [I, integral_indicator measurableSet_Icc] using hmono
  constructor
  · exact (hbounds p T (htT p)).1.trans (setIntegral_mono_set hfint
      ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hfnonneg))
      (Filter.Eventually.of_forall (hsub p)))
  · calc
      _ ≤ (∫ x in K, f x ∂μ) + ∑ q : P, ∫ x in I q, f x ∂μ := hcover
      _ ≤ A / Real.sqrt T + ∑ q : P, C q / Real.sqrt T :=
        add_le_add hKbound (Finset.sum_le_sum (fun q _ ↦ (hbounds q T (htT q)).2))
      _ ≤ (1 + (∑ q : P, C q) + A) / Real.sqrt T := by
        rw [← Finset.sum_div]
        have hpos : 0 < 1 / Real.sqrt T := one_div_pos.mpr hs
        linarith [add_div A (∑ q : P, C q) (Real.sqrt T),
          add_div (1 + (∑ q : P, C q)) A (Real.sqrt T),
          add_div 1 (∑ q : P, C q) (Real.sqrt T)]

end Hilbert16
