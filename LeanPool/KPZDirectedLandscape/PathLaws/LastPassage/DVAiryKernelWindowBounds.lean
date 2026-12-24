/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryNegativeArgumentBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryOneTimeKernelDerivatives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-! # DV airy kernel window bounds -/

@[expose] public section

namespace PathLaws
open MeasureTheory Set

noncomputable section

/-- Squared form of `physicalAiryProfile_negative_argument_bounds`, from
Dauvergne–Virág, Corollary 5.6, equation (45). -/
theorem physicalAiryProfile_negative_argument_squared_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      physicalAiryProfile (-x) ^ 2 ≤ C * x ^ (-(1 / 2) : ℝ) ∧
      deriv physicalAiryProfile (-x) ^ 2 ≤ C * x ^ (1 / 2 : ℝ) := by
  -- Square the accepted absolute bounds, using positivity of the real powers.
  obtain ⟨C, hC, hb⟩ := physicalAiryProfile_negative_argument_bounds
  refine ⟨C ^ 2, sq_pos_of_pos hC, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨hf, hd⟩ := hb x hx
  have hfn : 0 ≤ C * x ^ (-(1 / 4) : ℝ) := by positivity
  have hdn : 0 ≤ C * x ^ (1 / 4 : ℝ) := by positivity
  have hf2 := sq_le_sq₀ (abs_nonneg _) hfn |>.2 hf
  have hd2 := sq_le_sq₀ (abs_nonneg _) hdn |>.2 hd
  have hp (r : ℝ) : (x ^ r) ^ 2 = x ^ (r * 2) := by
    rw [Real.rpow_mul hx0, Real.rpow_two]
  constructor
  · rw [sq_abs, mul_pow, hp] at hf2
    norm_num at hf2 ⊢
    exact hf2
  · rw [sq_abs, mul_pow, hp] at hd2
    norm_num at hd2 ⊢
    exact hd2

/-- Integrating the squared estimates in `physicalAiryProfile_negative_argument_squared_bounds`
on the negative interval gives the powers in Dauvergne–Virág, Corollary 5.6. -/
theorem physicalAiryProfile_negative_interval_squared_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      IntervalIntegrable (fun x : ℝ => physicalAiryProfile (-x) ^ 2) volume 1 a ∧
      IntervalIntegrable (fun x : ℝ => deriv physicalAiryProfile (-x) ^ 2) volume 1 a ∧
      (∫ x in (1 : ℝ)..a, physicalAiryProfile (-x) ^ 2) ≤ 2 * C * Real.sqrt a ∧
      (∫ x in (1 : ℝ)..a, deriv physicalAiryProfile (-x) ^ 2) ≤
        (2 / 3 : ℝ) * C * a ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := physicalAiryProfile_negative_argument_squared_bounds
  refine ⟨C, hC, ?_⟩
  intro a ha
  -- Continuity gives interval integrability of both squared profiles.
  have hc : Continuous physicalAiryProfile := continuous_airyContour.2
  have hd : Continuous (deriv physicalAiryProfile) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := (hasDerivAt_deriv_airyContour_physical x).2.2.2
    exact h.continuousAt
  have hfint : IntervalIntegrable (fun x : ℝ => physicalAiryProfile (-x) ^ 2) volume 1 a :=
    (hc.comp continuous_neg).pow 2 |>.intervalIntegrable _ _
  have hdint : IntervalIntegrable (fun x : ℝ => deriv physicalAiryProfile (-x) ^ 2) volume 1 a :=
    (hd.comp continuous_neg).pow 2 |>.intervalIntegrable _ _
  -- Compare with the two power majorants and integrate them explicitly.
  have hm1 : IntervalIntegrable (fun x : ℝ => C * x ^ (-(1 / 2) : ℝ)) volume 1 a :=
    (intervalIntegral.intervalIntegrable_rpow' (r := (-(1 / 2) : ℝ)) (by norm_num)).const_mul C
  have hm2 : IntervalIntegrable (fun x : ℝ => C * x ^ (1 / 2 : ℝ)) volume 1 a :=
    (intervalIntegral.intervalIntegrable_rpow' (r := (1 / 2 : ℝ)) (by norm_num)).const_mul C
  have hf := intervalIntegral.integral_mono_on ha hfint hm1 (fun x hx => (hb x hx.1).1)
  have hd' := intervalIntegral.integral_mono_on ha hdint hm2 (fun x hx => (hb x hx.1).2)
  rw [intervalIntegral.integral_const_mul, integral_rpow (by norm_num)] at hf hd'
  norm_num [Real.sqrt_eq_rpow] at hf
  norm_num at hd'
  -- Discard the negative constant terms in the two antiderivatives.
  have hs : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hp : 0 ≤ a ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  refine ⟨hfint, hdint, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    nlinarith
  · nlinarith

private theorem integrableOn_square_fixed_tail {f : ℝ → ℝ} (hf : Continuous f)
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ x, |f x| ≤ D * Real.exp (-x)) :
    IntegrableOn (fun x => f x ^ 2) (Ioi (-1)) := by
  -- The compact piece is integrable by continuity, and the tail by exponential decay.
  rw [← Ioc_union_Ioi_eq_Ioi (show (-1 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  refine ⟨((hf.pow 2).intervalIntegrable (-1) 1).1, ?_⟩
  have hmajor := (integrableOn_exp_mul_Ioi (show (-2 : ℝ) < 0 by norm_num) 1).const_mul (D ^ 2)
  apply hmajor.mono' (hf.pow 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖f x ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hx : 0 ≤ D * Real.exp (-x) := mul_nonneg hD (Real.exp_nonneg _)
  calc
    f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
    _ ≤ (D * Real.exp (-x)) ^ 2 := (sq_le_sq₀ (abs_nonneg _) hx).2 (hbound x)
    _ = _ := by rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]; congr 2; ring

private theorem shifted_square_bound {f : ℝ → ℝ}
    {a x M : ℝ} (ha : 1 ≤ a) (hx : -a ≤ x)
    (htail : IntegrableOn (fun t => f t ^ 2) (Ioi (-1)))
    (hneg : IntervalIntegrable (fun t => f (-t) ^ 2) volume 1 a ∧
      (∫ t in (1 : ℝ)..a, f (-t) ^ 2) ≤ M) :
    IntegrableOn (fun z => f (x + z) ^ 2) (Ioi 0) ∧
    (∫ z in Ioi 0, f (x + z) ^ 2) ≤ M + ∫ t in Ioi (-1), f t ^ 2 := by
  -- Reflect the negative interval and adjoin the fixed tail.
  have hab : -a ≤ (-1 : ℝ) := neg_le_neg ha
  have hcompact : IntervalIntegrable (fun t => f t ^ 2) volume (-a) (-1) :=
    (IntervalIntegrable.iff_comp_neg (by simp)).2 (by simpa using hneg.1.symm)
  have hall : IntegrableOn (fun t => f t ^ 2) (Ioi (-a)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hab]
    exact hcompact.1.union htail
  have hsplit : (∫ t in Ioi (-a), f t ^ 2) ≤ M + ∫ t in Ioi (-1), f t ^ 2 := by
    rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi hcompact.1 htail, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_comp_neg]
    exact add_le_add hneg.2 le_rfl
  -- By nonnegativity any higher cutoff decreases the integral. Translate to the Gram variable.
  have hsubset : Ioi x ⊆ Ioi (-a) := Ioi_subset_Ioi hx
  have hpre : (fun z : ℝ => x + z) ⁻¹' Ioi x = Ioi 0 := by
    ext z
    simp
  have hemb : MeasurableEmbedding (fun z : ℝ => x + z) :=
    (Homeomorph.addLeft x).measurableEmbedding
  have htrans := measurePreserving_add_left (volume : Measure ℝ) x
  have hi := (htrans.integrableOn_comp_preimage hemb).2 (hall.mono_set hsubset)
  have heq := htrans.setIntegral_preimage_emb hemb (fun t => f t ^ 2) (Ioi x)
  rw [hpre] at hi heq
  refine ⟨hi, heq.trans_le ?_⟩
  exact (setIntegral_mono_set hall (ae_of_all _ fun t => sq_nonneg (f t))
    hsubset.eventuallySubset).trans hsplit

private theorem airy_shifted_square_bounds :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 1 ≤ a → ∀ x : ℝ, -a ≤ x →
      IntegrableOn (fun z => physicalAiryProfile (x + z) ^ 2) (Ioi 0) ∧
      IntegrableOn (fun z => deriv physicalAiryProfile (x + z) ^ 2) (Ioi 0) ∧
      (∫ z in Ioi 0, physicalAiryProfile (x + z) ^ 2) ≤ B * Real.sqrt a ∧
      (∫ z in Ioi 0, deriv physicalAiryProfile (x + z) ^ 2) ≤ (B * Real.sqrt a) ^ 3 := by
  obtain ⟨C, hC, hneg⟩ := physicalAiryProfile_negative_interval_squared_bounds
  obtain ⟨D, hD, hdecay⟩ := physicalAiryProfile_exp_bound.2.2
  obtain ⟨E, hE, hdecay'⟩ := physicalAiryProfile_deriv_exp_bound.2.2
  have hc : Continuous physicalAiryProfile := continuous_airyContour.2
  have hd : Continuous (deriv physicalAiryProfile) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_deriv_airyContour_physical x).2.2.2.continuousAt
  have ht := integrableOn_square_fixed_tail hc hD hdecay
  have ht' := integrableOn_square_fixed_tail hd hE hdecay'
  let F := ∫ t in Ioi (-1), physicalAiryProfile t ^ 2
  let G := ∫ t in Ioi (-1), deriv physicalAiryProfile t ^ 2
  have hF : 0 ≤ F := integral_nonneg fun t => sq_nonneg _
  have hG : 0 ≤ G := integral_nonneg fun t => sq_nonneg _
  -- Absorb both fixed integrals into one constant, since the scale is at least one.
  let B := 1 + 2 * C + F + G
  have hB : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨B, by linarith, fun a ha x hx => ?_⟩
  obtain ⟨hi, hi', hn, hn'⟩ := hneg a ha
  obtain ⟨hf, hfb⟩ := shifted_square_bound ha hx ht ⟨hi, hn⟩
  obtain ⟨hg, hgb⟩ := shifted_square_bound ha hx ht' ⟨hi', hn'⟩
  have hs : 1 ≤ Real.sqrt a := by simpa using Real.sqrt_le_sqrt ha
  have hp : a ^ (3 / 2 : ℝ) = Real.sqrt a ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ a)]
    norm_num
  have hs3 : 1 ≤ Real.sqrt a ^ 3 := one_le_pow₀ hs
  have hB3 : B ≤ B ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg B),
      mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ B by linarith)]
  refine ⟨hf, hg, hfb.trans ?_, hgb.trans ?_⟩
  · change 2 * C * Real.sqrt a + F ≤ B * Real.sqrt a
    have h := mul_le_mul_of_nonneg_left hs hF
    have h' := mul_le_mul_of_nonneg_right (show 2 * C + F ≤ B by dsimp [B]; linarith)
      (Real.sqrt_nonneg a)
    linarith only [h, h']
  · change (2 / 3 : ℝ) * C * a ^ (3 / 2 : ℝ) + G ≤ (B * Real.sqrt a) ^ 3
    rw [hp, mul_pow]
    have h := mul_le_mul_of_nonneg_left hs3 hG
    have h' := mul_le_mul_of_nonneg_right
      (show (2 / 3 : ℝ) * C + G ≤ B ^ 3 by
        apply le_trans _ hB3
        dsimp [B]
        linarith) (show 0 ≤ Real.sqrt a ^ 3 by positivity)
    linarith only [h, h']

private theorem abs_integral_mul_le_of_square_bounds {μ : Measure ℝ}
    {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {P Q R : ℝ} (hR : 0 ≤ R)
    (hf2 : Integrable (fun z => f z ^ 2) μ ∧ (∫ z, f z ^ 2 ∂μ) ≤ P)
    (hg2 : Integrable (fun z => g z ^ 2) μ ∧ (∫ z, g z ^ 2 ∂μ) ≤ Q)
    (hPQ : P * Q = R ^ 2) :
    Integrable (fun z => f z * g z) μ ∧ |∫ z, f z * g z ∂μ| ≤ R := by
  -- Hölder at conjugate exponents (2,2) gives Cauchy–Schwarz for the Gram products.
  have hpq : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hfLp := (memLp_two_iff_integrable_sq hf).2 hf2.1
  have hgLp := (memLp_two_iff_integrable_sq hg).2 hg2.1
  refine ⟨hfLp.integrable_mul hgLp, ?_⟩
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ) hpq
    (by simpa using hfLp) (by simpa using hgLp)
  have hcs' : (∫ z, |f z * g z| ∂μ) ≤
      Real.sqrt (∫ z, f z ^ 2 ∂μ) * Real.sqrt (∫ z, g z ^ 2 ∂μ) := by
    simpa only [Real.norm_eq_abs, abs_mul, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]
      using hcs
  have hP : 0 ≤ P := (integral_nonneg fun z => sq_nonneg (f z)).trans hf2.2
  calc
    _ ≤ ∫ z, |f z * g z| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := hcs'
    _ ≤ Real.sqrt P * Real.sqrt Q :=
      mul_le_mul (Real.sqrt_le_sqrt hf2.2) (Real.sqrt_le_sqrt hg2.2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [← Real.sqrt_mul hP, hPQ, Real.sqrt_sq hR]

/-- Dauvergne–Virág, Corollary 5.6, equations (44)–(45) give the bounds
for the physical zero-clock Airy kernel and its partial derivatives required
by `close_gap_factorial_moment`. The derivative witnesses are those in
`physicalAirySpectralKernel_zero_derivatives`. -/
theorem physical_airy_kernel_window_bounds :
    ∃ B : ℝ, 0 < B ∧ ∀ a L : ℝ, 1 ≤ a → 0 ≤ L →
      let I := Icc (-a) (-a + L)
      let b := B * Real.sqrt a
      let K := physicalAirySpectralKernel 0
      let K₁ := fun u v => deriv (fun t => K t v) u
      let K₂ := fun u v => deriv (fun t => K u t) v
      let K₁₂ := fun u v => deriv (fun t => K₁ u t) v
      (∀ u ∈ I, ∀ v ∈ I, |K u v| ≤ b) ∧
      (∀ u ∈ I, ∀ v ∈ I, HasDerivWithinAt (fun t => K t v) (K₁ u v) I u) ∧
      (∀ u ∈ I, ∀ v ∈ I, HasDerivWithinAt (fun t => K u t) (K₂ u v) I v) ∧
      (∀ u ∈ I, ∀ v ∈ I, HasDerivWithinAt (fun t => K₁ u t) (K₁₂ u v) I v) ∧
      (∀ u ∈ I, ∀ v ∈ I, |K₁ u v| ≤ b ^ 2) ∧
      (∀ u ∈ I, ∀ v ∈ I, |K₂ u v| ≤ b ^ 2) ∧
      (∀ u ∈ I, ∀ v ∈ I, |K₁₂ u v| ≤ b ^ 3) := by
  obtain ⟨B, hB, hsq⟩ := airy_shifted_square_bounds
  refine ⟨B, hB, fun a L ha _ => ?_⟩
  dsimp only
  let b := B * Real.sqrt a
  have hb : 0 ≤ b := mul_nonneg hB.le (Real.sqrt_nonneg _)
  -- Restrict the accepted whole-line derivatives to the window.
  have hder (u v : ℝ) := (physicalAirySpectralKernel_zero_derivatives u v).2.2.2.2
  -- Use the two translated square bounds in each of the four Gram formulas.
  have hf (x : ℝ) : Continuous (fun z => physicalAiryProfile (x + z)) :=
    continuous_airyContour.2.comp (continuous_const.add continuous_id)
  have hg (x : ℝ) : Continuous (fun z => deriv physicalAiryProfile (x + z)) :=
    (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_deriv_airyContour_physical t).2.2.2.continuousAt).comp
        (continuous_const.add continuous_id)
  have hzero (u v : ℝ) : physicalAirySpectralKernel 0 u v =
      ∫ z in Ioi 0, physicalAiryProfile (u + z) * physicalAiryProfile (v + z) := by
    simp only [physicalAirySpectralKernel, lt_self_iff_false, ite_false, zero_mul,
      Real.exp_zero, one_mul]
  refine ⟨?_, fun u _ v _ => ((hder u v).1.congr_deriv (hder u v).1.deriv.symm).hasDerivWithinAt,
    fun u _ v _ => ((hder u v).2.1.congr_deriv (hder u v).2.1.deriv.symm).hasDerivWithinAt,
    fun u _ v _ => ((hder u v).2.2.1.congr_deriv (hder u v).2.2.1.deriv.symm).hasDerivWithinAt,
    ?_, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨huf, _, huB, _⟩ := hsq a ha u hu.1
    obtain ⟨hvf, _, hvB, _⟩ := hsq a ha v hv.1
    rw [hzero]
    refine (abs_integral_mul_le_of_square_bounds (hf u).aestronglyMeasurable
      (hf v).aestronglyMeasurable hb ⟨huf, huB⟩ ⟨hvf, hvB⟩ (by ring)).2
  · intro u hu v hv
    obtain ⟨_, hug, _, huB⟩ := hsq a ha u hu.1
    obtain ⟨hvf, _, hvB, _⟩ := hsq a ha v hv.1
    rw [(hder u v).1.deriv]
    refine (abs_integral_mul_le_of_square_bounds (hg u).aestronglyMeasurable
      (hf v).aestronglyMeasurable (sq_nonneg b) ⟨hug, huB⟩ ⟨hvf, hvB⟩ (by ring)).2
  · intro u hu v hv
    obtain ⟨huf, _, huB, _⟩ := hsq a ha u hu.1
    obtain ⟨_, hvg, _, hvB⟩ := hsq a ha v hv.1
    rw [(hder u v).2.1.deriv]
    refine (abs_integral_mul_le_of_square_bounds (hf u).aestronglyMeasurable
      (hg v).aestronglyMeasurable (sq_nonneg b) ⟨huf, huB⟩ ⟨hvg, hvB⟩ (by ring)).2
  · intro u hu v hv
    obtain ⟨_, hug, _, huB⟩ := hsq a ha u hu.1
    obtain ⟨_, hvg, _, hvB⟩ := hsq a ha v hv.1
    rw [(hder u v).2.2.1.deriv]
    refine (abs_integral_mul_le_of_square_bounds (hg u).aestronglyMeasurable
      (hg v).aestronglyMeasurable (pow_nonneg hb 3) ⟨hug, huB⟩ ⟨hvg, hvB⟩ (by ring)).2

end
end PathLaws
