/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P6MaximalTail.PathAbsMax
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P6MaximalTail.PathL1Max
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P6MaximalTail.EventuallyLinearBound
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P6MaximalTail.HasLinearEnvelope
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P6MaximalTail.EventuallyTwoSidedLinearBound
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P6MaximalTail.HasTwoSidedLinearEnvelope

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTailAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.VectorFiltration
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact

/-!
# Brownian maximum tails, exponential moments and linear growth

General Brownian estimates used in BI-2.2, BI-4.5, BI-4.6,
BI-4.8 and BI-5.2.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

/-- A bound on the absolute maximum is exactly a bound at every
time in the interval; the compact maximum used in BI-4.5. -/
theorem pathAbsMax_le_iff_provider
    (T : ℝ≥0) (w : C(ℝ≥0, ℝ)) (a : ℝ) :
    pathAbsMax T w ≤ a ↔
      ∀ u : ℝ≥0, u ≤ T → |w u| ≤ a := by
  -- Evaluation is bounded by the compact uniform norm.
  constructor
  · intro h u hu
    exact (ContinuousMap.norm_coe_le_norm (w.restrict (Icc 0 T))
      ⟨u, bot_le, hu⟩).trans h
  · intro h
    -- The interval contains zero, so its pointwise bound is nonnegative.
    have ha : 0 ≤ a := (abs_nonneg (w 0)).trans (h 0 (bot_le))
    exact (ContinuousMap.norm_le _ ha).2 (fun u => h u u.property.2)

/-- A bound on the coordinate-sum maximum is exactly a bound at
every time in the interval; the maximum used in BI-4.8. -/
theorem pathL1Max_le_iff_provider
    {ι : Type*} [Fintype ι]
    (T : ℝ≥0) (x : ι → ℝ)
    (w : ι → C(ℝ≥0, ℝ)) (a : ℝ) :
    pathL1Max T x w ≤ a ↔
      ∀ u : ℝ≥0, u ≤ T → ∑ i, |x i + w i u| ≤ a := by
  -- Continuity on the compact interval bounds the set of values.
  have hc : Continuous (fun u : ℝ≥0 => ∑ i, |x i + w i u|) := by
    fun_prop
  have hb := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddAbove_image hc.continuousOn
  have hn : ((fun u : ℝ≥0 => ∑ i, |x i + w i u|) '' Icc 0 T).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
  constructor
  · intro h u hu
    exact (le_csSup hb ⟨u, ⟨bot_le, hu⟩, rfl⟩).trans h
  · intro h
    exact csSup_le hn (by rintro _ ⟨u, hu, rfl⟩; exact h u hu.2)

/-- The maximum in BI-4.8 is bounded by the starting distance
and the sum of the coordinate maxima. -/
theorem pathL1Max_le_sum_pathAbsMax_provider
    {ι : Type*} [Fintype ι]
    (T : ℝ≥0) (x : ι → ℝ)
    (w : ι → C(ℝ≥0, ℝ)) :
    pathL1Max T x w ≤
      (∑ i, |x i|) + ∑ i, pathAbsMax T (w i) := by
  -- Apply the triangle inequality coordinatewise before taking the maximum.
  apply (pathL1Max_le_iff_provider T x w _).2
  intro u hu
  calc
    _ ≤ ∑ i, (|x i| + pathAbsMax T (w i)) :=
      Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans
        (add_le_add le_rfl ((pathAbsMax_le_iff_provider T (w i) _).1 le_rfl u hu))
    _ = _ := Finset.sum_add_distrib

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The absolute maximum has every linear exponential moment,
including at time zero; used in BI-4.5 and BI-5.2. -/
theorem brownian_exp_abs_max_moment_provider
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun u ω => B ω u) μ)
    (T : ℝ≥0) (b : ℝ) :
    Integrable
        (fun ω => Real.exp (b * pathAbsMax T (B ω))) μ ∧
      (∫ ω, Real.exp (b * pathAbsMax T (B ω)) ∂μ) ≤
        4 * Real.exp (b ^ 2 * (T : ℝ) / 2) := by
  have hm : AEMeasurable (fun ω => pathAbsMax T (B ω)) μ :=
    (ContinuousMap.continuous_restrict (Icc 0 T)).norm.measurable.comp_aemeasurable
      (brownian_continuousPath_aemeasurable μ B hB)
  have hf := (hm.const_mul b).exp
  by_cases hb : b ≤ 0
  · -- Nonpositive exponential parameters give a function bounded by one.
    have hle (ω : Ω) : Real.exp (b * pathAbsMax T (B ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb (norm_nonneg _))
    have hi : Integrable (fun ω => Real.exp (b * pathAbsMax T (B ω))) μ :=
      (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hle ω)
    refine ⟨hi, (integral_mono_ae hi (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall hle)).trans ?_⟩
    simpa only [integral_const, probReal_univ, one_smul] using
      (show (1 : ℝ) ≤ 4 * Real.exp (b ^ 2 * (T : ℝ) / 2) from by
        have he := Real.one_le_exp (show 0 ≤ b ^ 2 * (T : ℝ) / 2 by positivity)
        linarith only [he])
  have hbpos : 0 < b := lt_of_not_ge hb
  by_cases hT : T = 0
  · -- At time zero the maximum is zero almost surely.
    subst T
    have hz : ∀ᵐ ω ∂μ, pathAbsMax 0 (B ω) = 0 := by
      filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
      apply le_antisymm
      · apply (pathAbsMax_le_iff_provider 0 (B ω) 0).2
        intro u hu
        have : u = 0 := le_antisymm hu (bot_le)
        simp only [this, hω, abs_zero, le_refl]
      · exact norm_nonneg _
    have he : (fun ω => Real.exp (b * pathAbsMax 0 (B ω))) =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hz] with ω hω
      simp only [hω, mul_zero, Real.exp_zero]
    refine ⟨(integrable_const (1 : ℝ)).congr he.symm, ?_⟩
    rw [integral_congr_ae he]
    simp
  have hTpos : 0 < T := pos_iff_ne_zero.mpr hT
  obtain ⟨hgi, hg⟩ := brownian_terminal_exp_abs μ B hB T b
  have hgm : AEMeasurable (fun ω => Real.exp (b * |B ω T|)) μ := hgi.aemeasurable
  -- Reflection compares exponential tails after the increasing logarithmic change of level.
  have htail (a : ℝ) (ha : 0 < a) :
      μ {ω | a ≤ Real.exp (b * pathAbsMax T (B ω))} ≤
        2 * μ {ω | a ≤ Real.exp (b * |B ω T|)} := by
    by_cases ha1 : a ≤ 1
    · have hgall : {ω | a ≤ Real.exp (b * |B ω T|)} = univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact ha1.trans (Real.one_le_exp (mul_nonneg hbpos.le (abs_nonneg _)))
      rw [hgall, measure_univ]
      exact (prob_le_one).trans (by norm_num)
    · have hlog : 0 < Real.log a := Real.log_pos (lt_of_not_ge ha1)
      have heq (f : Ω → ℝ) :
          {ω | a ≤ Real.exp (b * f ω)} = {ω | Real.log a / b ≤ f ω} := by
        ext ω
        change a ≤ Real.exp (b * f ω) ↔ Real.log a / b ≤ f ω
        rw [← Real.log_le_iff_le_exp ha, div_le_iff₀ hbpos, mul_comm]
      rw [heq, heq]
      exact brownian_abs_max_le_two_terminal μ B hB T hTpos _ (div_pos hlog hbpos)
  obtain ⟨hi, hi_bound⟩ := integrable_le_two_of_tail μ _ _ hf hgm
    (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _) htail hgi
  exact ⟨hi, hi_bound.trans (by linarith only [hg])⟩

/-- Reflection gives the absolute-maximum Gaussian tail used
in BI-2.2 and BI-4.5. -/
theorem brownian_abs_max_tail_le_provider
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → C(ℝ≥0, ℝ))
    (hB : IsBrownianReal (fun u ω => B ω u) μ)
    (T : ℝ≥0) (hT : 0 < T)
    (a : ℝ) (ha : 0 < a) :
    μ {ω | a ≤ pathAbsMax T (B ω)} ≤
      ENNReal.ofReal
        (4 * Real.exp (-(a ^ 2) / (2 * (T : ℝ)))) := by
  -- Reflection reduces the maximum tail to twice the absolute terminal tail.
  have ht : (0 : ℝ) < T := hT
  obtain ⟨hi, hm⟩ := brownian_terminal_exp_abs μ B hB T (a / T)
  have hc := measure_ge_le_exp_mul_mgf (μ := μ)
    (X := fun ω => |B ω T|) a (div_nonneg ha.le ht.le) hi
  have hreal : μ.real {ω | a ≤ |B ω T|} ≤
      2 * Real.exp (-(a ^ 2) / (2 * (T : ℝ))) := by
    calc
      _ ≤ Real.exp (-(a / (T : ℝ)) * a) *
          (2 * Real.exp ((a / (T : ℝ)) ^ 2 * (T : ℝ) / 2)) :=
        hc.trans (mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _))
      _ = _ := by
        rw [← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add]
        congr 2
        field_simp
        ring
  have hterminal : μ {ω | a ≤ |B ω T|} ≤
      ENNReal.ofReal (2 * Real.exp (-(a ^ 2) / (2 * (T : ℝ)))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  calc
    _ ≤ 2 * μ {ω | a ≤ |B ω T|} :=
      brownian_abs_max_le_two_terminal μ B hB T hT a ha
    _ ≤ 2 * ENNReal.ofReal (2 * Real.exp (-(a ^ 2) / (2 * (T : ℝ)))) :=
      mul_le_mul' le_rfl hterminal
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

/-- Finitely many Brownian coordinates have exponential maximum
moments uniformly over their starts. Coordinate independence is
unnecessary. Used in BI-4.5, BI-4.6, BI-4.8 and BI-5.2. -/
theorem brownian_exp_l1_max_moment_provider
    {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ι → Ω → C(ℝ≥0, ℝ))
    (hB : ∀ i, IsBrownianReal (fun u ω => B i ω u) μ)
    (T : ℝ≥0) (b : ℝ) (x : ι → ℝ) :
    Integrable
        (fun ω =>
          Real.exp (b * pathL1Max T x (fun i => B i ω))) μ ∧
      (∫ ω,
        Real.exp (b * pathL1Max T x (fun i => B i ω)) ∂μ) ≤
        4 *
          Real.exp
            (((Fintype.card ι : ℝ) * b) ^ 2 *
              (T : ℝ) / 2) *
          Real.exp (|b| * ∑ i, |x i|) := by
  -- Bundle the continuous coordinate sum to obtain measurability of its maximum.
  let S (ω : Ω) : C(ℝ≥0, ℝ) :=
    ⟨fun u => ∑ i, |x i + B i ω u|, by fun_prop⟩
  have hs0 (ω : Ω) (u : ℝ≥0) : 0 ≤ S ω u := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmax (ω : Ω) : pathL1Max T x (fun i => B i ω) = pathAbsMax T (S ω) := by
    apply le_antisymm
    · apply (pathL1Max_le_iff_provider T x _ _).2
      intro u hu
      have h := (pathAbsMax_le_iff_provider T (S ω) _).1 le_rfl u hu
      rwa [abs_of_nonneg (hs0 ω u)] at h
    · apply (pathAbsMax_le_iff_provider T (S ω) _).2
      intro u hu
      rw [abs_of_nonneg (hs0 ω u)]
      exact (pathL1Max_le_iff_provider T x _ _).1 le_rfl u hu
  have hSm : AEMeasurable S μ := by
    have he (u : ℝ≥0) : AEMeasurable (fun ω => S ω u) μ := by
      change AEMeasurable (fun ω => ∑ i, |x i + B i ω u|) μ
      apply Finset.aemeasurable_fun_sum
      intro i _
      simpa only [Real.norm_eq_abs] using
        ((hB i).toIsPreBrownianReal.aemeasurable u).const_add (x i) |>.norm
    exact aemeasurable_continuousMap_of_eval he
  have hfm : AEMeasurable
      (fun ω => Real.exp (b * pathL1Max T x (fun i => B i ω))) μ := by
    simp_rw [hmax]
    exact (((ContinuousMap.continuous_restrict (Icc 0 T)).norm.measurable
      |>.comp_aemeasurable hSm).const_mul b).exp
  rcases isEmpty_or_nonempty ι with hempty | hne
  · -- The maximum over no coordinates is zero.
    have hz (ω : Ω) : pathL1Max T x (fun i => B i ω) = 0 := by
      rw [hmax]
      apply le_antisymm
      · apply (pathAbsMax_le_iff_provider T (S ω) 0).2
        intro u _
        simp [S]
      · exact norm_nonneg _
    simp_rw [hz]
    simp
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := Real.exp (|b| * ∑ i, |x i|)
  let q : ℝ := 4 * Real.exp (((Fintype.card ι : ℝ) * b) ^ 2 * (T : ℝ) / 2)
  let f (i : ι) (ω : Ω) : ℝ :=
    Real.exp (((Fintype.card ι : ℝ) * |b|) * pathAbsMax T (B i ω))
  have hfi (i : ι) : Integrable (f i) μ :=
    (brownian_exp_abs_max_moment_provider μ (B i) (hB i) T _).1
  have hfb (i : ι) : (∫ ω, f i ω ∂μ) ≤ q := by
    have h := (brownian_exp_abs_max_moment_provider μ (B i) (hB i) T
      ((Fintype.card ι : ℝ) * |b|)).2
    simpa only [f, q, mul_pow, sq_abs] using h
  let g (ω : Ω) : ℝ := c * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, f i ω)
  have hgi : Integrable g μ :=
    ((integrable_finsetSum _ fun i _ => hfi i).const_mul _).const_mul c
  have hbound (ω : Ω) :
      Real.exp (b * pathL1Max T x (fun i => B i ω)) ≤ g ω := by
    have hl0 : 0 ≤ pathL1Max T x (fun i => B i ω) := by
      rw [hmax]; exact norm_nonneg _
    have hl := pathL1Max_le_sum_pathAbsMax_provider T x (fun i => B i ω)
    calc
      _ ≤ Real.exp (|b| * ((∑ i, |x i|) + ∑ i, pathAbsMax T (B i ω))) :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self b) hl0).trans
          (mul_le_mul_of_nonneg_left hl (abs_nonneg b)))
      _ = c * Real.exp (∑ i, |b| * pathAbsMax T (B i ω)) := by
        dsimp only [c]
        rw [mul_add, Real.exp_add, ← Finset.mul_sum]
      _ ≤ g ω := by
        have hj := exp_sum_le_average (fun i => |b| * pathAbsMax T (B i ω))
        simpa only [g, f, mul_assoc] using
          mul_le_mul_of_nonneg_left hj (Real.exp_nonneg (|b| * ∑ i, |x i|))
  have hi : Integrable (fun ω => Real.exp (b * pathL1Max T x (fun i => B i ω))) μ :=
    hgi.mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hbound ω)
  refine ⟨hi, (integral_mono_ae hi hgi (Filter.Eventually.of_forall hbound)).trans ?_⟩
  calc
    (∫ ω, g ω ∂μ) = c * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ∫ ω, f i ω ∂μ) := by
      rw [integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ => hfi i]
    _ ≤ c * ((Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, q) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hfb i)
          (inv_nonneg.mpr hn.le)) (Real.exp_nonneg _)
    _ = q * c := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc (Fintype.card ι : ℝ)⁻¹, inv_mul_cancel₀ hn.ne', one_mul, mul_comm]

/-- Standard vector Brownian endpoints have a uniform absolute-sum exponential
moment, with no coordinate independence assumption. This is the finite-coordinate
bound used in [BI-4.5], [BI-4.6] and [BI-4.8], including an empty family. -/
theorem brownian_endpoint_exp_sum_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (b : ℝ) :
    Integrable (fun w => Real.exp (b * ∑ i, |w i q|)) μ ∧
    (∫ w, Real.exp (b * ∑ i, |w i q|) ∂μ) ≤
      2 * Real.exp ((T : ℝ) * ((Fintype.card ι : ℝ) * b) ^ 2 / 2) := by
  classical
  let := hB.probability
  rcases isEmpty_or_nonempty ι with _ | _
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero,
      integral_const, probReal_univ, one_smul, Fintype.card_eq_zero, Nat.cast_zero,
      zero_mul, zero_pow two_ne_zero, zero_div]
    exact ⟨integrable_const _, by norm_num⟩
  -- The finite-coordinate exponential bound gives the uniform moment constant.
  let a : ℝ := (Fintype.card ι : ℝ) * b
  let K : ℝ := 2 * Real.exp ((T : ℝ) * a ^ 2 / 2)
  have hfi (i : ι) : Integrable (fun w => Real.exp (a * |w i q|)) μ :=
    (hB.hasLaw_coordinate ⟨q, hq⟩ i).integrable_comp
      (GaussianAnalysis.integral_exp_mul_abs_gaussianReal_le q a).1
  have hfb (i : ι) : (∫ w, Real.exp (a * |w i q|) ∂μ) ≤ K := by
    have he : (∫ w, Real.exp (a * |w i q|) ∂μ) =
        ∫ z : ℝ, Real.exp (a * |z|) ∂gaussianReal 0 q := by
      convert! (hB.hasLaw_coordinate ⟨q, hq⟩ i).integral_comp
        (f := fun z : ℝ => Real.exp (a * |z|)) (by fun_prop) using 1
    rw [he]
    exact (GaussianAnalysis.integral_exp_mul_abs_gaussianReal_le q a).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hq)
          (sq_nonneg a)) (by norm_num))) (by norm_num))
  -- The finite Jensen bound supplies integrability and the numerical bound together.
  have hm : AEMeasurable (fun w => Real.exp (b * ∑ i, |w i q|)) μ := by
    have hc (i : ι) : AEMeasurable (fun w => w i q) μ :=
      (hB.hasLaw_coordinate ⟨q, hq⟩ i).aemeasurable
    exact ((Finset.aemeasurable_fun_sum _ fun i _ => by
      simpa only [Real.norm_eq_abs] using (hc i).norm).const_mul b).exp
  have hpoint (w : ι → C(ℝ≥0, ℝ)) : Real.exp (b * ∑ i, |w i q|) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.exp (a * |w i q|) := by
    rw [Finset.mul_sum]
    simpa only [a, mul_assoc] using exp_sum_le_average (fun i => b * |w i q|)
  have hsum := (integrable_finsetSum Finset.univ fun i _ => hfi i).const_mul
    (Fintype.card ι : ℝ)⁻¹
  have hi : Integrable (fun w => Real.exp (b * ∑ i, |w i q|)) μ :=
    hsum.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hpoint w)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ w, (Fintype.card ι : ℝ)⁻¹ * ∑ i, Real.exp (a * |w i q|) ∂μ := by
      exact integral_mono hi hsum hpoint
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∫ w, Real.exp (a * |w i q|) ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hfi i]
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, K :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hfb i) (by positivity)
    _ = K := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

private theorem linearEnvelope_of_eventually
    {ι : Type*} [Finite ι] (w : ι → C(ℝ≥0, ℝ)) (a : ℝ)
    (ha : 0 ≤ a) (h : EventuallyLinearBound w a) : HasLinearEnvelope w a := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨R, hR⟩ := h
  -- Compactness bounds the initial segment uniformly over the finite family.
  let A := ∑ i, pathAbsMax R (w i)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨A, hA, fun i u => ?_⟩
  by_cases hu : R ≤ u
  · exact (hR i u hu).trans (le_add_of_nonneg_left hA)
  · have hi : pathAbsMax R (w i) ≤ A :=
      Finset.single_le_sum (fun j _ => norm_nonneg (w j |>.restrict (Icc 0 R)))
        (Finset.mem_univ i)
    exact ((pathAbsMax_le_iff_provider R (w i) _).1 le_rfl u (le_of_not_ge hu)).trans
      (hi.trans (le_add_of_nonneg_right (mul_nonneg ha u.coe_nonneg)))

/-- On one common event, finitely many Brownian paths eventually
lie below every positive linear slope and admit global linear
envelopes; the one-sided growth input to BI-2.2. -/
theorem brownian_ae_linear_growth_provider
    {ι : Type*} [Finite ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ι → Ω → C(ℝ≥0, ℝ))
    (hB : ∀ i, IsBrownianReal (fun u ω => B i ω u) μ) :
    ∀ᵐ ω ∂μ, ∀ a : ℝ, 0 < a →
      EventuallyLinearBound (fun i => B i ω) a ∧
      HasLinearEnvelope (fun i => B i ω) a := by
  -- Gaussian maximum tails are summable at integer times for every fixed positive slope.
  have hgrid (i : ι) (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      pathAbsMax (n + 1) (B i ω) <
        (1 / ((k : ℝ) + 1) / 2) * ((n : ℝ) + 1) := by
    let c : ℝ := 1 / ((k : ℝ) + 1) / 2
    have hc : 0 < c := by dsimp only [c]; positivity
    let E (n : ℕ) : Set Ω :=
      {ω | c * ((n : ℝ) + 1) ≤ pathAbsMax (n + 1) (B i ω)}
    have ht (n : ℕ) : μ (E n) ≤ ENNReal.ofReal
        (4 * Real.exp (-(c ^ 2) * ((n : ℝ) + 1) / 2)) := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h := brownian_abs_max_tail_le_provider μ (B i) (hB i) (n + 1)
        (by positivity) (c * ((n : ℝ) + 1)) (mul_pos hc hn)
      convert h using 1
      congr 2
      push_cast
      field_simp
    have hs : Summable (fun n : ℕ => 4 * Real.exp (-(c ^ 2) * ((n : ℝ) + 1) / 2)) := by
      have h := (Real.summable_exp_nat_mul_iff.mpr
        (show -(c ^ 2) / 2 < 0 by nlinarith only [sq_pos_of_pos hc])).mul_left
          (4 * Real.exp (-(c ^ 2) / 2))
      convert h using 1
      ext n
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hsum : (∑' n, μ (E n)) ≠ ∞ :=
      (lt_of_le_of_lt (tsum_le_tsum ht) hs.tsum_ofReal_lt_top).ne
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    exact hω.mono fun n hn => lt_of_not_ge hn
  -- Countably many slopes and finitely many coordinates share one probability-one event.
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ i : ι, ∀ᶠ n : ℕ in Filter.atTop,
      pathAbsMax (n + 1) (B i ω) <
        (1 / ((k : ℝ) + 1) / 2) * ((n : ℝ) + 1) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun i => hgrid i k
  filter_upwards [hall] with ω hω
  intro a ha
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha
  have he := Filter.eventually_all.2 (hω k)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 he
  have hlin : EventuallyLinearBound (fun i => B i ω) a := by
    refine ⟨(N + 1 : ℕ), fun i u hu => ?_⟩
    have huR : (N : ℝ) + 1 ≤ u := by exact_mod_cast hu
    have hu1 : (1 : ℝ) ≤ u := by linarith only [huR, Nat.cast_nonneg (α := ℝ) N]
    have hfloor : N ≤ ⌊(u : ℝ)⌋₊ :=
      (Nat.le_floor_iff u.coe_nonneg).2 (by linarith only [huR])
    have humax : u ≤ (⌊(u : ℝ)⌋₊ : ℝ≥0) + 1 := by
      exact_mod_cast (Nat.lt_floor_add_one (u : ℝ)).le
    have hval := (pathAbsMax_le_iff_provider (⌊(u : ℝ)⌋₊ + 1) (B i ω) _).1
      le_rfl u humax
    have hsmall := hN ⌊(u : ℝ)⌋₊ hfloor i
    have hc0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hfl := Nat.floor_le u.coe_nonneg
    calc
      |B i ω u| ≤ pathAbsMax (⌊(u : ℝ)⌋₊ + 1) (B i ω) := hval
      _ ≤ (1 / ((k : ℝ) + 1) / 2) * ((⌊(u : ℝ)⌋₊ : ℝ) + 1) := hsmall.le
      _ ≤ (1 / ((k : ℝ) + 1)) * (u : ℝ) := by
        nlinarith only [mul_nonneg hc0 (sub_nonneg.mpr hfl),
          mul_nonneg hc0 (sub_nonneg.mpr hu1)]
      _ ≤ a * (u : ℝ) := mul_le_mul_of_nonneg_right hk.le u.coe_nonneg
  exact ⟨hlin, linearEnvelope_of_eventually _ a ha.le hlin⟩

/-- The two Brownian half-lines admit one common eventual bound
and global envelope, simultaneously for a finite family. This is
the two-sided growth input to BI-2.2; independence is unnecessary. -/
theorem brownian_two_sided_ae_linear_growth_provider
    {ι : Type*} [Finite ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ι → Ω → C(ℝ, ℝ))
    (hpos : ∀ i,
      IsBrownianReal (fun u ω => B i ω (u : ℝ)) μ)
    (hneg : ∀ i,
      IsBrownianReal (fun u ω => B i ω (-(u : ℝ))) μ) :
    ∀ᵐ ω ∂μ, ∀ a : ℝ, 0 < a →
      EventuallyTwoSidedLinearBound (fun i => B i ω) a ∧
      HasTwoSidedLinearEnvelope (fun i => B i ω) a := by
  let P (i : ι) (ω : Ω) : C(ℝ≥0, ℝ) :=
    ⟨fun u => B i ω (u : ℝ), (B i ω).continuous.comp NNReal.continuous_coe⟩
  let N (i : ι) (ω : Ω) : C(ℝ≥0, ℝ) :=
    ⟨fun u => B i ω (-(u : ℝ)),
      (B i ω).continuous.comp NNReal.continuous_coe.neg⟩
  -- Both half-lines share the intersection of their probability-one growth events.
  filter_upwards [brownian_ae_linear_growth_provider μ P hpos,
    brownian_ae_linear_growth_provider μ N hneg] with ω hp hn
  intro a ha
  obtain ⟨⟨Rp, hRp⟩, ⟨Ap, hAp, hpA⟩⟩ := hp a ha
  obtain ⟨⟨Rn, hRn⟩, ⟨An, hAn, hnA⟩⟩ := hn a ha
  constructor
  · -- The larger threshold works on both half-lines and for all coordinates.
    refine ⟨max Rp Rn, fun i y hy => ?_⟩
    by_cases hy0 : 0 ≤ y
    · let u : ℝ≥0 := ⟨y, hy0⟩
      have hru : Rp ≤ u := by
        change (Rp : ℝ) ≤ y
        exact (show (Rp : ℝ) ≤ (max Rp Rn : ℝ≥0) from
          NNReal.coe_le_coe.mpr (le_max_left _ _)).trans
            (by simpa only [abs_of_nonneg hy0] using hy)
      have h := hRp i u hru
      change |B i ω y| ≤ a * y at h
      simpa only [abs_of_nonneg hy0] using h
    · have hy0' : y ≤ 0 := le_of_not_ge hy0
      let u : ℝ≥0 := ⟨-y, neg_nonneg.mpr hy0'⟩
      have hru : Rn ≤ u := by
        change (Rn : ℝ) ≤ -y
        exact (show (Rn : ℝ) ≤ (max Rp Rn : ℝ≥0) from
          NNReal.coe_le_coe.mpr (le_max_right _ _)).trans
            (by simpa only [abs_of_nonpos hy0'] using hy)
      have h := hRn i u hru
      change |B i ω (- -y)| ≤ a * (-y) at h
      simpa only [neg_neg, abs_of_nonpos hy0'] using h
  · -- Add the nonnegative intercepts to obtain a shared global envelope.
    refine ⟨Ap + An, add_nonneg hAp hAn, fun i y => ?_⟩
    by_cases hy0 : 0 ≤ y
    · have h := hpA i ⟨y, hy0⟩
      change |B i ω y| ≤ Ap + a * y at h
      rw [abs_of_nonneg hy0]
      linarith only [h, hAn]
    · have hy0' : y ≤ 0 := le_of_not_ge hy0
      have h := hnA i ⟨-y, neg_nonneg.mpr hy0'⟩
      change |B i ω (- -y)| ≤ An + a * (-y) at h
      rw [neg_neg] at h
      rw [abs_of_nonpos hy0']
      linarith only [h, hAp]

end PathLaws
