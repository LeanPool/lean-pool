/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Common.Potential.SmoothCutoff
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compact support and local integrability estimates
-/

public section

open MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace PLaplace

/-- Local Lᵖ membership restricts to Lᵖ on compact subsets inside the domain. -/
theorem memLp_of_isCompact {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r} {f : (Fin n → ℝ) → F}
    (hf : MemLpLoc Q r hr f) {L : Set (Fin n → ℝ)} (hL : IsCompact L)
    (hLQ : L ⊆ (Q : Set (Fin n → ℝ))) :
    MemLp f (ENNReal.ofReal r) (volume.restrict L) := by
  obtain ⟨V, hLV, hVc, hVQ⟩ := PLaplace.exists_open_between_compact_and_open hL hLQ
  exact (hf V hVc hVQ).mono_measure (Measure.restrict_mono hLV le_rfl)

/-- Lᵖ membership on a set restricts to every subset. -/
theorem memLp_of_restrict {n : ℕ} {E : Type*} [NormedAddCommGroup E] {P : ℝ≥0∞}
    {f : (Fin n → ℝ) → E} {s : Set (Fin n → ℝ)} (hs : MeasurableSet s)
    (hf : MemLp f P (volume.restrict s)) (h0 : ∀ x, x ∉ s → f x = 0) : MemLp f P volume := by
  have h : s.indicator f = f := Set.indicator_eq_self.2 (Function.support_subset_iff'.2 h0)
  rw [← h]
  exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 hf

/-- A function that is Lᵖ on a measurable set and vanishes off that set is Lᵖ on any restriction. -/
theorem memLp_of_vanish {n : ℕ} {F : Type*} [NormedAddCommGroup F] (S : Set (Fin n → ℝ))
    {q : ℝ≥0∞} {f : (Fin n → ℝ) → F} {K : Set (Fin n → ℝ)} (hK : MeasurableSet K)
    (hf : MemLp f q (volume.restrict K)) (h0 : ∀ x, x ∉ K → f x = 0) :
    MemLp f q (volume.restrict S) := by
  have e : K.indicator f = f := Set.indicator_eq_self.2 fun x hx => by
    by_contra h
    exact hx (h0 x h)
  rw [← e]
  exact ((memLp_indicator_iff_restrict hK.nullMeasurableSet).2 hf).restrict S

/-- Multiplying by a continuous function supported on an interior compact set preserves
integrability there. -/
theorem integrable_mul_of_tsupport {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ}
    (hu : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) → IntegrableOn u L)
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfQ : tsupport f ⊆ (Q : Set (Fin n → ℝ))) :
    Integrable (fun x => u x * f x) (volume.restrict (Q : Set (Fin n → ℝ))) := by
  have h1 : IntegrableOn (fun x => u x * f x) (tsupport f) :=
    (hu _ hfc.isCompact hfQ).mul_continuousOn hf.continuousOn hfc.isCompact
  exact h1.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx.2, mul_zero]

/-- The Euclidean length of an Lᵖ vector field is in Lᵖ. -/
theorem memLp_len {n : ℕ} {μ : Measure (Fin n → ℝ)} {q : ℝ≥0∞}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : MemLp F q μ) : MemLp (fun y => len (F y)) q μ := by
  have h := ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp_memLp' hF).norm
  refine h.congr_norm (PLaplace.continuous_len.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_norm, Real.norm_of_nonneg (PLaplace.len_nonneg _)]
  exact PLaplace.norm_symm_eq_len _

/-- Real powers in the specified exponent range are integrable where the base has a positive lower
bound. -/
theorem integrableOn_rpow {n : ℕ} {K : Set (Fin n → ℝ)} (hK : volume K ≠ ⊤) {p e δ : ℝ}
    (hp : 0 < p) (he : 0 ≤ e) (hep : e ≤ p) (hδ : 0 < δ) {v : (Fin n → ℝ) → ℝ}
    (hv : MemLp v (ENNReal.ofReal p) (volume.restrict K))
    (hv0 : ∀ᵐ y ∂(volume.restrict K), 0 ≤ v y) :
    IntegrableOn (fun y => (v y + δ) ^ e) K := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK
  have hU : MemLp (fun y => v y + δ) (ENNReal.ofReal p) (volume.restrict K) :=
    hv.add (memLp_const δ)
  have hUp : Integrable (fun y => ‖v y + δ‖ ^ p) (volume.restrict K) := by
    have := hU.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp.le] at this
  change Integrable _ (volume.restrict K)
  refine (hUp.add (integrable_const 1)).mono' ?_ ?_
  · exact ((hv.aestronglyMeasurable.aemeasurable.add_const δ).pow_const e).aestronglyMeasurable
  · filter_upwards [hv0] with y hy
    have hU0 : 0 < v y + δ := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hU0.le _)]
    change (v y + δ) ^ e ≤ ‖v y + δ‖ ^ p + 1
    rw [Real.norm_of_nonneg hU0.le]
    rcases le_total (v y + δ) 1 with h1 | h1
    · have : (v y + δ) ^ e ≤ 1 := Real.rpow_le_one hU0.le h1 he
      linarith [Real.rpow_nonneg hU0.le p]
    · have : (v y + δ) ^ e ≤ (v y + δ) ^ p := Real.rpow_le_rpow_of_exponent_le h1 hep
      linarith

/-- Almost-everywhere strong measurability on a measurable set extends by zero. -/
theorem aestronglyMeasurable_of_vanish {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : (Fin n → ℝ) → F} {K : Set (Fin n → ℝ)} (hK : MeasurableSet K)
    (hf : AEStronglyMeasurable f (volume.restrict K)) (h0 : ∀ x, x ∉ K → f x = 0) :
    AEStronglyMeasurable f volume := by
  have e : K.indicator f = f := Set.indicator_eq_self.2 fun x hx => by
    by_contra h
    exact hx (h0 x h)
  rw [← e]
  exact (aestronglyMeasurable_indicator_iff hK).2 hf

/-- Measurable-set pasting preserves almost-everywhere strong measurability. -/
theorem aestronglyMeasurable_ite {n : ℕ} {μ : Measure (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hv : AEStronglyMeasurable v μ)
    (hG : AEStronglyMeasurable G μ) (k : ℝ) :
    AEStronglyMeasurable (fun y => if k < v y then G y else 0) μ := by
  refine ⟨fun y => if k < hv.mk v y then hG.mk G y else 0,
    StronglyMeasurable.ite (measurableSet_lt measurable_const hv.stronglyMeasurable_mk.measurable)
      hG.stronglyMeasurable_mk stronglyMeasurable_const, ?_⟩
  filter_upwards [hv.ae_eq_mk, hG.ae_eq_mk] with y h1 h2
  simp only [h1, h2]

/-- The Lᵖ seminorm of a nonnegative function is the 1/p power of the integral of its p-th power. -/
theorem eLpNorm_eq_integral {n : ℕ} {μ : Measure (Fin n → ℝ)} {p : ℝ} (hp : 0 < p)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) (h0 : ∀ y, 0 ≤ f y) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ y, f y ^ p ∂μ) ^ (1 / p)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div]
  congr 3
  funext y
  rw [Real.norm_of_nonneg (h0 y)]

/-- A continuous function on the ambient space is Lᵖ on a set with compact closure. -/
theorem memLp_of_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    {V : TopologicalSpace.Opens (Fin n → ℝ)} (hV : IsCompact (closure (V : Set (Fin n → ℝ))))
    (q : ENNReal) : MemLp f q (volume.restrict (V : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hV.measure_lt_top).ne
  obtain ⟨C, hC⟩ := hV.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' V.isOpen.measurableSet).2 (ae_of_all _ fun x hx => hC x (subset_closure hx)))

/-- A locally Lᵖ function with p at least one is locally integrable. -/
theorem locallyIntegrableOn_of_memLpLoc {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r} {f : (Fin n → ℝ) → F}
    (hf : MemLpLoc Ω r hr f) : LocallyIntegrableOn f (Ω : Set (Fin n → ℝ)) volume := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  have hcl : closure (Metric.ball x (ε / 2)) ⊆ (Ω : Set (Fin n → ℝ)) :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
  have hcc : IsCompact (closure (Metric.ball x (ε / 2))) :=
    (isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have h := hf ⟨Metric.ball x (ε / 2), Metric.isOpen_ball⟩ hcc hcl
  refine ⟨Metric.ball x (ε / 2),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hε)), ?_⟩
  have : IsFiniteMeasure (volume.restrict (Metric.ball x (ε / 2))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact h.integrable (by simpa using ENNReal.ofReal_le_ofReal hr)

/-- Hölder's inequality bounds the L¹ seminorm of a coordinate dot product. -/
theorem eLpNorm_dot_le {n : ℕ} {μ : Measure (Fin n → ℝ)} {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 1] {B D : (Fin n → ℝ) → (Fin n → ℝ)}
    (hB : AEStronglyMeasurable B μ) (hD : AEStronglyMeasurable D μ) :
    eLpNorm (fun x => dot (B x) (D x)) 1 μ ≤
      ((n : ℝ≥0) : ℝ≥0∞) * eLpNorm B p μ * eLpNorm D q μ :=
  eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a d : Fin n → ℝ => dot a d) (n : ℝ≥0)
    PLaplace.continuous_dot hB hD (Eventually.of_forall fun x => by
      simpa using PLaplace.norm_dot_le (B x) (D x))

/-- The dot product of fields in conjugate Lᵖ spaces is integrable. -/
theorem integrable_dot {n : ℕ} {μ : Measure (Fin n → ℝ)} {p q : ENNReal}
    [ENNReal.HolderTriple q p 1] {B D : (Fin n → ℝ) → (Fin n → ℝ)} (hB : MemLp B q μ)
    (hD : MemLp D p μ) : Integrable (fun x => dot (B x) (D x)) μ :=
  memLp_one_iff_integrable.1 (MemLp.of_bilin (fun a d : Fin n → ℝ => dot a d) (n : NNReal) hB hD
    PLaplace.continuous_dot (Eventually.of_forall fun x => by
      rw [← NNReal.coe_le_coe]
      push_cast
      exact PLaplace.norm_dot_le _ _))

/-- The p-power integral of the coordinate gradient length is the corresponding Sobolev gradient
norm power. -/
theorem integral_len_rpow {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace B p) :
    ∫ x in (B : Set (Fin n → ℝ)), len ((EuclideanSpace.equiv (Fin n) ℝ) (w.grad x)) ^ p =
      ‖w.grad‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have h := (Lp.memLp w.grad).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at h
  simp only [PLaplace.len_equiv]
  have hI : 0 ≤ ∫ x in (B : Set (Fin n → ℝ)), ‖w.grad x‖ ^ p :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_mul hI,
    inv_mul_cancel₀ hp0.ne', Real.rpow_one]

/-- An almost-everywhere order between continuous functions on an open set holds pointwise there. -/
theorem le_of_ae_le {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U) {f g : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hfg : ∀ᵐ y ∂(volume.restrict U), f y ≤ g y) : ∀ y ∈ U, f y ≤ g y := by
  intro y hy
  by_contra hlt
  push Not at hlt
  have hV : IsOpen (U ∩ (fun z => f z - g z) ⁻¹' Set.Ioi 0) :=
    (hf.sub hg).isOpen_inter_preimage hU isOpen_Ioi
  have hpos : 0 < volume (U ∩ (fun z => f z - g z) ⁻¹' Set.Ioi 0) :=
    hV.measure_pos volume ⟨y, hy, sub_pos.2 hlt⟩
  have hnull : volume (U ∩ (fun z => f z - g z) ⁻¹' Set.Ioi 0) = 0 := by
    rw [ae_restrict_iff' hU.measurableSet, ae_iff] at hfg
    refine measure_mono_null (fun z hz => ?_) hfg
    have h2 : 0 < f z - g z := hz.2
    simp only [Set.mem_ofPred_eq, not_imp, not_le]
    exact ⟨hz.1, sub_pos.1 h2⟩
  exact hpos.ne' hnull

/-- The squared negative part controls a lower bound for the integral over any measurable subset. -/
theorem setIntegral_ge_negPart_sq_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hm : Integrable (fun x => max (-f x) 0 ^ 2) μ)
    {s : Set α} (hs : MeasurableSet s) {δ : ℝ} (hδ : 0 < δ) :
    -(δ * μ.real Set.univ + (∫ x, max (-f x) 0 ^ 2 ∂μ) / δ) ≤ ∫ x in s, f x ∂μ := by
  rw [← integral_indicator hs]
  have hb : Integrable (fun x => -(δ + max (-f x) 0 ^ 2 / δ)) μ :=
    ((integrable_const δ).add (hm.div_const δ)).neg
  have e : ∫ x, -(δ + max (-f x) 0 ^ 2 / δ) ∂μ =
      -(δ * μ.real Set.univ + (∫ x, max (-f x) 0 ^ 2 ∂μ) / δ) := by
    rw [integral_neg, integral_add (integrable_const _) (hm.div_const _), integral_const,
      integral_div, smul_eq_mul]
    ring
  rw [← e]
  refine integral_mono hb (hf.indicator hs) fun x => ?_
  set m := max (-f x) 0 with hmdef
  have hm0 : 0 ≤ m := le_max_right _ _
  have hfm : -m ≤ f x := by have := le_max_left (-f x) 0; linarith
  have key : m ≤ δ + m ^ 2 / δ := by
    have e2 : δ + m ^ 2 / δ = (δ * δ + m ^ 2) / δ := by
      rw [add_div, mul_div_cancel_right₀ _ hδ.ne']
    rw [e2, le_div_iff₀ hδ]
    nlinarith [sq_nonneg (m - δ), mul_nonneg hm0 hδ.le]
  have hq : 0 ≤ m ^ 2 / δ := by positivity
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    linarith
  · rw [Set.indicator_of_notMem hx]
    linarith

/-- A locally Lᵖ function with p at least one is integrable on compact subsets of its domain. -/
theorem integrableOn_of_isCompact {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r} {f : (Fin n → ℝ) → F}
    (hf : MemLpLoc Q r hr f) {L : Set (Fin n → ℝ)} (hL : IsCompact L)
    (hLQ : L ⊆ (Q : Set (Fin n → ℝ))) : IntegrableOn f L := by
  have h := memLp_of_isCompact hf hL hLQ
  have : IsFiniteMeasure (volume.restrict L) :=
    isFiniteMeasure_restrict.2 hL.measure_lt_top.ne
  exact h.integrable (by simpa using ENNReal.ofReal_le_ofReal hr)


open Set in
/-- A nonnegative eventual pointwise limit inherits an upper bound on its integrals. -/
theorem fatou_comparison {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → ℝ} {a : Ici (1 : ℝ) → α → ℝ} {d : ℝ}
    (ha : ∀ N, Integrable (a N) μ) (ha0 : ∀ N, 0 ≤ᵐ[μ] a N)
    (hA0 : 0 ≤ᵐ[μ] A) (he : ∀ᵐ x ∂μ, ∀ᶠ N in atTop, a N x = A x)
    (hl : Tendsto (fun N => ∫ x, a N x ∂μ) atTop (𝓝 d)) :
    Integrable A μ ∧ ∫ x, A x ∂μ ≤ d := by
  have hAm : AEStronglyMeasurable A μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (ha N).aestronglyMeasurable)
      (he.mono fun _ hx => tendsto_const_nhds.congr' (hx.mono fun _ h => h.symm))
  have hd0 : 0 ≤ d := ge_of_tendsto' hl fun N => integral_nonneg_of_ae (ha0 N)
  have he' : (fun x => liminf (fun N => ENNReal.ofReal (a N x)) atTop)
      =ᵐ[μ] (fun x => ENNReal.ofReal (A x)) :=
    he.mono fun x hx => (tendsto_const_nhds.congr' (hx.mono fun _ h => congrArg ENNReal.ofReal
        h.symm)).liminf_eq
  have hfat := lintegral_liminf_le' (μ := μ) (u := (atTop : Filter (Ici (1 : ℝ))))
    (f := fun N x => ENNReal.ofReal (a N x)) (fun N => (ha N).aemeasurable.ennreal_ofReal)
  have hu : ∫⁻ x, ENNReal.ofReal (A x) ∂μ ≤ ENNReal.ofReal d := by
    refine (lintegral_congr_ae he'.symm).trans_le (hfat.trans_eq ?_)
    have heq (N : Ici (1 : ℝ)) : (∫⁻ x, ENNReal.ofReal (a N x) ∂μ) =
        ENNReal.ofReal (∫ x, a N x ∂μ) := (ofReal_integral_eq_lintegral_ofReal (ha N) (ha0 N)).symm
    simp_rw [heq]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl).liminf_eq
  have hAi : Integrable A μ :=
    ⟨hAm, (hasFiniteIntegral_iff_ofReal hA0).2 (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hAi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hAi hA0] at hu
  exact (ENNReal.ofReal_le_ofReal_iff hd0).1 hu
end PLaplace
