/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Queues.Basic
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOneLevel.Basic
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.BottomProcess
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevel.TopProcess
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Probability.IdentDistribIndep

/-! # Two sided departure -/

@[expose] public section

/-!
# Whole-line departure from the one-level Burke law

Z, eq:Z, cor:Burke; the joint-law reduction in H, Appendix A.1.
The finite-mesh argument chooses one corner below every evaluation and zero.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open PathLaws PathLaws.Queues PathLaws.StationaryOneLevel
open scoped NNReal

namespace PathLaws.StationaryOCY.TwoOutput

/-- Cancelling the exponential reference density in Z `eq:reference` and
`eq:Z` gives the one-jump Lebesgue integral, with its integrability guard. -/
theorem one_level_partition_integral {β : StationaryOneLevel.PositiveReal}
    {φ : ℝ → ℝ} (M : StationaryOneLevel.Model β φ) (x : ℝ) :
    IntegrableOn (fun γ => Real.exp
      (β.val * (StationaryOneLevel.hamiltonian M.val x 0 γ - γ))) (Ioi 0) ∧
    StationaryOneLevel.Z M 0 x 0 =
      ∫ γ in Ioi 0, Real.exp
        (β.val * (StationaryOneLevel.hamiltonian M.val x 0 γ - γ)) := by
  -- Remove the full cutoff and the zero tilt before cancelling the density.
  have hw (γ : ℝ) :
      StationaryOneLevel.weight β (StationaryOneLevel.environment M 0) x 0
        StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β) γ =
      Real.exp (β.val * StationaryOneLevel.hamiltonian M.val x 0 γ) := by
    simp [StationaryOneLevel.weight, StationaryOneLevel.environment,
      StationaryOneLevel.fullCutoff, StationaryOneLevel.zeroTilt]
  have hm : Measurable (fun γ : ℝ =>
      ENNReal.ofReal (β.val * Real.exp (-β.val * γ))) := by fun_prop
  have he (γ : ℝ) :
      (ENNReal.ofReal (β.val * Real.exp (-β.val * γ))).toReal *
        Real.exp (β.val * StationaryOneLevel.hamiltonian M.val x 0 γ) =
      β.val * Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val x 0 γ - γ)) := by
    rw [ENNReal.toReal_ofReal (mul_nonneg β.property.le (Real.exp_nonneg _))]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  -- The model's actual domain supplies integrability before changing measure.
  have hi : Integrable
      (fun γ => Real.exp (β.val * StationaryOneLevel.hamiltonian M.val x 0 γ))
      (StationaryOneLevel.reference β 0) :=
    (StationaryOneLevel.partition_pos_provider M 0 x 0
      StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β)).1.congr
        (Eventually.of_forall hw)
  simp only [StationaryOneLevel.reference, ↓reduceIte] at hi
  have hj := (integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hi
  simp only [smul_eq_mul, he] at hj
  have hf := hj.const_mul β.val⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ β.property.ne', one_mul] at hf
  refine ⟨hf, ?_⟩
  -- The prefactor β⁻¹ cancels the rate β in the reference measure.
  unfold StationaryOneLevel.Z StationaryOneLevel.partition
  simp_rw [hw]
  simp only [StationaryOneLevel.normalization, Fin.val_zero, Nat.sub_zero, pow_one,
    StationaryOneLevel.reference, ↓reduceIte]
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul, he, integral_const_mul,
    ← mul_assoc, inv_mul_cancel₀ β.property.ne', one_mul]

/-- Reflection and translation of a half-line integral, as used between
Z `eq:Z` and H `QPDpRp`; the left half-line integrability is explicit. -/
theorem integral_Iic_reflection (f : ℝ → ℝ) (t : ℝ)
    (hf : IntegrableOn f (Iic t)) :
    IntegrableOn (fun γ => f (t - γ)) (Ioi 0) ∧
      (∫ u in Iic t, f u) = ∫ γ in Ioi 0, f (t - γ) := by
  -- Lebesgue measure is invariant under the affine involution γ ↦ t - γ.
  have hm := volume.measurePreserving_sub_left t
  have he : MeasurableEmbedding (fun γ : ℝ => t - γ) :=
    by
      convert ((Homeomorph.neg ℝ).trans (Homeomorph.addRight t)).measurableEmbedding using 1
      funext γ
      change t - γ = -γ + t
      ring
  have hs : (fun γ : ℝ => t - γ) ⁻¹' Iio t = Ioi 0 := by
    ext γ
    change t - γ < t ↔ 0 < γ
    exact sub_lt_self_iff t
  have hi : IntegrableOn f (Iio t) := hf.mono_set Iio_subset_Iic_self
  have hr := (hm.integrableOn_comp_preimage he).mpr hi
  rw [hs] at hr
  refine ⟨hr, ?_⟩
  -- Open and closed endpoints have the same Lebesgue integral.
  rw [integral_Iic_eq_integral_Iio]
  simpa only [hs] using (hm.setIntegral_preimage_emb he f (Iio t)).symm

/-- The reflected one-jump kernel has exactly the exponential reference
penalty from Z `eq:reference`, with the terminal Brownian factor separated.
The reflected inputs have drift gap one, as in H `QPDpRp`. -/
theorem reflected_queue_kernel {β : StationaryOneLevel.PositiveReal}
    {φ : ℝ → ℝ} (M : StationaryOneLevel.Model β φ)
    (p : QueueInput β) (a : ℝ)
    (hB : ∀ t, p.val.1 t = -M.val 0 (-t) + a * t)
    (hY : ∀ t, p.val.2 t = M.val 1 (-t) + (a + 1) * t)
    (t γ : ℝ) :
    queueKernel β p.val.1 p.val.2 t (t - γ) =
      Real.exp (-β.val * M.val 1 (-t)) *
        Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val (-t) 0 γ - γ)) := by
  -- Expand the reflected increments and cancel their common drift a.
  have ht : -(t - γ) = -t + γ := by ring
  simp only [queueKernel, increment, hB, hY, ht,
    StationaryOneLevel.hamiltonian, ↓reduceIte, ← Real.exp_add]
  congr 1
  ring

/-- The queue integral is the reflected partition function times the
terminal factor; Z `eq:Z`, `eq:top` and H `QPDpRp`. -/
theorem reflected_queue_integral {β : StationaryOneLevel.PositiveReal}
    {φ : ℝ → ℝ} (M : StationaryOneLevel.Model β φ)
    (p : QueueInput β) (a : ℝ)
    (hB : ∀ t, p.val.1 t = -M.val 0 (-t) + a * t)
    (hY : ∀ t, p.val.2 t = M.val 1 (-t) + (a + 1) * t)
    (t : ℝ) :
    queueIntegral β p t = Real.exp (-β.val * M.val 1 (-t)) *
      StationaryOneLevel.Z M 0 (-t) 0 := by
  -- Substitute u = t - γ in the guarded queue integral.
  have hr := (integral_Iic_reflection (queueKernel β p.val.1 p.val.2 t)
    t (p.property.2 t).1.1).2
  unfold queueIntegral
  rw [hr]
  simp_rw [reflected_queue_kernel M p a hB hY]
  -- Cancel the reference rate in Zhang's partition function.
  rw [integral_const_mul, (one_level_partition_integral M (-t)).2]

/-- The workload is the reflected free-energy difference in
Z `eq:Z`, `eq:top` and H `QPDpRp`. -/
theorem reflected_queue_workload {β : StationaryOneLevel.PositiveReal}
    {φ : ℝ → ℝ} (M : StationaryOneLevel.Model β φ)
    (p : QueueInput β) (a : ℝ)
    (hB : ∀ t, p.val.1 t = -M.val 0 (-t) + a * t)
    (hY : ∀ t, p.val.2 t = M.val 1 (-t) + (a + 1) * t)
    (t : ℝ) :
    q β p t = StationaryOneLevel.F M 0 (-t) 0 - M.val 1 (-t) := by
  -- The actual model domain gives the positive argument of the logarithm.
  have hz := (StationaryOneLevel.partition_pos_provider M 0 (-t) 0
    StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β)).2
  change 0 < StationaryOneLevel.Z M 0 (-t) 0 at hz
  rw [q, reflected_queue_integral M p a hB hY,
    Real.log_mul (Real.exp_ne_zero _) hz.ne', Real.log_exp]
  unfold StationaryOneLevel.F
  field_simp [β.property.ne']
  ring

/-- R1: the reflected departure is the pinned bottom free energy with
unit drift gap; Z `eq:bottom-process` and H `QPDpRp`. -/
theorem reflected_queue_departure {β : StationaryOneLevel.PositiveReal}
    {φ : ℝ → ℝ} (M : StationaryOneLevel.Model β φ)
    (p : QueueInput β) (a : ℝ)
    (hB : ∀ t, p.val.1 t = -M.val 0 (-t) + a * t)
    (hY : ∀ t, p.val.2 t = M.val 1 (-t) + (a + 1) * t)
    (t : ℝ) :
    d β p t = StationaryOneLevel.F M 0 (-t) 0 -
      StationaryOneLevel.F M 0 0 0 + (a + 1) * t := by
  -- Pinning of the queue arrival recovers pinning of the terminal path.
  have hpin : M.val 1 0 = 0 := by
    have h := hY 0
    simpa only [neg_zero, mul_zero, add_zero, p.val.2.property] using h.symm
  -- Substitute the workload identity at t and at the pinning point.
  rw [d, hY, reflected_queue_workload M p a hB hY,
    reflected_queue_workload M p a hB hY]
  simp only [neg_zero, hpin]
  ring

/-- H `thm:ocy`: the queue maps have measurable extensions for use as
random elements. The graph is asserted on the queue domain only. -/
theorem queue_output_extensions (β : PositiveTemperature) :
    ∃ D R : (PinnedPath × PinnedPath) → PinnedPath,
      Measurable D ∧ Measurable R ∧
      ∀ p, queue_domain p.1 p.2 →
        is_d β p.1 p.2 (D p) ∧ is_r β p.1 p.2 (R p) := by
  classical
  obtain ⟨_, D, R, hg, _, hD, hR⟩ := queue_maps_measurable_provider β
  let z : PinnedPath := ⟨0, by simp⟩
  let D' : (PinnedPath × PinnedPath) → PinnedPath :=
    fun p => if h : queue_domain p.1 p.2 then D ⟨p, h⟩ else z
  let R' : (PinnedPath × PinnedPath) → PinnedPath :=
    fun p => if h : queue_domain p.1 p.2 then R ⟨p, h⟩ else z
  refine ⟨D', R', hD.dite measurable_const measurableSet_queue_domain_provider,
    hR.dite measurable_const measurableSet_queue_domain_provider, ?_⟩
  intro p hp
  simpa only [D', R', dite_eq_left hp] using And.intro (hg ⟨p, hp⟩).2.1 (hg ⟨p, hp⟩).2.2

/-- Forward Brownian increments at every deterministic corner determine
the full two-sided continuous-path law; the dense-evaluation step in
Z `cor:Burke`, as used in H `thm:ocy`. -/
theorem two_sided_brownian_of_forward_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X W : Ω → C(ℝ, ℝ)) (hX : AEMeasurable X P)
    (hX0 : ∀ᵐ ω ∂P, X ω 0 = 0) (hW : IsTwoSidedBrownianReal W P)
    (hforward : ∀ c : ℝ,
      IsBrownianReal (fun s ω => X ω (c + s.val) - X ω c) P) :
    IsTwoSidedBrownianReal X P := by
  classical
  have hmW := hW.aemeasurable_and_zero_provider.1
  have hW0 := hW.aemeasurable_and_zero_provider.2
  have hid : IdentDistrib X W P P := by
    refine ⟨hX, hmW, ?_⟩
    apply eq_of_finset_eval_map_eq_on_dense _ _ univ dense_univ
    intro F
    let t : F → ℝ := fun i => i.val.val
    -- One corner below zero and all finitely many evaluation points suffices.
    obtain ⟨c, hc⟩ := (insert 0 (F.image (fun x => x.val))).finite_toSet.bddBelow
    have hc0 : c ≤ 0 := hc (by simp)
    have hct (i : F) : c ≤ t i := hc (by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩)
    let s : F → ℝ≥0 := fun i => ⟨t i - c, sub_nonneg.mpr (hct i)⟩
    let s₀ : ℝ≥0 := ⟨-c, neg_nonneg.mpr hc0⟩
    let K : Finset ℝ≥0 := insert s₀ (Finset.univ.image s)
    let e : (K → ℝ) → F → ℝ := fun f i =>
      f ⟨s i, Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ i, rfl⟩)⟩ - f ⟨s₀, Finset.mem_insert_self _ _⟩
    have he : Measurable e := Measurable.of_eval fun _ =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    -- The same finite Brownian law is available for X and the reference W.
    have hleft := (hforward c).toIsPreBrownianReal.hasLaw K
    have hright := (hW.reanchor_provider c).1.1.toIsPreBrownianReal.hasLaw K
    have hfinite := (hleft.identDistrib hright).comp he
    have hx : (e ∘ (fun ω (i : K) => X ω (c + i.val.val) - X ω c)) =ᵐ[P]
        (fun ω i => X ω (t i)) := by
      filter_upwards [hX0] with ω hω
      funext i
      change (X ω (c + (t i - c)) - X ω c) -
        (X ω (c + -c) - X ω c) = X ω (t i)
      rw [show c + (t i - c) = t i by ring, add_neg_cancel, hω]
      ring
    have hw : (e ∘ (fun ω (i : K) => reanchorPath c (W ω) i.val.val)) =ᵐ[P]
        (fun ω i => W ω (t i)) := by
      filter_upwards [hW0] with ω hω
      funext i
      change (W ω ((t i - c) + c) - W ω c) -
        (W ω (-c + c) - W ω c) = W ω (t i)
      rw [sub_add_cancel, neg_add_cancel, hω]
      ring
    have hev : Measurable (fun w : C(ℝ, ℝ) => fun i : F => w (t i)) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval (t i)
    rw [AEMeasurable.map_map_of_aemeasurable hev.aemeasurable hX,
      AEMeasurable.map_map_of_aemeasurable hev.aemeasurable hmW]
    exact (Measure.map_congr hx).symm.trans (hfinite.map_eq.trans (Measure.map_congr hw))
  -- Transport the already established standard two-sided reference law.
  exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider P X).mpr
    (brownian_drift_of_identDistrib
      ((isTwoSidedBrownianReal_iff_drift_one_zero_provider P W).mp hW) hid.symm)

/-- H, Appendix A.1: Brownian paths have their deterministic left slope. -/
theorem brownian_left_slope {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ)) (m : ℝ)
    (hB : PathLaws.is_two_sided_brownian_with_drift B P 1 m) :
    ∀ᵐ ω ∂P, has_left_slope (B ω) m := by
  let W : Ω → C(ℝ, ℝ) := fun ω => B ω - PathLaws.linearDriftPath m
  have hW : PathLaws.IsTwoSidedBrownianReal W P := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using hB.2
  have hg := PathLaws.brownian_two_sided_ae_linear_growth_provider
    P (fun _ : Fin 1 => W) (fun _ => hW.1) (fun _ => hW.2.1)
  filter_upwards [hg] with ω hω
  have hlim : Tendsto (fun x : ℝ => W ω x / x) atBot (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := (hω (ε / 2) (half_pos hε)).1
    filter_upwards [eventually_le_atBot (-max (R : ℝ) 1)] with x hx
    have hxneg : x < 0 := lt_of_le_of_lt hx (by simp only [neg_lt_zero]; exact lt_of_lt_of_le
      zero_lt_one (le_max_right _ _))
    have hr : (R : ℝ) ≤ |x| := by
      rw [abs_of_neg hxneg]
      linarith only [hx, le_max_left (R : ℝ) 1]
    have hb := hR 0 x hr
    rw [Real.dist_eq, sub_zero, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hxneg.ne)).mpr hb |>.trans_lt (half_lt_self hε)
  have hsum := hlim.add_const m
  change Tendsto (fun x : ℝ => B ω x / x) atBot (𝓝 m)
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  change (B ω x - m * x) / x + m = B ω x / x
  field_simp [hx.ne]
  ring

/-- The reflected unit-gap queue departure has the Brownian law supplied
by Z `cor:Burke`; H `thm:ocy` uses only this marginal before Gaussian
deconvolution. The forward-increment premise is the bottom component of Z's law. -/
theorem exists_unit_gap_brownian_departure {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (hbottom : ∀ c, IsBrownianReal (fun s M => bottomProcess M c s) P) :
    ∃ B Y D : Model β φ → PinnedPath,
      Measurable B ∧ Measurable Y ∧ Measurable D ∧
      is_two_sided_brownian_with_drift (fun M => (B M).val) P 1 0 ∧
      is_two_sided_brownian_with_drift (fun M => (Y M).val) P 1 1 ∧
      IndepFun B Y P ∧
      (∀ᵐ M ∂P, is_d β (B M) (Y M) (D M)) ∧
      is_two_sided_brownian_with_drift (fun M => (D M).val) P 1 1 ∧
      (∀ᵐ M ∂P, ∀ t,
        B M t = -originalPath M 0 (-t) ∧
        Y M t = originalPath M 1 (-t) + t ∧
        D M t = F M 0 (-t) 0 - F M 0 0 0 + t) := by
  -- Pin the reflected inputs everywhere; on the Brownian event their pins vanish.
  let f : C(ℝ, ℝ) → PinnedPath := fun w =>
    ⟨⟨fun t => -w (-t) + w 0, (w.continuous.comp continuous_neg).neg.add continuous_const⟩,
      by simp⟩
  let g : C(ℝ, ℝ) → PinnedPath := fun w =>
    ⟨⟨fun t => w (-t) - w 0 + t,
      ((w.continuous.comp continuous_neg).sub continuous_const).add continuous_id⟩,
      by simp⟩
  have mf : Measurable f := by
    apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval (-t)).neg.add (ContinuousMap.measurable_eval 0)
  have mg : Measurable g := by
    apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((ContinuousMap.measurable_eval (-t)).sub
      (ContinuousMap.measurable_eval 0)).add measurable_const
  let B : Model β φ → PinnedPath := fun M => f (originalPath M 0)
  let Y : Model β φ → PinnedPath := fun M => g (originalPath M 1)
  have mB : Measurable B := mf.comp (measurable_originalPath 0)
  have mY : Measurable Y := mg.comp (measurable_originalPath 1)
  have hpin : ∀ᵐ M ∂P, ∀ i, M.val i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  have href (i : Fin 2) : IsTwoSidedBrownianReal
      (fun M => rescaleBrownianPath (-1) 1 (originalPath M i)) P := by
    have h := is_two_sided_brownian_with_drift_reflect_provider P _ 1 0
      ((isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mp (hB i))
    exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mpr (by
      simpa only [neg_zero] using h)
  have hb : is_two_sided_brownian_with_drift (fun M => (B M).val) P 1 0 := by
    apply (isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mp
    apply (href 0).neg_paths.congr_paths
    filter_upwards [hpin] with M hM
    ext t
    change -(1 * M.val 0 (-1 * t)) = -M.val 0 (-t) + M.val 0 0
    simp only [neg_one_mul, one_mul, hM, add_zero]
  have hy : is_two_sided_brownian_with_drift (fun M => (Y M).val) P 1 1 := by
    have h := is_two_sided_brownian_with_drift_affine_provider P _ (href 1) 1 1 one_ne_zero
    have he : (fun M => affineBrownianPath 1 1
        (rescaleBrownianPath (-1) 1 (originalPath M 1))) =ᵐ[P]
        (fun M => (Y M).val) := by
      filter_upwards [hpin] with M hM
      ext t
      change 1 * (1 * M.val 1 (-1 * t)) + 1 * t = M.val 1 (-t) - M.val 1 0 + t
      simp only [neg_one_mul, one_mul, hM, sub_zero]
    exact brownian_drift_of_identDistrib (by simpa only [one_pow] using h)
      (IdentDistrib.of_ae_eq
        (is_two_sided_brownian_with_drift_aemeasurable_zero_provider P _ _ _ h).1 he)
  have hi : IndepFun B Y P := hind.comp mf mg
  -- Brownian slopes put the inputs on the actual queue domain almost surely.
  have hdom : ∀ᵐ M ∂P, queue_domain (B M) (Y M) := by
    filter_upwards [brownian_left_slope P _ 0 hb, brownian_left_slope P _ 1 hy] with M hM hN
    exact (queue_preserves_left_slopes_provider β (B M) (Y M) 0 1 hM hN zero_lt_one).1
  obtain ⟨dmap, _, mdmap, _, hdmap⟩ := queue_output_extensions β
  let D := fun M => dmap (B M, Y M)
  have mD : Measurable D := mdmap.comp (mB.prodMk mY)
  have hd : ∀ᵐ M ∂P, is_d β (B M) (Y M) (D M) :=
    hdom.mono fun M hM => (hdmap (B M, Y M) hM).1
  -- R1 identifies the departure with the reflected pinned free energy.
  have hformula : ∀ᵐ M ∂P, ∀ t,
      D M t = F M 0 (-t) 0 - F M 0 0 0 + t := by
    filter_upwards [hpin, hd] with M hM hD
    obtain ⟨p, hp, hpD⟩ := hD
    have hpB (t : ℝ) : p.val.1 t = -M.val 0 (-t) + 0 * t := by
      rw [hp]
      change -M.val 0 (-t) + M.val 0 0 = _
      rw [hM]
      ring
    have hpY (t : ℝ) : p.val.2 t = M.val 1 (-t) + (0 + 1) * t := by
      rw [hp]
      change M.val 1 (-t) - M.val 1 0 + t = _
      rw [hM]
      ring
    intro t
    simpa only [zero_add, one_mul] using (hpD t).trans
      (reflected_queue_departure M p 0 hpB hpY t)
  -- At each corner, the unreflected departure has Zhang's bottom increments.
  let X : Model β φ → C(ℝ, ℝ) := fun M =>
    ⟨fun x => D M (-x) + x, ((D M).val.continuous.comp continuous_neg).add continuous_id⟩
  have mX : Measurable X := ContinuousMap.measurable_iff_eval.mpr fun x =>
    (((ContinuousMap.measurable_eval (-x)).comp measurable_subtype_coe).comp mD).add
      measurable_const
  have hx0 : ∀ᵐ M ∂P, X M 0 = 0 := Eventually.of_forall fun M => by
    change D M (-0) + 0 = 0
    rw [neg_zero, (D M).property, add_zero]
  have hxforward (c : ℝ) :
      IsBrownianReal (fun s M => X M (c + s.val) - X M c) P := by
    refine ⟨(hbottom c).toIsPreBrownianReal.congr (fun s => ?_),
      Eventually.of_forall fun M => ?_⟩
    · filter_upwards [hformula] with M hM
      change F M 0 (c + s.val) 0 - F M 0 c 0 =
        (D M (-(c + s.val)) + (c + s.val)) - (D M (-c) + c)
      rw [hM, hM, neg_neg, neg_neg]
      ring
    · exact ((X M).continuous.comp
        (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hx := two_sided_brownian_of_forward_increments P X (fun M => originalPath M 0)
    mX.aemeasurable hx0 (hB 0) hxforward
  -- Reflect back and restore the unit drift.
  have hxr := is_two_sided_brownian_with_drift_reflect_provider P X 1 0
    ((isTwoSidedBrownianReal_iff_drift_one_zero_provider P X).mp hx)
  have hxrs : IsTwoSidedBrownianReal (fun M => rescaleBrownianPath (-1) 1 (X M)) P :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mpr
      (by simpa only [neg_zero] using hxr)
  have hDlaw := is_two_sided_brownian_with_drift_affine_provider P _ hxrs 1 1 one_ne_zero
  have heD (M : Model β φ) :
      affineBrownianPath 1 1 (rescaleBrownianPath (-1) 1 (X M)) = (D M).val := by
    ext t
    change 1 * (1 * (D M (-(-1 * t)) + -1 * t)) + 1 * t = D M t
    simp only [neg_one_mul, neg_neg, one_mul, neg_add_cancel_right]
  refine ⟨B, Y, D, mB, mY, mD, hb, hy, hi, hd, ?_, ?_⟩
  · simpa only [heD, one_pow] using hDlaw
  · filter_upwards [hpin, hformula] with M hM hD
    intro t
    refine ⟨?_, ?_, hD t⟩
    · change -M.val 0 (-t) + M.val 0 0 = -M.val 0 (-t)
      rw [hM, add_zero]
    · change M.val 1 (-t) - M.val 1 0 + t = M.val 1 (-t) + t
      rw [hM, sub_zero]


end PathLaws.StationaryOCY.TwoOutput
