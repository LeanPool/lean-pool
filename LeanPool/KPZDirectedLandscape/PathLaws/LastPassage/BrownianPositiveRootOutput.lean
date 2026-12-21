/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianQueueFutureOutputLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.IndependentCoordinates
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Burke
import Mathlib.Probability.CDF
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHalfFamilies
import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.FiniteMeshLaw

/-! # Brownian positive root output -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Pointwise NNReal

namespace PathLaws.DL

/-- The measurable extension of the centered future transform in (5.5) of Biane–Bougerol–O’Connell
§5.4. -/
noncomputable def extendedFuturePitman (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  open Classical in if h : FutureAdmissible f then futurePitmanPath ⟨f, h⟩ else 0

private theorem measurable_extendedFuturePitman : Measurable extendedFuturePitman := by
  classical
  exact measurable_futurePitmanPath.dite measurable_const measurableSet_futureAdmissible

/-- The rate-one scalar output law of `one_jump_future_output_law` transfers to
any path with the same law as its input (Biane–Bougerol–O'Connell §5.4). -/
theorem rate_one_future_output_transfer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (R : Measure (StationaryOCY.LastPassageModel 1)) [IsProbabilityMeasure R]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) R)
    (hind : iIndepFun (fun i (M : StationaryOCY.LastPassageModel 1) => M.val i) R)
    (X : Ω → C(ℝ, ℝ))
    (hX : IdentDistrib X (fun M : StationaryOCY.LastPassageModel 1 =>
      -M.val 0 - M.val 1 + linearDriftPath 1) P R) :
    IdentDistrib (fun ω => extendedFuturePitman (X ω)) X P P := by
  -- Identify the representative supplied by the rate-one theorem with the
  -- measurable extension of the centered future-minimum transform.
  obtain ⟨V, hVm, _, hV, hLaw, _⟩ := one_jump_future_output_law R hB hind
  have hEq : V =ᵐ[R] fun M => extendedFuturePitman
      (-M.val 0 - M.val 1 + linearDriftPath 1) := by
    filter_upwards [hV, one_jump_input_future_admissible R hB,
      (hB 0).aemeasurable_and_zero_provider.2,
      (hB 1).aemeasurable_and_zero_provider.2] with M hv ha h0 h1
    ext t
    rw [hv t]
    unfold extendedFuturePitman
    rw [dite_eq_left ha]
    change _ = 2 * sInf ((-M.val 0 - M.val 1 + linearDriftPath 1) '' Ici t) -
      (-M.val 0 - M.val 1 + linearDriftPath 1) t -
      2 * sInf ((-M.val 0 - M.val 1 + linearDriftPath 1) '' Ici 0) +
      (-M.val 0 - M.val 1 + linearDriftPath 1) 0
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.neg_apply,
      linearDriftPath, ContinuousMap.coe_mk, one_mul, h0, h1, neg_zero, sub_zero, add_zero]
    ring
  -- Apply the same measurable path map to the equal input laws.
  have hCanonical := (IdentDistrib.of_ae_eq hVm.aemeasurable hEq).symm.trans hLaw
  exact ((hX.comp measurable_extendedFuturePitman).trans hCanonical).trans hX.symm

/-- A two-coordinate product Brownian law lifted by `last_passage_model_law_provider`
provides the rate-one reference of Biane–Bougerol–O’Connell §5.4. -/
theorem exists_rate_one_reference :
    ∃ R : Measure (StationaryOCY.LastPassageModel 1), IsProbabilityMeasure R ∧
      (∀ i, IsTwoSidedBrownianReal (fun M => M.val i) R) ∧
      iIndepFun (fun i (M : StationaryOCY.LastPassageModel 1) => M.val i) R := by
  -- Form the product of two standard two-sided Wiener laws.
  obtain ⟨μ, ⟨hμ, hBrownian⟩, _⟩ :=
    existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure μ := hμ
  let Q : Measure (StationaryOCY.Environment 1) := Measure.infinitePi (fun _ : Fin 2 => μ)
  have : IsProbabilityMeasure Q := inferInstance
  have hQI : iIndepFun (fun i (e : StationaryOCY.Environment 1) => e i) Q :=
    iIndepFun_infinitePi (X := fun _ : Fin 2 => id) (fun _ => measurable_id)
  have hQB (i : Fin 2) : IsTwoSidedBrownianReal
      (fun e : StationaryOCY.Environment 1 => e i) Q := by
    have hp := measurePreserving_eval_infinitePi (fun _ : Fin 2 => μ) i
    have hi : IdentDistrib id (fun e : StationaryOCY.Environment 1 => e i) μ Q :=
      ⟨aemeasurable_id, hp.measurable.aemeasurable, by rw [Measure.map_id, hp.map_eq]⟩
    exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider Q _).mpr
      (brownian_drift_of_identDistrib hBrownian hi)
  -- Lift the product law to the domain of the last-passage model.
  obtain ⟨R, ⟨hR, hmap⟩, _⟩ := StationaryOCY.last_passage_model_law_provider 1 Q hQB
  let : IsProbabilityMeasure R := hR
  refine ⟨R, hR, ?_, ?_⟩
  · intro i
    apply (hQB i).of_identDistrib
    refine ⟨(measurable_pi_apply i).aemeasurable,
      ((measurable_pi_apply i).comp measurable_subtype_coe).aemeasurable, ?_⟩
    rw [← hmap, Measure.map_map (measurable_pi_apply i) measurable_subtype_coe]
    rfl
  · have hi := (StationaryOCY.BLPP.independent_map_iff R measurable_subtype_coe
      (fun i (e : StationaryOCY.Environment 1) => e i) (fun i => measurable_pi_apply i)).2
    rw [hmap] at hi
    exact hi hQI

/-- The rate-one scalar output law for any variance-two drift-one Brownian
path, by `one_jump_future_output_law` and Brownian law uniqueness
(Biane–Bougerol–O’Connell §5.4). -/
theorem rate_one_future_output_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → C(ℝ, ℝ)) (hX : is_two_sided_brownian_with_drift X P 2 1) :
    IdentDistrib (fun ω => extendedFuturePitman (X ω)) X P P := by
  -- The lifted product reference has the same variance-two drift-one law.
  obtain ⟨R, hR, hB, hind⟩ := exists_rate_one_reference
  let : IsProbabilityMeasure R := hR
  have hD := (one_jump_brownian_sum_difference R hB hind).2.1
  have href : is_two_sided_brownian_with_drift
      (fun M : StationaryOCY.LastPassageModel 1 =>
        -M.val 0 - M.val 1 + linearDriftPath 1) R 2 1 := by
    refine ⟨hD.1, ?_⟩
    have hz : linearDriftPath 0 = 0 := by ext t; simp [linearDriftPath]
    simpa only [add_sub_cancel_right, hz, sub_zero] using hD.2
  -- Transport the measurable transform along equality of input path laws.
  exact rate_one_future_output_transfer R hB hind X
    (identDistrib_two_sided_brownian_with_drift_provider P R X _ 2 1 hX href)

private theorem future_inf_rescale (f : C(ℝ, ℝ)) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (t : ℝ) (hb : BddBelow (f '' Ici (a * t))) :
    sInf ((PathLaws.rescaleBrownianPath a c f) '' Ici t) =
      c * sInf (f '' Ici (a * t)) := by
  -- Reparametrize the future ray by positive time scaling.
  have hi : (PathLaws.rescaleBrownianPath a c f) '' Ici t =
      (fun z : ℝ => c * z) '' (f '' Ici (a * t)) := by
    ext v
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨f (a * s), ⟨a * s, mem_Ici.mpr (mul_le_mul_of_nonneg_left (mem_Ici.mp hs) ha.le), rfl⟩,
        rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hts : t * a ≤ s := by simpa only [mul_comm t a] using mem_Ici.mp hs
      refine ⟨s / a, mem_Ici.mpr ((le_div_iff₀ ha).2 hts), ?_⟩
      change c * f (a * (s / a)) = c * f s
      have hsimp : a * (s / a) = s := by field_simp
      rw [hsimp]
  rw [hi]
  have hn : (f '' Ici (a * t)).Nonempty :=
    ⟨f (a * t), a * t, mem_Ici.mpr (le_refl _), rfl⟩
  -- A positive multiple preserves the attained conditional infimum.
  exact ((OrderIso.smulRight hc).map_csInf' hn hb).symm

private theorem future_output_rescale (f : C(ℝ, ℝ)) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : ∀ t, BddBelow (f '' Ici t)) (t : ℝ) :
    let V := fun (g : C(ℝ, ℝ)) s => 2 * sInf (g '' Ici s) - g s - 2 * sInf (g '' Ici 0) + g 0
    V (PathLaws.rescaleBrownianPath a c f) t = c * V f (a * t) := by
  -- Apply the future-infimum scaling at the time and at zero.
  dsimp only
  rw [future_inf_rescale f ha hc t (hb _), future_inf_rescale f ha hc 0 (hb _)]
  simp only [PathLaws.rescaleBrownianPath, ContinuousMap.coe_mk, mul_zero]
  ring

private theorem future_admissible_rescale (f : C(ℝ, ℝ)) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hf : FutureAdmissible f) :
    FutureAdmissible (rescaleBrownianPath a c f) := by
  -- Positive time and space dilation preserve the coercive tail.
  change Filter.Tendsto (fun t => c * f (a * t)) Filter.atTop Filter.atTop
  exact (Filter.tendsto_const_mul_atTop_of_pos hc).2
    (hf.comp ((Filter.tendsto_const_mul_atTop_of_pos ha).2 Filter.tendsto_id))

private theorem future_bddBelow (f : C(ℝ, ℝ)) (hf : FutureAdmissible f) (t : ℝ) :
    BddBelow (f '' Ici t) := by
  -- A compact interval and the coercive tail give a common lower bound.
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1
    (hf.eventually (Filter.eventually_ge_atTop (f t)))
  let B := max b t
  obtain ⟨m, hm⟩ := (isCompact_Icc.bddBelow_image f.continuous.continuousOn :
    BddBelow (f '' Icc t B))
  refine ⟨min m (f t), ?_⟩
  rintro y ⟨x, hx, rfl⟩
  by_cases hxB : x ≤ B
  · exact le_trans (min_le_left _ _) (hm ⟨x, ⟨hx, hxB⟩, rfl⟩)
  · exact le_trans (min_le_right _ _) (hb x (le_trans (le_max_left _ _) (le_of_lt (lt_of_not_ge
    hxB))))

private theorem positive_drift_future_admissible
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → C(ℝ, ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (hX : is_two_sided_brownian_with_drift X P 2 δ) :
    ∀ᵐ ω ∂P, FutureAdmissible (X ω) := by
  -- Normalize the path and use the standard Brownian linear-growth bound.
  let Z (ω : Ω) : C(ℝ, ℝ) := (Real.sqrt 2)⁻¹ • (X ω - linearDriftPath δ)
  have hZ : IsTwoSidedBrownianReal Z P := hX.2
  have hg := brownian_two_sided_ae_linear_growth_provider P (fun _ : Unit => Z)
    (fun _ => hZ.1) (fun _ => hZ.2.1)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  filter_upwards [hg] with ω hω
  obtain ⟨R, hR⟩ := (hω (δ / (2 * Real.sqrt 2)) (by positivity)).1
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [Filter.eventually_ge_atTop (max (R : ℝ) (max 0 (2 * b / δ)))] with t ht
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
  have htR : (R : ℝ) ≤ |t| := by rw [abs_of_nonneg ht0]; exact le_trans (le_max_left _ _) ht
  have hz := hR () t htR
  rw [abs_of_nonneg ht0] at hz
  have hb : 2 * b / δ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
  -- The positive drift dominates the sublinear centered path.
  have he : Real.sqrt 2 * Z ω t = X ω t - δ * t := by
    simp only [Z, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sub_apply,
      linearDriftPath, ContinuousMap.coe_mk, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hl := le_abs_self (-(Z ω t))
  rw [abs_neg] at hl
  have hp := mul_le_mul_of_nonneg_left hz hs.le
  have hn := mul_le_mul_of_nonneg_left hl hs.le
  have hsd : Real.sqrt 2 * (δ / (2 * Real.sqrt 2) * t) = δ * t / 2 := by
    field_simp
  rw [hsd] at hp
  have hb' : 2 * b ≤ t * δ := (div_le_iff₀ hδ).mp hb
  linarith

private theorem extendedFuturePitman_rescale (f : C(ℝ, ℝ)) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hf : FutureAdmissible f) :
    extendedFuturePitman (rescaleBrownianPath a c f) =
      rescaleBrownianPath a c (extendedFuturePitman f) := by
  -- Both paths are admissible and the explicit centered formula scales.
  have hs := future_admissible_rescale f ha hc hf
  unfold extendedFuturePitman
  rw [dite_eq_left hs, dite_eq_left hf]
  ext t
  exact future_output_rescale f ha hc (future_bddBelow f hf) t

/-- The full scalar output path of a variance-two Brownian path with positive
drift has the input law, by `rate_one_future_output_law` and Brownian scaling
(Biane–Bougerol–O’Connell §5.4). -/
theorem positive_drift_future_output_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → C(ℝ, ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (hX : is_two_sided_brownian_with_drift X P 2 δ) :
    IdentDistrib (fun ω => extendedFuturePitman (X ω)) X P P := by
  let a : ℝ := (δ ^ 2)⁻¹
  let T (f : C(ℝ, ℝ)) := rescaleBrownianPath a δ f
  let U (f : C(ℝ, ℝ)) := rescaleBrownianPath (δ ^ 2) δ⁻¹ f
  have ha : 0 < a := inv_pos.mpr (sq_pos_of_pos hδ)
  have hU : Measurable U := ContinuousMap.measurable_iff_eval.mpr fun t => by
    change Measurable (fun f : C(ℝ, ℝ) => δ⁻¹ * f (δ ^ 2 * t))
    exact measurable_const.mul (ContinuousMap.measurable_eval _)
  -- Scale the input to variance two and drift one.
  have hscaled := is_two_sided_brownian_with_drift_rescale_provider P X 2 δ hX
    a δ ha.ne' hδ.ne'
  have hstd : is_two_sided_brownian_with_drift (fun ω => T (X ω)) P 2 1 := by
    convert hscaled using 1
    · dsimp [a]; rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hδ))]; field_simp
    · dsimp [a]; field_simp
  have h := (rate_one_future_output_law P (fun ω => T (X ω)) hstd).comp hU
  -- Undo the scaling after commuting it with the future transform.
  have hUndo (f : C(ℝ, ℝ)) : U (T f) = f := by
    ext t
    change δ⁻¹ * (δ * f (a * (δ ^ 2 * t))) = f t
    dsimp [a]
    field_simp
  have hleft : (fun ω => U (extendedFuturePitman (T (X ω)))) =ᵐ[P]
      (fun ω => extendedFuturePitman (X ω)) := by
    filter_upwards [positive_drift_future_admissible P X δ hδ hX] with ω hω
    rw [extendedFuturePitman_rescale (X ω) ha hδ hω]
    exact hUndo _
  have hright : (fun ω => U (T (X ω))) =ᵐ[P] X :=
    Filter.Eventually.of_forall fun ω => hUndo _
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst hleft).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd hright))

/-- The two outputs obtained from the sum and scalar future transform are
independent Brownian paths with their original drifts, by
`brownian_sum_sub_independent_provider` and
`brownian_half_sub_half_add_independent_provider`
(Biane–Bougerol–O’Connell §5.4). -/
theorem positive_root_output_brownian_pair
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Ω → C(ℝ, ℝ)) (a b : ℝ) (hab : a < b)
    (hA : is_two_sided_brownian_with_drift A P 1 a)
    (hB : is_two_sided_brownian_with_drift B P 1 b) (hi : IndepFun A B P) :
    is_two_sided_brownian_with_drift
      (fun ω => (1 / 2 : ℝ) • (A ω + B ω - extendedFuturePitman (B ω - A ω))) P 1 a ∧
    is_two_sided_brownian_with_drift
      (fun ω => (1 / 2 : ℝ) • (A ω + B ω + extendedFuturePitman (B ω - A ω))) P 1 b ∧
    IndepFun
      (fun ω => (1 / 2 : ℝ) • (A ω + B ω - extendedFuturePitman (B ω - A ω)))
      (fun ω => (1 / 2 : ℝ) • (A ω + B ω + extendedFuturePitman (B ω - A ω))) P := by
  -- The Gaussian sum and difference are independent variance-two paths.
  obtain ⟨hS, hD, hSD⟩ := brownian_sum_sub_independent_provider P A B 1 a b hA hB hi
  have hD' : is_two_sided_brownian_with_drift (fun ω => B ω - A ω) P 2 (b - a) := by
    simpa using hD
  have hY := brownian_drift_of_identDistrib hD'
    (positive_drift_future_output_law P (fun ω => B ω - A ω) (b - a)
      (sub_pos.mpr hab) hD').symm
  have hSY := hSD.comp measurable_id measurable_extendedFuturePitman
  -- Recombine the independent sum and transformed difference.
  have h := brownian_half_sub_half_add_independent_provider P _ _ 2 (a + b) (b - a)
    (by simpa using hS) hY hSY
  simpa only [Function.comp_def, id_eq, show (2 : ℝ) / 2 = 1 by norm_num,
    show (a + b - (b - a)) / 2 = a by ring,
    show (a + b + (b - a)) / 2 = b by ring] using h

/-- At a deterministic cut, the rate-one workload is exponential and is
independent of the entire forward output increment path, by
`one_jump_future_output_law` and equality of Brownian path laws
(Biane–Bougerol–O’Connell §5.4). -/
theorem rate_one_future_output_cut
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → C(ℝ, ℝ)) (hX : is_two_sided_brownian_with_drift X P 2 1) (c : ℝ) :
    HasLaw (fun ω => X ω c - sInf (X ω '' Ici c)) (expMeasure 1) P ∧
      IndepFun (fun ω => forwardIncrementHalfPath c (extendedFuturePitman (X ω)))
        (fun ω => X ω c - sInf (X ω '' Ici c)) P := by
  classical
  obtain ⟨R, hR, hB, hind⟩ := exists_rate_one_reference
  let : IsProbabilityMeasure R := hR
  let I (M : StationaryOCY.LastPassageModel 1) :=
    -M.val 0 - M.val 1 + linearDriftPath 1
  let Q (M : StationaryOCY.LastPassageModel 1) :=
    (-M.val 0 c - M.val 1 c + c) -
      sInf ((fun u => -M.val 0 u - M.val 1 u + u) '' Ici c)
  -- The reference input has the same variance-two drift-one path law as X.
  have hD := (one_jump_brownian_sum_difference R hB hind).2.1
  have hI : is_two_sided_brownian_with_drift I R 2 1 := by
    refine ⟨hD.1, ?_⟩
    have hz : linearDriftPath 0 = 0 := by ext t; simp [linearDriftPath]
    simpa only [I, add_sub_cancel_right, hz, sub_zero] using hD.2
  have hid := identDistrib_two_sided_brownian_with_drift_provider P R X I 2 1 hX hI
  have haX : ∀ᵐ ω ∂P, FutureAdmissible (X ω) :=
    hid.symm.ae_snd measurableSet_futureAdmissible (one_jump_input_future_admissible R hB)
  -- Extend the cut workload measurably outside the admissible path set.
  let q (f : C(ℝ, ℝ)) : ℝ := if h : FutureAdmissible f then
    f c - futureMin ⟨f, h⟩ c else 0
  have hq : Measurable q := by
    exact (((ContinuousMap.measurable_eval c).comp measurable_subtype_coe).sub
      (measurable_futureMin c)).dite measurable_const measurableSet_futureAdmissible
  have hqX : (fun ω => q (X ω)) =ᵐ[P] (fun ω => X ω c - sInf (X ω '' Ici c)) := by
    filter_upwards [haX] with ω hω
    simp only [q, dite_eq_left hω, futureMin]
  have hqI : (fun M => q (I M)) =ᵐ[R] Q := by
    filter_upwards [one_jump_input_future_admissible R hB] with M hM
    change q (-M.val 0 - M.val 1 + linearDriftPath 1) = Q M
    unfold q
    rw [dite_eq_left hM]
    simp only [futureMin, Q, ContinuousMap.add_apply,
      ContinuousMap.sub_apply, ContinuousMap.neg_apply, linearDriftPath,
      ContinuousMap.coe_mk, one_mul]
  obtain ⟨V, hVm, _, hV, _, hcut⟩ := one_jump_future_output_law R hB hind
  -- The accepted representative is the canonical future transform on the input.
  have hEq : V =ᵐ[R] fun M => extendedFuturePitman (I M) := by
    filter_upwards [hV, one_jump_input_future_admissible R hB,
      (hB 0).aemeasurable_and_zero_provider.2,
      (hB 1).aemeasurable_and_zero_provider.2] with M hv ha h0 h1
    ext t
    rw [hv t]
    unfold extendedFuturePitman
    rw [dite_eq_left ha]
    change _ = 2 * sInf (I M '' Ici t) - I M t - 2 * sInf (I M '' Ici 0) + I M 0
    simp only [I, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.neg_apply,
      linearDriftPath, ContinuousMap.coe_mk, one_mul, h0, h1, neg_zero, sub_zero, add_zero]
    ring
  let F (f : C(ℝ, ℝ)) := (forwardIncrementHalfPath c (extendedFuturePitman f), q f)
  have hF : Measurable F :=
    ((continuous_forwardIncrementHalfPath c).measurable.comp measurable_extendedFuturePitman).prodMk
      hq
  have hpair := hid.comp hF
  have heq : (fun M => F (I M)) =ᵐ[R] (fun M => (forwardIncrementHalfPath c (V M), Q M)) := by
    filter_upwards [hEq, hqI] with M hVeq hQeq
    simp only [F, ← hVeq, hQeq]
  have hpair' := hpair.trans (IdentDistrib.of_ae_eq hpair.aemeasurable_snd heq)
  -- Transport the joint law and read its two projections.
  have hlaw := (hpair'.comp measurable_snd).symm.hasLaw (hcut c).1
  have hind' := indepFun_of_identDistrib_pair (hcut c).2 hpair'.symm
  exact ⟨hlaw.congr hqX.symm, hind'.congr Filter.EventuallyEq.rfl hqX⟩
private theorem expMeasure_map_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (expMeasure (b / a)).map (fun x => x / a) = expMeasure b := by
  have := isProbabilityMeasure_expMeasure (div_pos hb ha)
  have := isProbabilityMeasure_expMeasure hb
  have hm : Measurable (fun x : ℝ => x / a) := measurable_id.div_const a
  have : IsProbabilityMeasure ((expMeasure (b / a)).map (fun x => x / a)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  -- CDF comparison includes the negative half-line and the endpoint zero.
  apply Measure.eq_of_cdf
  ext r
  have he : (fun x : ℝ => x / a) ⁻¹' Set.Iic r = Set.Iic (a * r) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, div_le_iff₀ ha, mul_comm]
  calc
    cdf ((expMeasure (b / a)).map (fun x => x / a)) r =
        cdf (expMeasure (b / a)) (a * r) := by
      rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, he,
        cdf_eq_real]
    _ = cdf (expMeasure b) r := by
      simp only [cdf_expMeasure_eq (div_pos hb ha), cdf_expMeasure_eq hb,
        mul_nonneg_iff_of_pos_left ha]
      congr 2
      field_simp

/-- The positive-drift future workload is exponential with rate δ and is
independent of the full forward increment path of the output, by
`rate_one_future_output_cut` and Brownian scaling
(Biane–Bougerol–O’Connell §5.4). -/
theorem positive_drift_future_output_cut
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → C(ℝ, ℝ)) (δ : ℝ) (hδ : 0 < δ)
    (hX : is_two_sided_brownian_with_drift X P 2 δ) (c : ℝ) :
    HasLaw (fun ω => X ω c - sInf (X ω '' Ici c)) (expMeasure δ) P ∧
      IndepFun (fun ω => forwardIncrementHalfPath c (extendedFuturePitman (X ω)))
        (fun ω => X ω c - sInf (X ω '' Ici c)) P := by
  let a : ℝ := (δ ^ 2)⁻¹
  let T (f : C(ℝ, ℝ)) := rescaleBrownianPath a δ f
  have ha : 0 < a := inv_pos.mpr (sq_pos_of_pos hδ)
  have hscaled := is_two_sided_brownian_with_drift_rescale_provider P X 2 δ hX
    a δ ha.ne' hδ.ne'
  have hstd : is_two_sided_brownian_with_drift (fun ω => T (X ω)) P 2 1 := by
    convert hscaled using 1
    · dsimp [a]; rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos hδ))]; field_simp
    · dsimp [a]; field_simp
  -- Apply the rate-one cut law at the scaled cut.
  have hcut := rate_one_future_output_cut P (fun ω => T (X ω)) hstd (δ ^ 2 * c)
  let k : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
  let H (f : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
    ⟨fun t => δ⁻¹ * f (k * t), continuous_const.mul (f.continuous.comp
      (continuous_const.mul continuous_id))⟩
  have hH : Measurable H := ContinuousMap.measurable_iff_eval.mpr fun t => by
    change Measurable (fun f : C(ℝ≥0, ℝ) => δ⁻¹ * f (k * t))
    exact measurable_const.mul (ContinuousMap.measurable_eval _)
  have hm : Measurable (fun x : ℝ => x / δ) := measurable_id.div_const δ
  have hi := hcut.2.comp hH hm
  have hx := positive_drift_future_admissible P X δ hδ hX
  -- The future infimum and the workload scale by δ.
  have hwork : (fun ω => (T (X ω) (δ ^ 2 * c) -
      sInf (T (X ω) '' Ici (δ ^ 2 * c))) / δ) =ᵐ[P]
      (fun ω => X ω c - sInf (X ω '' Ici c)) := by
    filter_upwards [hx] with ω hω
    have he : a * (δ ^ 2 * c) = c := by dsimp [a]; field_simp
    have hs := future_inf_rescale (X ω) ha hδ (δ ^ 2 * c)
      (future_bddBelow (X ω) hω _)
    rw [he] at hs
    change (δ * X ω (a * (δ ^ 2 * c)) - _) / δ = _
    rw [he, hs]
    field_simp
  -- Positive-time reparametrization recovers the original forward increments.
  have hforward : (fun ω => H (forwardIncrementHalfPath (δ ^ 2 * c)
      (extendedFuturePitman (T (X ω))))) =ᵐ[P]
      (fun ω => forwardIncrementHalfPath c (extendedFuturePitman (X ω))) := by
    filter_upwards [hx] with ω hω
    rw [extendedFuturePitman_rescale (X ω) ha hδ hω]
    ext t
    simp only [H, forwardIncrementHalfPath_apply, ContinuousMap.coe_mk,
      rescaleBrownianPath]
    have he : a * (δ ^ 2 * c + ↑(k * t)) = c + t := by
      change a * (δ ^ 2 * c + δ ^ 2 * (t : ℝ)) = c + t
      dsimp [a]
      field_simp
    have he0 : a * (δ ^ 2 * c) = c := by dsimp [a]; field_simp
    rw [he, he0]
    field_simp
  -- Dividing an exponential of rate one by δ changes its rate to δ.
  have hlaw : HasLaw (fun ω => (T (X ω) (δ ^ 2 * c) -
      sInf (T (X ω) '' Ici (δ ^ 2 * c))) / δ) (expMeasure δ) P := by
    have he := (hasLaw_map (P := expMeasure 1) hm.aemeasurable).comp hcut.1
    have hr : (expMeasure 1).map (fun x : ℝ => x / δ) = expMeasure δ := by
      simpa only [div_self hδ.ne'] using expMeasure_map_div δ δ hδ hδ
    simpa only [hr, Function.comp_def] using he
  exact ⟨hlaw.congr hwork.symm, hi.congr hforward hwork⟩
end PathLaws.DL
