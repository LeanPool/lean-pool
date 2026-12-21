/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanFuturePathMap
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFutureWordLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanTwoSidedWorkload
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

/-! # Brownian future word conditioning -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise

namespace PathLaws.DL

private theorem attained_gap_minimum (q : C(ℝ, ℝ)) (hq : FutureAdmissible q) :
    ∃ u ≥ 0, sInf (q '' Ici (0 : ℝ)) = q u ∧ ∀ t ≥ 0, q u ≤ q t := by
  -- Reduce the future infimum to a compact window and take its minimizer.
  obtain ⟨b, hb, hcut⟩ := futureMin_eq_compact ⟨q, hq⟩ 0
  obtain ⟨u, hu, hmin⟩ := (isCompact_Icc : IsCompact (Icc 0 b)).exists_isMinOn
    ⟨0, le_rfl, hb.le⟩ q.continuous.continuousOn
  have hinf : sInf (q '' Ici (0 : ℝ)) = q u :=
    (hcut 0 ⟨by norm_num, le_rfl⟩).trans
      (IsLeast.csInf_eq ⟨⟨u, hu, rfl⟩, by
        rintro _ ⟨t, ht, rfl⟩
        exact hmin ht⟩)
  -- The attained infimum bounds every value on the future ray.
  exact ⟨u, hu.1, hinf, fun t ht => hinf ▸
    csInf_le (pitman_future_ray_bddBelow q hq 0) ⟨t, ht, rfl⟩⟩

/-- The opening conditioning step of BBO Theorem 5.6. Strict survival for all future times is
equivalent to the strict inequalities for the simple-root workloads. The minimum
is attained using `FutureAdmissible`. -/
theorem shifted_strict_chamber_iff_simple_workloads {n : ℕ} (x : Fin (n + 1) → ℝ)
    (f : Fin (n + 1) → C(ℝ, ℝ))
    (h : ∀ i : Fin n, FutureAdmissible (f i.castSucc - f i.succ)) :
    (∀ t ≥ (0 : ℝ), StrictAnti (fun i => x i + f i t)) ↔
      ∀ i : Fin n, -sInf ((fun t => f i.castSucc t - f i.succ t) '' Ici (0 : ℝ)) <
        x i.castSucc - x i.succ := by
  have hmin (i : Fin n) := attained_gap_minimum (f i.castSucc - f i.succ) (h i)
  -- Use the attained minimum in one direction and its lower bound in the other.
  constructor
  · intro hs i
    obtain ⟨u, hu, hinf, _⟩ := hmin i
    have horder := Fin.strictAnti_iff_succ_lt.mp (hs u hu) i
    change sInf ((fun t => f i.castSucc t - f i.succ t) '' Ici (0 : ℝ)) =
      f i.castSucc u - f i.succ u at hinf
    rw [hinf]
    linarith
  · intro hw t ht
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    obtain ⟨u, _, hinf, hlower⟩ := hmin i
    have hcut := hw i
    change sInf ((fun t => f i.castSucc t - f i.succ t) '' Ici (0 : ℝ)) =
      f i.castSucc u - f i.succ u at hinf
    rw [hinf] at hcut
    have hle := hlower t ht
    change f i.castSucc u - f i.succ u ≤ f i.castSucc t - f i.succ t at hle
    linarith

/-- The law of an independent observation is unchanged by conditioning on a
positive-probability event of the other observation; this uses
`indepFun_iff_indepSet_preimage` and `cond_apply`. -/
theorem map_cond_preimage_of_indep {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → A) (V : Ω → B)
    (hF : Measurable F) (hV : Measurable V) (h : IndepFun F V μ)
    {S : Set B} (hS : MeasurableSet S) (hpos : μ (V ⁻¹' S) ≠ 0) :
    (cond μ (V ⁻¹' S)).map F = μ.map F := by
  ext E hE
  -- Factor the intersection and cancel the normalizing probability.
  have hVE := (indepFun_iff_indepSet_preimage hF hV).mp h E S hE hS
  rw [Measure.map_apply hF hE, Measure.map_apply hF hE, cond_apply (hV hS),
    inter_comm, hVE.measure_inter_eq_mul, mul_comm (μ (F ⁻¹' E)), ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top μ _), one_mul]

/-- The reversed-half workload readout in BBO Lemma 5.4, expressed by a rational future infimum. -/
private noncomputable def reversedHalfQueueReadout (t : ℝ≥0) (p : C(ℝ≥0, ℝ)) : ℝ :=
  p t - sInf ((fun q : {q : ℚ // (t : ℝ) < (q : ℝ)} => p (q.val : ℝ).toNNReal) '' univ)

/-- The workload readout is measurable by countability of the rational times, as required in BBO
Lemma 5.4. -/
private theorem measurable_reversedHalfQueueReadout (t : ℝ≥0) :
    Measurable (reversedHalfQueueReadout t) := by
  -- The rational evaluations form a countable family of measurable real functions.
  exact (ContinuousMap.measurable_eval t).sub
    (Measurable.sInf (Set.to_countable univ) (fun q _ =>
      ContinuousMap.measurable_eval (q.val : ℝ).toNNReal))

private theorem reversedHalfQueueReadout_eq (p : C(ℝ≥0, ℝ))
    (hp : FutureAdmissible (futureGapExtension p)) (t : ℝ≥0) :
    reversedHalfQueueReadout t p = p t - sInf ((futureGapExtension p) '' Ici (t : ℝ)) := by
  -- A coercive continuous path has the same infimum over rational times.
  have h := futureMin_eq_rational_sInf ⟨futureGapExtension p, hp⟩ (t : ℝ)
  exact congrArg (p t - ·) h.symm

/-- The reversed output recovers the original workload, by pitman_two_sided_workload (BBO Lemma
5.4). -/
private theorem reversedHalfQueueReadout_output (f : C(ℝ, ℝ))
    (hneg : Tendsto f atBot atBot) (hpos : FutureAdmissible f) (hf0 : f 0 = 0) (t : ℝ≥0) :
    reversedHalfQueueReadout t (reversedIncrementHalfPath 0 (futurePitmanPath ⟨f, hpos⟩)) =
      f (-(t : ℝ)) - sInf (f '' Ici (-(t : ℝ))) := by
  -- The output tends to negative infinity on the left by the future-minimum bound.
  let g := futurePitmanPath ⟨f, hpos⟩
  have hg0 : g 0 = 0 := futurePitmanPath_zero _
  have hg : Tendsto g atBot atBot := by
    apply tendsto_atBot_mono (f := fun u => f u + (-2 * futureMin ⟨f, hpos⟩ 0))
    · intro u
      obtain ⟨b, hb, hcut⟩ := futureMin_eq_compact ⟨f, hpos⟩ u
      have hbound : futureMin ⟨f, hpos⟩ u ≤ f u := by
        rw [hcut u ⟨by linarith, le_rfl⟩]
        exact csInf_le (isCompact_Icc.bddBelow_image f.continuous.continuousOn)
          ⟨u, ⟨le_rfl, hb.le⟩, rfl⟩
      change 2 * futureMin ⟨f, hpos⟩ u - f u - 2 * futureMin ⟨f, hpos⟩ 0 + f 0 ≤ _
      linarith
    · exact hneg.atBot_add tendsto_const_nhds
  let p := reversedIncrementHalfPath 0 g
  have hp_eval (u : ℝ≥0) : p u = -g (-(u : ℝ)) := by
    simp [p, reversedIncrementHalfPath_apply, hg0]
  have h_ext (u : ℝ) (hu : 0 ≤ u) : futureGapExtension p u = -g (-u) := by
    change p u.toNNReal = _
    rw [hp_eval, Real.coe_toNNReal u hu]
  have h_tendsto : Tendsto (fun u : ℝ => -g (-u)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (hg.comp tendsto_neg_atTop_atBot)
  have hp : FutureAdmissible (futureGapExtension p) := by
    apply h_tendsto.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (h_ext u hu).symm
  rw [show reversedIncrementHalfPath 0 (futurePitmanPath ⟨f, hpos⟩) = p from rfl,
    reversedHalfQueueReadout_eq p hp t, hp_eval]
  -- Reverse the tail to use the two-sided workload identity on the past.
  have himage : (futureGapExtension p) '' Ici (t : ℝ) = -(g '' Iic (-(t : ℝ))) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [h_ext u (t.coe_nonneg.trans hu)]
      exact ⟨-u, show -u ≤ -(t : ℝ) from neg_le_neg hu, (neg_neg _).symm⟩
    · rintro ⟨u, hu, huz⟩
      refine ⟨-u, show (t : ℝ) ≤ -u from le_neg_of_le_neg hu, ?_⟩
      rw [h_ext _ (t.coe_nonneg.trans (le_neg_of_le_neg hu)), neg_neg, huz, neg_neg]
  rw [himage, Real.sInf_neg, neg_sub_neg]
  have hform (s : ℝ) :
      2 * sInf (f '' Ici s) - f s - 2 * sInf (f '' Ici 0) = g s := by
    change _ = 2 * sInf (f '' Ici s) - f s - 2 * sInf (f '' Ici 0) + f 0
    rw [hf0, add_zero]
  simpa only [hform] using pitman_two_sided_workload f hneg hpos (-(t : ℝ))

/-- The reversed scalar input increment reconstructed from the reversed output and its workload in
BBO Lemma 5.4. -/
private noncomputable def reverseQueueInputReadout (t : ℝ≥0) (p : C(ℝ≥0, ℝ)) : ℝ :=
  p t - 2 * (reversedHalfQueueReadout t p - reversedHalfQueueReadout 0 p)

/-- The scalar readout recovers the original reversed increment by reversedHalfQueueReadout_output
(BBO Lemma 5.4). -/
private theorem reverseQueueInputReadout_output (f : C(ℝ, ℝ))
    (hneg : Tendsto f atBot atBot) (hpos : FutureAdmissible f) (hf0 : f 0 = 0) (t : ℝ≥0) :
    reverseQueueInputReadout t (reversedIncrementHalfPath 0 (futurePitmanPath ⟨f, hpos⟩)) =
      reversedIncrementHalfPath 0 f t := by
  -- Subtract the workload difference and cancel the two future minima.
  rw [reverseQueueInputReadout, reversedHalfQueueReadout_output f hneg hpos hf0 t,
    reversedHalfQueueReadout_output f hneg hpos hf0 0]
  simp only [reversedIncrementHalfPath_apply, futurePitmanPath_zero, zero_sub, NNReal.coe_zero,
    neg_zero, hf0]
  simp only [futurePitmanPath, futureMin, ContinuousMap.coe_mk, hf0, add_zero]
  ring


/-- The reversed vector increment readout for one root in BBO Lemma 5.4. -/
private noncomputable def reversedRootInputReadout {n : ℕ} (p q : Fin n) (t : ℝ≥0)
    (y : Fin n → C(ℝ≥0, ℝ)) (j : Fin n) : ℝ :=
  y j t - futureWordRoot p q j *
    (reversedHalfQueueReadout t (y p - y q) - reversedHalfQueueReadout 0 (y p - y q))

/-- Each vector evaluation is measurable by measurable_reversedHalfQueueReadout (BBO Lemma 5.4). -/
private theorem measurable_reversedRootInputReadout {n : ℕ} (p q : Fin n) (t : ℝ≥0) :
    Measurable (reversedRootInputReadout p q t) := by
  -- Compose the scalar workload evaluations with the measurable output gap.
  apply Measurable.of_eval
  intro j
  have hgap : Measurable (fun y : Fin n → C(ℝ≥0, ℝ) => y p - y q) :=
    (measurable_pi_apply p).sub (measurable_pi_apply q)
  exact ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply j)).sub
    (measurable_const.mul (((measurable_reversedHalfQueueReadout t).comp hgap).sub
      ((measurable_reversedHalfQueueReadout 0).comp hgap)))

/-- The root readout recovers each previous reversed evaluation by reverseQueueInputReadout_output
(BBO Lemma 5.4). -/
private theorem reversedRootInputReadout_output {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (f : Fin n → C(ℝ, ℝ)) (hf : ∀ i, f i 0 = 0)
    (hneg : Tendsto (⇑(f p - f q)) atBot atBot) (hpos : FutureAdmissible (f p - f q))
    (t : ℝ≥0) (j : Fin n) :
    let gap := f p - f q
    let g := futurePitmanPath ⟨gap, hpos⟩
    let out := fun i => f i + (futureWordRoot p q i / 2) • (g - gap)
    reversedRootInputReadout p q t (fun i => reversedIncrementHalfPath 0 (out i)) j =
      reversedIncrementHalfPath 0 (f j) t := by
  intro gap g out
  -- Reduce the vector gap to the scalar output, then apply the inverse readout.
  have hg0 : gap 0 = 0 := by simp [gap, hf]
  have hgap : out p - out q = g := by
    ext u
    simp only [out, ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, futureWordRoot, ite_true, ite_eq_right hpq, ite_eq_right hpq.symm,
      sub_zero, zero_sub, gap]
    ring
  have hread : reversedIncrementHalfPath 0 (out p) - reversedIncrementHalfPath 0 (out q) =
      reversedIncrementHalfPath 0 g := by
    ext u
    rw [← hgap]
    simp only [ContinuousMap.sub_apply, reversedIncrementHalfPath_apply]
    ring
  have hrecover := reverseQueueInputReadout_output gap hneg hpos hg0 t
  have hlin :
      reversedIncrementHalfPath 0 (out j) t = reversedIncrementHalfPath 0 (f j) t +
        futureWordRoot p q j / 2 *
          (reversedIncrementHalfPath 0 g t - reversedIncrementHalfPath 0 gap t) := by
    simp only [out, reversedIncrementHalfPath_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
    ring
  rw [reversedRootInputReadout, hread, hlin]
  change reversedIncrementHalfPath 0 g t - 2 *
    (reversedHalfQueueReadout t (reversedIncrementHalfPath 0 g) -
      reversedHalfQueueReadout 0 (reversedIncrementHalfPath 0 g)) =
    reversedIncrementHalfPath 0 gap t at hrecover
  rw [← hrecover]
  ring


private theorem twoSidedRootUpdate_eq_add {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (f : Fin n → C(ℝ, ℝ)) (h : FutureAdmissible (f p - f q)) (j : Fin n) :
    twoSidedRootUpdate p q f j = f j + (futureWordRoot p q j / 2) •
      (futurePitmanPath ⟨f p - f q, h⟩ - (f p - f q)) := by
  -- Write the pair formula as a single correction along the root.
  ext t
  by_cases hjq : j = q
  · subst j
    simp [twoSidedRootUpdate, extendedFuturePitman, h, futureWordRoot, hpq.symm,
      smul_eq_mul]
    ring
  · by_cases hjp : j = p
    · subst j
      simp [twoSidedRootUpdate, extendedFuturePitman, h, futureWordRoot, hpq,
        smul_eq_mul]
      ring
    · simp [twoSidedRootUpdate, futureWordRoot, hjp, hjq]

private theorem reversed_root_output_gap {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (f : Fin n → C(ℝ, ℝ)) (h : FutureAdmissible (f p - f q)) :
    reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f p) -
      reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f q) =
      reversedIncrementHalfPath 0 (futurePitmanPath ⟨f p - f q, h⟩) := by
  -- Subtract the updated coordinates before taking reversed increments.
  rw [twoSidedRootUpdate_eq_add hpq f h p, twoSidedRootUpdate_eq_add hpq f h q]
  ext t
  simp [reversedIncrementHalfPath_apply, futureWordRoot, hpq, hpq.symm, smul_eq_mul]
  ring

/-- The actual two-sided root output recovers the previous reversed evaluation
by applying the one-root inverse in BBO Lemma 5.4 to the reversed output gap. -/
theorem reversedRootInputReadout_twoSidedRootUpdate {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (f : Fin n → C(ℝ, ℝ)) (hf : ∀ i, f i 0 = 0)
    (hneg : Tendsto (⇑(f p - f q)) atBot atBot)
    (hpos : FutureAdmissible (f p - f q)) (t : ℝ≥0) (j : Fin n) :
    let y := fun i => reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f i)
    let gap := y p - y q
    let m := fun u : ℝ≥0 =>
      sInf ((fun r : {r : ℚ // (u : ℝ) < (r : ℝ)} => gap (r.val : ℝ).toNNReal) '' univ)
    y j t - futureWordRoot p q j * ((gap t - m t) - (gap 0 - m 0)) =
      reversedIncrementHalfPath 0 (f j) t := by
  -- Substitute the actual output in the certified one-root identity.
  change reversedRootInputReadout p q t
    (fun i => reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f i)) j = _
  have h := reversedRootInputReadout_output hpq f hf hneg hpos t j
  rwa [show (fun i => reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f i)) =
    (fun i => reversedIncrementHalfPath 0 (f i + (futureWordRoot p q i / 2) •
      (futurePitmanPath ⟨f p - f q, hpos⟩ - (f p - f q)))) from
        funext fun i => congrArg _ (twoSidedRootUpdate_eq_add hpq f hpos i)]

/-- The actual reversed root output recovers the initial workload on admissible
paths by `pitman_two_sided_workload` (BBO Lemma 5.4). -/
theorem reversedRootWorkload_twoSidedRootUpdate {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (f : Fin n → C(ℝ, ℝ)) (hf : ∀ i, f i 0 = 0)
    (hneg : Tendsto (⇑(f p - f q)) atBot atBot)
    (hpos : FutureAdmissible (f p - f q)) :
    let gap := reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f p) -
      reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f q)
    gap 0 - sInf ((fun r : {r : ℚ // 0 < (r : ℝ)} => gap (r.val : ℝ).toNNReal) '' univ) =
      -sInf ((fun t => f p t - f q t) '' Ici (0 : ℝ)) := by
  -- The output gap is the scalar Pitman transform and the input gap starts at zero.
  change reversedHalfQueueReadout 0
    (reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f p) -
      reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f q)) = _
  rw [reversed_root_output_gap hpq f hpos]
  simpa only [NNReal.coe_zero, neg_zero, ContinuousMap.sub_apply, hf, sub_self, zero_sub]
    using reversedHalfQueueReadout_output (f p - f q) hneg hpos
      (by simp [hf]) 0

private def halfRationalEval (f : NonnegativePath) (t : ℚ) : ℝ :=
  f (t : ℝ).toNNReal

private theorem halfRationalEval_embedding : MeasurableEmbedding halfRationalEval := by
  -- A continuous half-path is determined by the images of the dense rational times.
  apply Measurable.measurableEmbedding
  · exact Measurable.of_eval fun t => ContinuousMap.measurable_eval (t : ℝ).toNNReal
  · intro f g h
    apply ContinuousMap.ext
    intro t
    have hd : DenseRange (fun q : ℚ => (q : ℝ).toNNReal) :=
      (show Function.Surjective Real.toNNReal from fun t => ⟨t, Real.toNNReal_coe⟩).denseRange.comp
        Rat.denseRange_cast continuous_real_toNNReal
    exact hd.induction_on t (isClosed_eq f.continuous g.continuous)
      (fun q => congrFun h q)

private noncomputable def reversedRootInputMap {n : ℕ} (p q : Fin n)
    (y : Fin n → NonnegativePath) (j : Fin n) : NonnegativePath :=
  halfRationalEval_embedding.invFun
    (fun t => reversedRootInputReadout p q (t : ℝ).toNNReal y j)

private theorem measurable_reversedRootInputMap {n : ℕ} (p q : Fin n) :
    Measurable (reversedRootInputMap p q) := by
  -- Lift the measurable rational evaluation sequence back to continuous paths.
  exact Measurable.of_eval fun j => halfRationalEval_embedding.measurable_invFun.comp
    (Measurable.of_eval fun t => (measurable_pi_apply j).comp
      (measurable_reversedRootInputReadout p q (t : ℝ).toNNReal))

private theorem reversedRootInputMap_output {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (f : Fin n → C(ℝ, ℝ)) (hf : ∀ i, f i 0 = 0)
    (hneg : Tendsto (⇑(f p - f q)) atBot atBot)
    (hpos : FutureAdmissible (f p - f q)) :
    reversedRootInputMap p q
      (fun i => reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f i)) =
      (fun i => reversedIncrementHalfPath 0 (f i)) := by
  -- The readout agrees with every rational evaluation of the original half-path.
  funext j
  have he : (fun t : ℚ => reversedRootInputReadout p q (t : ℝ).toNNReal
      (fun i => reversedIncrementHalfPath 0 (twoSidedRootUpdate p q f i)) j) =
      halfRationalEval (reversedIncrementHalfPath 0 (f j)) :=
    funext fun t => reversedRootInputReadout_twoSidedRootUpdate hpq f hf hneg hpos _ _
  rw [reversedRootInputMap, he, halfRationalEval_embedding.leftInverse_invFun]

private theorem brownian_gap_good
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → C(ℝ, ℝ)) (μ : Fin n → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j))
    {p q : Fin n} (hpq : μ q < μ p) :
    ∀ᵐ ω ∂P, (∀ j, X j ω 0 = 0) ∧
      Tendsto (⇑(X p ω - X q ω)) atBot atBot ∧ FutureAdmissible (X p ω - X q ω) := by
  let Z (j : Fin n) (ω : Ω) := X j ω - linearDriftPath (μ j)
  have hZ (j : Fin n) : IsTwoSidedBrownianReal (Z j) P := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using (hX j).2
  have hz : ∀ᵐ ω ∂P, ∀ j, X j ω 0 = 0 := ae_all_iff.mpr fun j =>
    (is_two_sided_brownian_with_drift_aemeasurable_zero_provider P _ _ _ (hX j)).2
  filter_upwards [hz, brownian_two_sided_ae_linear_growth_provider P Z
    (fun j => (hZ j).1) (fun j => (hZ j).2.1)] with ω hω hlin
  let δ := μ p - μ q
  have hδ : 0 < δ := sub_pos.mpr hpq
  obtain ⟨R, hR⟩ := (hlin (δ / 4) (by positivity)).1
  -- Bound the centered gap by half of its deterministic drift at either tail.
  have he (j : Fin n) (t : ℝ) : Z j ω t = X j ω t - μ j * t := by
    simp only [Z, ContinuousMap.sub_apply, linearDriftPath, ContinuousMap.coe_mk]
  refine ⟨hω, tendsto_atBot.mpr ?_, tendsto_atTop.mpr ?_⟩
  · intro b
    filter_upwards [eventually_le_atBot (min (-(R : ℝ)) (2 * b / δ))] with t ht
    have hl := ht.trans (min_le_left _ _)
    have hu := (le_div_iff₀ hδ).mp (ht.trans (min_le_right _ _))
    have hab : |t| = -t := abs_of_nonpos (by linarith [R.property])
    have hr : (R : ℝ) ≤ |t| := by rw [hab]; linarith
    have h₁ := (abs_le.mp (hR p t hr)).2
    have h₂ := (abs_le.mp (hR q t hr)).1
    rw [hab, he] at h₁ h₂
    change X p ω t - X q ω t ≤ b
    dsimp [δ] at h₁ h₂ hu
    linarith
  · intro b
    filter_upwards [eventually_ge_atTop (max (R : ℝ) (2 * b / δ))] with t ht
    have hl := (le_max_left _ _).trans ht
    have hu := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans ht)
    have hab : |t| = t := abs_of_nonneg (R.property.trans hl)
    have hr : (R : ℝ) ≤ |t| := by rw [hab]; exact hl
    have h₁ := (abs_le.mp (hR p t hr)).1
    have h₂ := (abs_le.mp (hR q t hr)).2
    rw [hab, he] at h₁ h₂
    change b ≤ X p ω t - X q ω t
    dsimp [δ] at h₁ h₂ hu
    linarith

private theorem reversedWordInput_readout
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → C(ℝ, ℝ)) (μ : Fin n → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j))
    (hi : iIndepFun X P) (w : List (Fin n × Fin n))
    (hw : ∀ r ∈ w, r.1 ≠ r.2 ∧ μ r.2 < μ r.1) :
    ∃ M : (Fin n → NonnegativePath) → Fin n → NonnegativePath, Measurable M ∧
      ∀ᵐ ω ∂P, M (fun j => reversedIncrementHalfPath 0
        (twoSidedRootWord w (fun i => X i ω) j)) =
        (fun j => reversedIncrementHalfPath 0 (X j ω)) := by
  induction w with
  | nil =>
    -- The empty word leaves the reversed half unchanged.
    exact ⟨id, measurable_id, ae_of_all _ fun _ => rfl⟩
  | cons r w ih =>
    have htail : ∀ s ∈ w, s.1 ≠ s.2 ∧ μ s.2 < μ s.1 :=
      fun s hs => hw s (List.mem_cons_of_mem _ hs)
    obtain ⟨M, hM, he⟩ := ih htail
    obtain ⟨hpq, hdrift⟩ := hw r (by simp)
    let Y (j : Fin n) (ω : Ω) := twoSidedRootWord w (fun i => X i ω) j
    -- The tail's vector law supplies coercivity and zero starts for the next inverse.
    have hlaw := positive_root_word_identDistrib P X μ hX hi w htail
    have hY (j : Fin n) : is_two_sided_brownian_with_drift (Y j) P 1 (μ j) :=
      brownian_drift_of_identDistrib (hX j) ((hlaw.comp (measurable_pi_apply j)).symm)
    refine ⟨M ∘ reversedRootInputMap r.1 r.2,
      hM.comp (measurable_reversedRootInputMap _ _), ?_⟩
    filter_upwards [he, brownian_gap_good P Y μ hY hdrift] with ω hω hg
    -- Undo the last applied root before invoking the inverse of the tail word.
    exact (congrArg M (reversedRootInputMap_output hpq _ hg.1 hg.2.1 hg.2.2)).trans hω

/-- The joint vector of initial simple-root workloads is independent of the
full canonical forward output in BBO Lemma 5.4. Uses
exists_positive_rootWord_last and brownian_complete_word_reverse_ae_eq. -/
theorem brownian_canonical_forward_indep_simple_workloads
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin (n + 1) → Ω → C(ℝ, ℝ)) (μ : Fin (n + 1) → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j))
    (hi : iIndepFun X P) (hμ : StrictAnti μ) :
    let Y := fun ω => brownianFutureWordOutput (pitmanCanonicalWord (n + 1)).reverse
      (fun j => X j ω)
    AEMeasurable (fun ω (i : Fin n) =>
      -sInf ((fun t => X i.castSucc ω t - X i.succ ω t) '' Ici (0 : ℝ))) P ∧
    IndepFun (fun ω j => forwardIncrementHalfPath 0 (Y ω j))
      (fun ω (i : Fin n) => -sInf ((fun t => X i.castSucc ω t - X i.succ ω t) '' Ici (0 : ℝ))) P
        := by
  intro Y
  let R := fun ω j => reversedIncrementHalfPath 0 (Y ω j)
  have hreconstruct (i : Fin n) : ∃ M : (Fin (n + 1) → NonnegativePath) → ℝ,
      Measurable M ∧ ∀ᵐ ω ∂P, M (R ω) =
        -sInf ((fun t => X i.castSucc ω t - X i.succ ω t) '' Ici (0 : ℝ)) := by
    -- Choose a complete word with this simple root applied first.
    obtain ⟨u, j, hw, hr, hp, hq, _⟩ := exists_positive_rootWord_last i
    let v := twoSidedConjugatedRoots (Equiv.refl (Fin (n + 1))) u
    let p := i.castSucc
    let q := i.succ
    have hpq : p < q := Fin.castSucc_lt_succ
    let W := fun ω => twoSidedRootUpdate p q (fun k => X k ω)
    have hroots : twoSidedConjugatedRoots (Equiv.refl _) (u ++ [j.val]) = v ++ [(p, q)] := by
      have h := twoSidedConjugatedRoots_snoc (Equiv.refl (Fin (n + 1))) u
        (⟨j.val, by omega⟩ : Fin (n + 1 - 1))
      change twoSidedConjugatedRoots (Equiv.refl _) (u ++ [j.val]) =
        v ++ [(futureWordFinSwaps (n + 1) u j.castSucc, futureWordFinSwaps (n + 1) u j.succ)] at h
      rw [h, hp, hq]
    have hpos := twoSidedConjugatedRoots_positive μ hμ _ hw [] _ rfl
    change ∀ r ∈ twoSidedConjugatedRoots (Equiv.refl _) (u ++ [j.val]),
      r.1 ≠ r.2 ∧ μ r.2 < μ r.1 at hpos
    rw [hroots] at hpos
    have hv r (h : r ∈ v) := hpos r (List.mem_append_left _ h)
    -- The first update preserves the vector law and hence the Brownian hypotheses.
    have hW : IdentDistrib W (fun ω k => X k ω) P P :=
      positive_root_output_vector_identDistrib P X μ hX hi p q hpq.ne (hμ hpq)
    have hWX (k : Fin (n + 1)) :=
      brownian_drift_of_identDistrib (hX k) ((hW.comp (measurable_pi_apply k)).symm)
    have hWi : iIndepFun (fun k ω => W ω k) P := by
      apply (iIndepFun_iff_map_fun_eq_pi_map (fun k =>
        (hW.comp (measurable_pi_apply k)).aemeasurable_fst)).2
      change P.map W = Measure.pi (fun k => P.map (fun ω => W ω k))
      have hm (k : Fin (n + 1)) : AEMeasurable (X k) P :=
        (hW.comp (measurable_pi_apply k)).aemeasurable_snd
      rw [hW.map_eq, (iIndepFun_iff_map_fun_eq_pi_map hm).1 hi]
      congr 1
      funext k
      exact (hW.comp (measurable_pi_apply k)).map_eq.symm
    obtain ⟨M, hM, hMe⟩ := reversedWordInput_readout P (fun k ω => W ω k) μ hWX hWi v hv
    have he := brownian_complete_word_reverse_ae_eq P X μ hX hμ _ hw hr
    -- Identify the common reversed output and undo the tail to read the first workload.
    refine ⟨fun y => reversedHalfQueueReadout 0 (M y p - M y q),
      (measurable_reversedHalfQueueReadout 0).comp
        (((measurable_pi_apply p).comp hM).sub ((measurable_pi_apply q).comp hM)), ?_⟩
    filter_upwards [he, hMe, brownian_gap_good P X μ hX (hμ hpq)] with ω he hMe hg
    have hEq : (fun k => reversedIncrementHalfPath 0
        (twoSidedRootWord v (W ω) k)) = R ω := by
      change (fun k => reversedIncrementHalfPath 0
        (twoSidedRootWord (twoSidedConjugatedRoots (Equiv.refl _) (u ++ [j.val]))
          (fun l => X l ω) k)) = R ω at he
      rwa [hroots, twoSidedRootWord_snoc] at he
    change M (fun k => reversedIncrementHalfPath 0 (twoSidedRootWord v (W ω) k)) =
      (fun k => reversedIncrementHalfPath 0 (W ω k)) at hMe
    rw [hEq] at hMe
    have hwork := reversedRootWorkload_twoSidedRootUpdate hpq.ne (fun k => X k ω)
      hg.1 hg.2.1 hg.2.2
    change reversedHalfQueueReadout 0
      (reversedIncrementHalfPath 0 (W ω p) - reversedIncrementHalfPath 0 (W ω q)) = _ at hwork
    exact (congrArg (fun z : Fin (n + 1) → NonnegativePath =>
      reversedHalfQueueReadout 0 (z p - z q)) hMe).trans hwork
  -- Combine every coordinate as a function of one reversed vector, including Fin 0.
  choose M hM hread using hreconstruct
  have hroot := twoSidedConjugatedRoots_positive μ hμ _
    (futureWordFinSwaps_canonical_positive (n + 1)) [] _ rfl
  have hblocks := brownian_positive_word_halves_indep P X μ hX hi _ hroot
  have hM' : Measurable (fun y i => M i y) := Measurable.of_eval hM
  have hread' := (ae_all_iff.mpr hread).mono fun _ h => funext h
  have hlaw := positive_root_word_identDistrib P X μ hX hi _ hroot
  have hR : AEMeasurable R P := (Measurable.of_eval fun j =>
    (continuous_reversedIncrementHalfPath 0).measurable.comp (measurable_pi_apply j)
    ).comp_aemeasurable hlaw.aemeasurable_fst
  exact ⟨(hM'.comp_aemeasurable hR).congr hread',
    (hblocks.symm.comp measurable_id hM').congr (ae_of_all _ fun _ => rfl) hread'⟩

/-- The opening conditioning step of BBO Theorem 5.6. Conditioning on strict survival at every
nonnegative time
after a strict start shift preserves the law of the full canonical forward
output of the centered input. Uses shifted_strict_chamber_iff_simple_workloads
and the independence input from Lemma 5.4. -/
theorem brownian_canonical_forward_cond_strict_survival
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin (n + 1) → Ω → C(ℝ, ℝ)) (μ x : Fin (n + 1) → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j))
    (hi : iIndepFun X P) (hμ : StrictAnti μ) (_hx : StrictAnti x) :
    let E := {ω | ∀ t : ℝ≥0, StrictAnti (fun j => x j + X j ω (t : ℝ))}
    P E ≠ 0 →
    (ProbabilityTheory.cond P E).map (fun ω j => forwardIncrementHalfPath 0
      (brownianFutureWordOutput (pitmanCanonicalWord (n + 1)).reverse (fun i => X i ω) j)) =
      P.map (fun ω j => forwardIncrementHalfPath 0 (X j ω)) := by
  intro E hE
  let F := fun ω j => forwardIncrementHalfPath 0
    (brownianFutureWordOutput (pitmanCanonicalWord (n + 1)).reverse (fun i => X i ω) j)
  let V := fun ω (i : Fin n) => -sInf ((fun t => X i.castSucc ω t - X i.succ ω t) '' Ici (0 : ℝ))
  let S := {v : Fin n → ℝ | ∀ i, v i < x i.castSucc - x i.succ}
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i : Fin n, {v : Fin n → ℝ | v i < x i.castSucc - x i.succ} by
      ext v; simp [S]]
    exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const
  have hlaw := brownian_canonical_forward_identDistrib P X μ hX hi hμ 0
  have hF : AEMeasurable F P := hlaw.aemeasurable_fst
  obtain ⟨hV, hI⟩ := brownian_canonical_forward_indep_simple_workloads P X μ hX hi hμ
  have hg := ae_all_iff.mpr fun i : Fin n =>
    (brownian_gap_good P X μ hX (hμ (Fin.castSucc_lt_succ (i := i)))).mono fun _ h => h.2.2
  -- The measurable threshold event agrees with the literal all-time survival event.
  have heq : E =ᵐ[P] hV.mk V ⁻¹' S := by
    filter_upwards [hg, hV.ae_eq_mk] with ω hgood hω
    apply propext
    change (∀ t : ℝ≥0, StrictAnti (fun j => x j + X j ω (t : ℝ))) ↔ hV.mk V ω ∈ S
    rw [← hω]
    have hiff := shifted_strict_chamber_iff_simple_workloads x (fun j => X j ω) hgood
    exact ⟨fun h => hiff.mp (fun t ht => h ⟨t, ht⟩), fun h t => hiff.mpr h t t.property⟩
  have hcond : ProbabilityTheory.cond P E = ProbabilityTheory.cond P (hV.mk V ⁻¹' S) := by
    unfold ProbabilityTheory.cond
    rw [Measure.restrict_congr_set heq, measure_congr heq]
  -- Transfer conditioning and maps through the almost-everywhere representatives.
  change (ProbabilityTheory.cond P E).map F = _
  rw [hcond, Measure.map_congr ((cond_absolutelyContinuous).ae_eq hF.ae_eq_mk),
    map_cond_preimage_of_indep P _ _ hF.measurable_mk hV.measurable_mk
      (hI.congr hF.ae_eq_mk hV.ae_eq_mk) hS (by rwa [← measure_congr heq]),
    ← Measure.map_congr hF.ae_eq_mk]
  exact hlaw.map_eq

/-- The opening conditioning step of BBO Theorem 5.6 for a shifted start.
Reanchoring cancels the starting shift, and Lemma 5.4 supplies workload independence. -/
theorem brownian_shifted_start_conditioned_word_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin (n + 1) → Ω → C(ℝ, ℝ)) (μ x : Fin (n + 1) → ℝ)
    (hX : ∀ j, is_two_sided_brownian_with_drift (X j) P 1 (μ j))
    (hi : iIndepFun X P) (hμ : StrictAnti μ) (hx : StrictAnti x) :
    let Z := fun ω j => X j ω + ContinuousMap.const ℝ (x j)
    let E := {ω | ∀ t : ℝ≥0, StrictAnti (fun j => Z ω j (t : ℝ))}
    P E ≠ 0 →
    (ProbabilityTheory.cond P E).map (fun ω j => forwardIncrementHalfPath 0
      (brownianFutureWordOutput (pitmanCanonicalWord (n + 1)).reverse
        (fun i => reanchorPath 0 (Z ω i)) j)) =
      P.map (fun ω j => forwardIncrementHalfPath 0 (X j ω)) := by
  intro Z E hE
  have hz : ∀ᵐ ω ∂P, ∀ i, X i ω 0 = 0 := ae_all_iff.mpr fun i =>
    (is_two_sided_brownian_with_drift_aemeasurable_zero_provider P _ _ _ (hX i)).2
  -- The conditioned measure inherits the original zero starts, so centering cancels the shift.
  have hc : (fun ω i => reanchorPath 0 (Z ω i)) =ᵐ[ProbabilityTheory.cond P E]
      (fun ω i => X i ω) := by
    filter_upwards [cond_absolutelyContinuous.ae_le hz] with ω hω
    funext i
    ext t
    simp [reanchorPath, Z, hω i]
  have he : E = {ω | ∀ t : ℝ≥0, StrictAnti (fun j => x j + X j ω (t : ℝ))} := by
    ext ω
    simp only [E, Z, mem_ofPred_eq, ContinuousMap.add_apply, ContinuousMap.const_apply, add_comm]
  have hout : (fun ω j => forwardIncrementHalfPath 0
      (brownianFutureWordOutput (pitmanCanonicalWord (n + 1)).reverse
        (fun i => reanchorPath 0 (Z ω i)) j)) =ᵐ[ProbabilityTheory.cond P E]
      (fun ω j => forwardIncrementHalfPath 0
        (brownianFutureWordOutput (pitmanCanonicalWord (n + 1)).reverse (fun i => X i ω) j)) :=
    hc.fun_comp (fun f j => forwardIncrementHalfPath 0
      (brownianFutureWordOutput (pitmanCanonicalWord (n + 1)).reverse f j))
  rw [Measure.map_congr hout, he]
  exact brownian_canonical_forward_cond_strict_survival P X μ x hX hi hμ hx (he ▸ hE)

end PathLaws.DL
