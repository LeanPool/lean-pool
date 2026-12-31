/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianShortExitGeometry
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianConcreteUpperTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianStationaryIncrementGaussian
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.DeterministicStop
import Mathlib.Tactic

/-! # Far tails of finite Brownian bulk increments

The last-row extension and time cut of DOV §2, `E:lp-gaps`, give the far
range in Brownian tail route Step 5, using the quadratic bound of Step 2.
The increment is oriented according to the correction to `P:dyson-tails`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace PathLaws.DL

private def prefixTuple {k : ℕ} (s h : ℝ≥0)
    (γ : jumpSimplex k (shortExitInterval 0 (s + h) zero_le)) :
    jumpSimplex k (shortExitInterval 0 s zero_le) :=
  ⟨fun i => min (γ.val i) s, ⟨⟨fun i => le_min (γ.property.1.1 i) s.val_nonneg,
    fun _ => min_le_right _ _⟩,
    fun _ _ hij => min_le_min_right _ (γ.property.2 hij)⟩⟩

private def suffixTuple {k : ℕ} (s h : ℝ≥0)
    (γ : jumpSimplex k (shortExitInterval 0 (s + h) zero_le)) :
    jumpSimplex k (shortExitInterval s (s + h) le_self_add) :=
  ⟨fun i => max (γ.val i) s, ⟨⟨fun _ => le_max_right _ _,
    fun i => max_le (γ.property.1.2 i)
      (show (s : ℝ) ≤ ((s + h : ℝ≥0) : ℝ) from
        le_add_of_nonneg_right (NNReal.coe_nonneg h))⟩,
    fun _ _ hij => max_le_max_right _ (γ.property.2 hij)⟩⟩

private theorem length_cut {k : ℕ} (f : RowProfiles k) (s h : ℝ≥0)
    (γ : jumpSimplex k (shortExitInterval 0 (s + h) zero_le)) :
    pathLength f (shortExitInterval 0 s zero_le) (prefixTuple s h γ) +
      pathLength f (shortExitInterval s (s + h) le_self_add) (suffixTuple s h γ) =
      pathLength f (shortExitInterval 0 (s + h) zero_le) γ := by
  -- The constant tuple accounts for the common seam, also with no jumps.
  let σ : jumpSimplex k (shortExitInterval s s le_rfl) :=
    ⟨fun _ => s, ⟨⟨fun _ => le_rfl, fun _ => le_rfl⟩, fun _ _ _ => le_rfl⟩⟩
  have he (j : Fin (k + 2)) : Simplex.withEndpoints k (s : ℝ) s σ.val j = s := by
    refine Fin.cases rfl (fun i => ?_) j
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc, σ]
  have hz : pathLength f (shortExitInterval s s le_rfl) σ = 0 := by
    simp only [pathLength, shortExitInterval, he, sub_self, Finset.sum_const_zero]
  -- At each jump min and max permute its original time and the seam.
  have hg : gapSum f (prefixTuple s h γ) + gapSum f (suffixTuple s h γ) =
      gapSum f γ + gapSum f σ := by
    simp only [gapSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change gap f i (min (γ.val i) s) + gap f i (max (γ.val i) s) =
      gap f i (γ.val i) + gap f i s
    by_cases hi : γ.val i ≤ s
    · rw [min_eq_left hi, max_eq_right hi]
    · rw [min_eq_right (le_of_not_ge hi), max_eq_left (le_of_not_ge hi), add_comm]
  -- The four endpoint-minus-gap identities cancel the zero-length seam.
  have hσ := pathLength_eq_endpoints_sub_gapSum_aux f _ σ
  rw [hz] at hσ
  rw [pathLength_eq_endpoints_sub_gapSum_aux,
    pathLength_eq_endpoints_sub_gapSum_aux, pathLength_eq_endpoints_sub_gapSum_aux]
  dsimp only [shortExitInterval] at hg hσ ⊢
  linarith only [hg, hσ]

private def translatedTuple {k : ℕ} (s h : ℝ≥0)
    (γ : jumpSimplex k (shortExitInterval s (s + h) le_self_add)) :
    jumpSimplex k (shortExitInterval 0 h zero_le) :=
  ⟨fun i => γ.val i - s, by
    refine ⟨⟨fun i => sub_nonneg.mpr (γ.property.1.1 i), ?_⟩,
      fun _ _ hij => sub_le_sub_right (γ.property.2 hij) _⟩
    intro i
    have hi := γ.property.1.2 i
    change γ.val i ≤ (s : ℝ) + h at hi
    change γ.val i - (s : ℝ) ≤ h
    linarith only [hi]⟩

private theorem endpoints_translate {k : ℕ} (s h : ℝ≥0)
    (γ : jumpSimplex k (shortExitInterval s (s + h) le_self_add))
    (j : Fin (k + 2)) :
    Simplex.withEndpoints k (s : ℝ) (s + h) γ.val j =
      (s : ℝ) + Simplex.withEndpoints k 0 (h : ℝ) (translatedTuple s h γ).val j := by
  refine Fin.cases (by simp only [Simplex.withEndpoints, Fin.cons_zero, add_zero])
    (fun i => ?_) j
  refine Fin.lastCases ?_ (fun _ => ?_) i
  · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
  · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc, translatedTuple]
    ring

private theorem endpoint_nonneg {k : ℕ} (h : ℝ≥0)
    (γ : jumpSimplex k (shortExitInterval 0 h zero_le)) (j : Fin (k + 2)) :
    0 ≤ Simplex.withEndpoints k 0 (h : ℝ) γ.val j := by
  refine Fin.cases le_rfl (fun i => ?_) j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last] using (NNReal.coe_nonneg h)
  · simpa only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
      shortExitInterval, NNReal.coe_zero] using γ.property.1.1 i

private theorem length_translate (n : ℕ+) (s h : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ))
    (γ : jumpSimplex (n.val - 1) (shortExitInterval s (s + h) le_self_add)) :
    pathLength (shortExitBulkProfiles n g) (shortExitInterval s (s + h) le_self_add) γ =
      pathLength (shortExitBulkProfiles n (fun i => brownianIncrementPath s (g i)))
        (shortExitInterval 0 h zero_le) (translatedTuple s h γ) := by
  -- Every endpoint translates, including the two prescribed endpoints.
  have hp (j : Fin (n.val - 1 + 1)) (t : ℝ) (ht : 0 ≤ t) :
      shortExitBulkProfiles n g j ((s : ℝ) + t) =
        shortExitBulkProfiles n (fun i => brownianIncrementPath s (g i)) j t +
          g ⟨j.val + 1, by have := n.pos; omega⟩ s := by
    have ht' : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal _ ht
    have hl := shortExitBulkProfiles_apply n g j (s + Real.toNNReal t)
    have hr := shortExitBulkProfiles_apply n (fun i => brownianIncrementPath s (g i))
      j (Real.toNNReal t)
    simp only [NNReal.coe_add, ht'] at hl hr
    rw [hl, hr]
    simp only [brownianIncrementPath, ContinuousMap.coe_mk, sub_add_cancel]
  -- The same row offset occurs at entry and exit, so it cancels.
  apply Finset.sum_congr rfl
  intro j _
  simp only [shortExitInterval, NNReal.coe_add, NNReal.coe_zero]
  rw [endpoints_translate, endpoints_translate,
    hp j _ (endpoint_nonneg h (translatedTuple s h γ) j.succ),
    hp j _ (endpoint_nonneg h (translatedTuple s h γ) j.castSucc)]
  ring

/-- Extending the last row and cutting every weak jump tuple at the seam
bound the bulk increment, including zero durations (DOV §2, `E:lp-gaps`;
Brownian tail route Step 5). -/
theorem shortExitBulkValue_increment_bounds (n : ℕ+) (s h : ℝ≥0)
    (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) :
    brownianIncrementPath s (g (Fin.last n.val)) h ≤
        shortExitBulkValue n 0 (s + h) zero_le g - shortExitBulkValue n 0 s zero_le g ∧
      shortExitBulkValue n 0 (s + h) zero_le g - shortExitBulkValue n 0 s zero_le g ≤
        shortExitBulkValue n 0 h zero_le (fun i => brownianIncrementPath s (g i)) := by
  let f := shortExitBulkProfiles n g
  obtain ⟨α, hα, hαmax⟩ := lastPassage_attained_ordinary f (shortExitInterval 0 s zero_le)
  obtain ⟨γ, hγ, hγmax⟩ := lastPassage_attained_ordinary f (shortExitInterval 0 (s + h) zero_le)
  constructor
  · -- Keep the attaining earlier jumps and extend only the last row.
    let β : jumpSimplex (n.val - 1) (shortExitInterval 0 (s + h) zero_le) :=
      ⟨α.val, ⟨⟨α.property.1.1, fun i => (α.property.1.2 i).trans
        (show (s : ℝ) ≤ ((s + h : ℝ≥0) : ℝ) from
          le_add_of_nonneg_right (NNReal.coe_nonneg h))⟩, α.property.2⟩⟩
    have hb := hγmax β
    rw [hγ] at hb
    have he : pathLength f (shortExitInterval 0 (s + h) zero_le) β =
        pathLength f (shortExitInterval 0 s zero_le) α +
          (g (Fin.last n.val) (s + h) - g (Fin.last n.val) s) := by
      rw [pathLength_eq_endpoints_sub_gapSum_aux, pathLength_eq_endpoints_sub_gapSum_aux]
      have hi : (⟨(Fin.last (n.val - 1)).val + 1, by have := n.pos; omega⟩ :
          Fin (n.val + 1)) = Fin.last n.val := by
        apply Fin.ext
        simp only [Fin.val_last]
        have := n.pos
        omega
      change f (Fin.last (n.val - 1)) ((s + h : ℝ≥0) : ℝ) - f 0 0 - gapSum f α =
        (f (Fin.last (n.val - 1)) s - f 0 0 - gapSum f α) + _
      simp only [f, shortExitBulkProfiles_apply, hi]
      ring
    rw [he, hα] at hb
    change g (Fin.last n.val) (s + h) - g (Fin.last n.val) s ≤ _
    change g (Fin.last n.val) (s + h) - g (Fin.last n.val) s ≤
      lastPassage f (shortExitInterval 0 (s + h) zero_le) -
        lastPassage f (shortExitInterval 0 s zero_le)
    exact (le_sub_iff_add_le).2 (by simpa only [add_comm] using hb)
  · -- Clip above and below the seam, then translate the entire suffix.
    obtain ⟨δ, hδ, hδmax⟩ := lastPassage_attained_ordinary
      (shortExitBulkProfiles n (fun i => brownianIncrementPath s (g i)))
      (shortExitInterval 0 h zero_le)
    have hp := (hαmax (prefixTuple s h γ)).trans_eq hα
    have hs := (hδmax (translatedTuple s h (suffixTuple s h γ))).trans_eq hδ
    rw [← length_translate] at hs
    have he := length_cut f s h γ
    rw [hγ] at he
    change lastPassage f (shortExitInterval 0 (s + h) zero_le) -
      lastPassage f (shortExitInterval 0 s zero_le) ≤ lastPassage (shortExitBulkProfiles n
      (fun i => brownianIncrementPath s (g i))) (shortExitInterval 0 h zero_le)
    change pathLength f (shortExitInterval s (s + h) le_self_add) (suffixTuple s h γ) ≤ _ at hs
    linarith only [hp, hs, he]

/-- Fixed-time Brownian reanchoring is measurable on continuous paths
(the deterministic-time Markov input to Brownian tail route Step 5). -/
theorem measurable_brownianIncrementPath (s : ℝ≥0) :
    Measurable (brownianIncrementPath s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval (s + t)).sub (ContinuousMap.measurable_eval s)

/-- Reanchoring each rectangle row is measurable (Brownian tail route Step 5). -/
theorem measurable_rectangleBrownianIncrements (n : ℕ+) (s : ℝ≥0) :
    Measurable (fun g : Fin (n.val + 1) → C(ℝ≥0, ℝ) =>
      fun i => brownianIncrementPath s (g i)) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_brownianIncrementPath s).comp (measurable_pi_apply i)

/-- The bulk readout on any ordered nonnegative interval is measurable
(DOV §2, `E:lp-gaps`; Brownian tail route Step 5). -/
theorem measurable_shortExitBulkValue (n : ℕ+) (u T : ℝ≥0) (hu : u ≤ T) :
    Measurable (shortExitBulkValue n u T hu) := by
  have hc : Continuous (shortExitBulkProfiles n) := by
    apply continuous_pi
    intro i
    exact (ContinuousMap.continuous_precomp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply _)
  exact (measurable_lastPassage_profiles (shortExitInterval u T hu)).comp hc.measurable

/-- Fixed-time future increments preserve the whole rectangle Brownian input
law (`eq:BDPstatcoupling`, Brownian tail route Step 5). -/
theorem measurePreserving_rectangleBrownianIncrements (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (s : ℝ≥0) :
    MeasurePreserving (fun g i => brownianIncrementPath s (g i))
      (rectangleBrownianInputLaw n P) (rectangleBrownianInputLaw n P) := by
  obtain ⟨_, _, hG, _⟩ := rectangle_input_law n P hB hind
  let μ := fun i : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M i)
  have (i : Fin (n.val + 1)) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff
      (brownian_continuousPath_aemeasurable P _ (hG i))).2 inferInstance
  have hi (i : Fin (n.val + 1)) : (μ i).map (brownianIncrementPath s) = μ i :=
    map_brownianIncrementPath ⟨μ i, inferInstance⟩
      (brownian_continuousPath_map P _ (hG i)) s
  have (i : Fin (n.val + 1)) : IsProbabilityMeasure ((μ i).map (brownianIncrementPath s)) :=
    hi i ▸ inferInstance
  refine ⟨measurable_rectangleBrownianIncrements n s, ?_⟩
  change (Measure.pi μ).map _ = Measure.pi μ
  rw [Measure.pi_map_pi (fun _ => (measurable_brownianIncrementPath s).aemeasurable)]
  simp_rw [hi]

/-- Each row evaluation under the rectangle input law is centered Gaussian
with variance its time (`eq:BDPstatcoupling`, Brownian tail route Step 5). -/
theorem rectangleBrownianInput_eval_hasLaw (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (i : Fin (n.val + 1)) (h : ℝ≥0) :
    HasLaw (fun g => g i h) (gaussianReal 0 h) (rectangleBrownianInputLaw n P) := by
  obtain ⟨_, _, hG, _⟩ := rectangle_input_law n P hB hind
  let μ := fun j : Fin (n.val + 1) => P.map (fun M => rectangleBrownianInput M j)
  have (j : Fin (n.val + 1)) : IsProbabilityMeasure (μ j) :=
    (Measure.isProbabilityMeasure_map_iff
      (brownian_continuousPath_aemeasurable P _ (hG j))).2 inferInstance
  exact ((brownian_continuousPath_map P _ (hG i)).toIsPreBrownianReal.hasLaw_eval h).comp
    (measurePreserving_eval μ i).hasLaw

/-- The far tail of a finite bulk increment is Gaussian, uniformly in its
starting time (Brownian tail route Steps 2 and 5; corrected DOV
`P:dyson-tails`). Both cutoffs are weak inequalities. -/
theorem brownian_bulk_increment_far_tail (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (s h : ℝ≥0) (hh : 0 < h) (m d : ℝ)
    (hm : 4 * Real.sqrt (n.val : ℝ) ≤ m)
    (hd : 0 ≤ d) (hdm : d ≤ m * Real.sqrt (h : ℝ) / 2) :
    (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) ≤
      |shortExitBulkValue n 0 (s + h) zero_le g -
        shortExitBulkValue n 0 s zero_le g - d|} ≤
      2 * Real.exp (-(m ^ 2) / 8) := by
  let ν := rectangleBrownianInputLaw n P
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  let R := fun (g : Fin (n.val + 1) → C(ℝ≥0, ℝ)) i => brownianIncrementPath s (g i)
  let x := m * Real.sqrt (h : ℝ) / 2
  let A := {g | 2 * Real.sqrt ((n.val : ℝ) * h) + x ≤ shortExitBulkValue n 0 h zero_le g}
  let B := {g : Fin (n.val + 1) → C(ℝ≥0, ℝ) | g (Fin.last n.val) h ≤ -x}
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ 4 * Real.sqrt (n.val : ℝ)).trans hm
  have hx : 0 ≤ x := by positivity
  -- The far cutoff leaves a full shape term in the upper branch.
  have hshape : 2 * Real.sqrt ((n.val : ℝ) * h) ≤ x := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ (n.val : ℝ))]
    dsimp only [x]
    nlinarith only [mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (h : ℝ))]
  have hsub : {g | m * Real.sqrt (h : ℝ) ≤
      |shortExitBulkValue n 0 (s + h) zero_le g - shortExitBulkValue n 0 s zero_le g - d|} ⊆
      R ⁻¹' A ∪ R ⁻¹' B := by
    intro g hg
    change m * Real.sqrt (h : ℝ) ≤
      |shortExitBulkValue n 0 (s + h) zero_le g - shortExitBulkValue n 0 s zero_le g - d| at hg
    obtain ⟨hlower, hupper⟩ := shortExitBulkValue_increment_bounds n s h g
    rcases le_abs.mp hg with hg | hg
    · left
      change 2 * Real.sqrt ((n.val : ℝ) * h) + x ≤ shortExitBulkValue n 0 h zero_le (R g)
      dsimp only [x] at hshape ⊢
      change _ ≤ shortExitBulkValue n 0 h zero_le (R g) at hupper
      linarith only [hg, hupper, hshape, hd]
    · right
      change brownianIncrementPath s (g (Fin.last n.val)) h ≤ -x
      dsimp only [x]
      linarith only [hg, hlower, hdm]
  -- Both comparison events are measurable on the original input law.
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (measurable_shortExitBulkValue n 0 h zero_le)
  have hBset : MeasurableSet B := measurableSet_le
    ((ContinuousMap.measurable_eval h).comp (measurable_pi_apply (Fin.last n.val)))
    measurable_const
  have hR := measurePreserving_rectangleBrownianIncrements n P hB hind s
  have hu : ν.real A ≤ Real.exp (-(x ^ 2 / (2 * (h : ℝ)))) := by
    simpa only [A, shortExitBulkValue_zero] using
      brownian_bulk_upper_tail_quadratic n h hh x hx P hB hind
  have hl : ν.real B ≤ Real.exp (-(x ^ 2 / (2 * (h : ℝ)))) := by
    simpa only [B, neg_div] using
      (measure_tails_le_of_hasLaw_gaussianReal
        (rectangleBrownianInput_eval_hasLaw n P hB hind (Fin.last n.val) h) hh x hx).2
  -- Pull back both marginal tails; no independence at the seam is used.
  have hexp : x ^ 2 / (2 * (h : ℝ)) = m ^ 2 / 8 := by
    dsimp only [x]
    rw [div_pow, mul_pow, Real.sq_sqrt (NNReal.coe_nonneg h)]
    field_simp [ne_of_gt (show 0 < (h : ℝ) from hh)]
    ring
  calc
    _ ≤ ν.real (R ⁻¹' A ∪ R ⁻¹' B) := measureReal_mono hsub
    _ ≤ ν.real (R ⁻¹' A) + ν.real (R ⁻¹' B) := measureReal_union_le _ _
    _ = ν.real A + ν.real B := by
      rw [hR.measureReal_preimage hA.nullMeasurableSet,
        hR.measureReal_preimage hBset.nullMeasurableSet]
    _ ≤ Real.exp (-(x ^ 2 / (2 * (h : ℝ)))) + Real.exp (-(x ^ 2 / (2 * (h : ℝ)))) :=
      add_le_add hu hl
    _ = 2 * Real.exp (-(m ^ 2) / 8) := by rw [hexp, neg_div]; ring

/-- The same far cutoff handles every nonnegative centering up to the
duration in the finite `n^(2/3)` window (Brownian tail route Step 5;
corrected DOV `P:dyson-tails`). -/
theorem brownian_bulk_increment_far_tail_of_duration_le (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (s h : ℝ≥0) (hh : 0 < h) (A : ℝ) (hA : 0 < A)
    (hscale : (h : ℝ) ≤ A * (n.val : ℝ) ^ ((2 : ℝ) / 3))
    (m d : ℝ) (hm : max 4 (2 * Real.sqrt A) * Real.sqrt (n.val : ℝ) ≤ m)
    (hd : 0 ≤ d) (hdh : d ≤ (h : ℝ)) :
    (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) ≤
      |shortExitBulkValue n 0 (s + h) zero_le g -
        shortExitBulkValue n 0 s zero_le g - d|} ≤
      2 * Real.exp (-(m ^ 2) / 8) := by
  have hn : 1 ≤ (n.val : ℝ) := by exact_mod_cast n.pos
  have hm4 : 4 * Real.sqrt (n.val : ℝ) ≤ m :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hm
  have hmA : 2 * Real.sqrt A * Real.sqrt (n.val : ℝ) ≤ m :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans hm
  -- The n^(2/3) duration bound is at most A*n because n is positive integral.
  have hhN : (h : ℝ) ≤ A * (n.val : ℝ) := hscale.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hn (by norm_num)) hA.le)
  have hsqrt : Real.sqrt (h : ℝ) ≤ Real.sqrt A * Real.sqrt (n.val : ℝ) := by
    simpa only [Real.sqrt_mul hA.le] using Real.sqrt_le_sqrt hhN
  have hmh : 2 * Real.sqrt (h : ℝ) ≤ m := by linarith only [hsqrt, hmA]
  have hdm : d ≤ m * Real.sqrt (h : ℝ) / 2 := by
    have he := Real.sq_sqrt (NNReal.coe_nonneg h)
    have hb := mul_le_mul_of_nonneg_right hmh (Real.sqrt_nonneg (h : ℝ))
    nlinarith only [hdh, he, hb]
  exact brownian_bulk_increment_far_tail n P hB hind s h hh m d hm4 hd hdm

/-- Centering by the duration itself satisfies the far Gaussian estimate
throughout the finite `n^(2/3)` window (Brownian tail route Step 5;
corrected DOV `P:dyson-tails`). -/
theorem brownian_bulk_increment_far_tail_centered (n : ℕ+)
    (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (s h : ℝ≥0) (hh : 0 < h) (A : ℝ) (hA : 0 < A)
    (hscale : (h : ℝ) ≤ A * (n.val : ℝ) ^ ((2 : ℝ) / 3))
    (m : ℝ) (hm : max 4 (2 * Real.sqrt A) * Real.sqrt (n.val : ℝ) ≤ m) :
    (rectangleBrownianInputLaw n P).real {g | m * Real.sqrt (h : ℝ) ≤
      |shortExitBulkValue n 0 (s + h) zero_le g -
        shortExitBulkValue n 0 s zero_le g - (h : ℝ)|} ≤
      2 * Real.exp (-(m ^ 2) / 8) :=
  brownian_bulk_increment_far_tail_of_duration_le n P hB hind s h hh A hA hscale
    m h hm (NNReal.coe_nonneg h) le_rfl

end PathLaws.DL

end
