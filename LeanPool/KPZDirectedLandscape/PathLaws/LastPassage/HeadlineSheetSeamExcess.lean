/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySeamExcessTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualMetricLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDisjointJointLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineAiryGaussianIncrement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineBrownianEnvironment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetOnePointTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetSymmetries

/-! # Headline sheet seam excess -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local notation "Curve" => C(ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

private theorem measurable_detrendedRow : Measurable airySheetDetrendedZeroRow := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  exact (ContinuousMap.measurable_eval (0, z)).add measurable_const

-- The zero-row coupling in DOV `D:airy-sheet` (ii) identifies the whole curve.
private theorem detrendedZeroRow_law (L : ProbabilityMeasure LineEnsemble)
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ) :
    σ.toMeasure.map airySheetDetrendedZeroRow = L.toMeasure.map airySheetActualTopRow := by
  obtain ⟨_, π, hfst, hsnd, hrow⟩ := hσ
  have hf := congrArg ProbabilityMeasure.toMeasure hfst
  have hs := congrArg ProbabilityMeasure.toMeasure hsnd
  simp only [ProbabilityMeasure.toMeasure_map] at hf hs
  rw [← hs, ← hf, Measure.map_map measurable_detrendedRow measurable_snd,
    Measure.map_map measurable_airySheet_actualTopRow measurable_fst]
  apply Measure.map_congr
  filter_upwards [hrow] with w hw
  ext z
  change w.2 (0, z) + z ^ 2 = w.1 0 z + z ^ 2
  rw [hw.1 z]

private abbrev reverseCurve (f : Curve) : Curve :=
  f.comp ⟨fun z => -z, continuous_neg⟩

private theorem topRow_reverse_law (L : ProbabilityMeasure LineEnsemble)
    (hL : Tendsto paddedLaw atTop (𝓝 L)) :
    (L.toMeasure.map airySheetActualTopRow).map reverseCurve =
      L.toMeasure.map airySheetActualTopRow := by
  -- Identify the padded limit carrying the rectangle certificates for reflection.
  obtain ⟨P, hP, _, hrect⟩ := rescaledMelon_actual_ordered_padded_path_limit paddedLaw
    (fun _ => ProbabilityMeasure.toMeasure_map _)
  have heq : P = L := tendsto_nhds_unique hP hL
  subst P
  -- Project the reflection of the first row and add the even parabola.
  let restrict : LineEnsemble → RowProfiles 0 := fun f i => f i.val
  let detrend : RowProfiles 0 → Curve := fun f =>
    ⟨fun z => f 0 z + z ^ 2, by fun_prop⟩
  let reflect : RowProfiles 0 → RowProfiles 0 := fun f i => reverseCurve (f i)
  have hr : Measurable restrict := Measurable.of_eval fun i => measurable_pi_apply i.val
  have htop : Measurable (fun f : RowProfiles 0 => f 0) := measurable_pi_apply (0 : Fin 1)
  have hd : Measurable detrend := ContinuousMap.measurable_iff_eval.mpr fun z => by
    change Measurable (fun f : RowProfiles 0 => f 0 z + z ^ 2)
    exact ((ContinuousMap.measurable_eval z).comp htop).add measurable_const
  have hf : Measurable reflect := Measurable.of_eval fun i =>
    (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  have hreverse : Measurable reverseCurve := (ContinuousMap.continuous_precomp _).measurable
  have hlaw : (L.toMeasure.map restrict).map reflect = L.toMeasure.map restrict := by
    simpa only [ProbabilityMeasure.toMeasure_map] using
      (actual_top_rows_time_symmetries L 0 hrect).1
  have hcomm : detrend ∘ reflect = reverseCurve ∘ detrend := by
    funext f
    ext z
    change f 0 (-z) + z ^ 2 = f 0 (-z) + (-z) ^ 2
    rw [neg_sq]
  calc
    _ = ((L.toMeasure.map restrict).map detrend).map reverseCurve := by
      rw [Measure.map_map hd hr]
      rfl
    _ = ((L.toMeasure.map restrict).map reflect).map detrend := by
      rw [Measure.map_map hreverse hd, Measure.map_map hd hf, hcomm]
    _ = _ := by rw [hlaw, Measure.map_map hd hr]; rfl

private noncomputable abbrev seamColumn (f : Sheet) : Curve :=
  reverseCurve (airySheetDetrendedZeroRow (airySheetReflection f))

private noncomputable abbrev seamRow := airySheetDetrendedZeroRow

private theorem seam_strips_law (L : ProbabilityMeasure LineEnsemble)
    (hL : Tendsto paddedLaw atTop (𝓝 L)) (σ : ProbabilityMeasure Sheet)
    (hσ : IsAirySheetLaw L σ)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure) :
    Measurable seamColumn ∧ Measurable seamRow ∧
      (σ.toMeasure.prod σ.toMeasure).map (Prod.map seamRow seamColumn) =
        (L.toMeasure.map airySheetActualTopRow).prod
          (L.toMeasure.map airySheetActualTopRow) := by
  have hrev : Measurable reverseCurve := (ContinuousMap.continuous_precomp _).measurable
  have hreflectMeas := continuous_airySheetReflection.measurable
  have hcol : Measurable seamColumn := hrev.comp (measurable_detrendedRow.comp hreflectMeas)
  refine ⟨hcol, measurable_detrendedRow, ?_⟩
  -- Reflection converts the incoming column to a row with its parameter reversed.
  have hfirst : σ.toMeasure.map seamColumn = L.toMeasure.map airySheetActualTopRow := by
    change σ.toMeasure.map (reverseCurve ∘ (airySheetDetrendedZeroRow ∘ airySheetReflection)) = _
    rw [← Measure.map_map hrev (measurable_detrendedRow.comp hreflectMeas),
      ← Measure.map_map measurable_detrendedRow hreflectMeas, hreflect,
      detrendedZeroRow_law L σ hσ, topRow_reverse_law L hL]
  -- Pushing forward the product preserves independence of both entire strips.
  rw [← Measure.map_prod_map _ _ measurable_detrendedRow hcol, hfirst,
    detrendedZeroRow_law L σ hσ]

private theorem continuumScale_at_seam {a : ℝ} (ha : 0 < a) (f : Sheet) (z : ℝ) :
    let s := a ^ ((1 : ℝ) / 3)
    continuumLandscapeScaleSheet a ha f (0, z) = s * (seamRow f (z / s ^ 2) - (z / s ^ 2) ^ 2) ∧
    continuumLandscapeScaleSheet a ha f (z, 0) = s * (seamColumn f (z / s ^ 2) - (z / s ^ 2) ^ 2)
      := by
  have hpow : a ^ (-(2 : ℝ) / 3) = ((a ^ ((1 : ℝ) / 3)) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_neg ha.le]
    congr 1
    ring
  dsimp only
  constructor
  · change a ^ ((1 : ℝ) / 3) * f (0 * _, z * _) =
      a ^ ((1 : ℝ) / 3) * (f (0, _) + _ ^ 2 - _ ^ 2)
    rw [zero_mul, add_sub_cancel_right, hpow]
    simp only [div_eq_mul_inv]
  · change a ^ ((1 : ℝ) / 3) * f (z * _, 0 * _) =
      a ^ ((1 : ℝ) / 3) * (f (-(-(z / _)), -0) + (-(z / _)) ^ 2 - (z / _) ^ 2)
    rw [zero_mul, neg_neg, neg_zero, neg_sq, add_sub_cancel_right, hpow]
    simp only [div_eq_mul_inv]

local notation "seamProfile" => fun (s t : ℝ) (w : Curve × Curve) (z : ℝ) =>
  (s * Prod.fst w z + t * Prod.snd w (s ^ 2 * z / t ^ 2) - s * (1 + (s / t) ^ 3) * z ^ 2 : ℝ)

private theorem seamProfile_eq (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (w : Curve × Curve) (z : ℝ) :
    s * (w.1 (s ^ 2 * z / s ^ 2) - (s ^ 2 * z / s ^ 2) ^ 2) +
      t * (w.2 (s ^ 2 * z / t ^ 2) - (s ^ 2 * z / t ^ 2) ^ 2) =
      seamProfile s t w z := by
  rw [mul_comm (s ^ 2) z, mul_div_cancel_right₀ z (pow_ne_zero _ hs.ne')]
  rw [mul_comm z (s ^ 2)]
  have hparabola : s * z ^ 2 + t * (s ^ 2 * z / t ^ 2) ^ 2 =
      s * (1 + (s / t) ^ 3) * z ^ 2 := by
    field_simp [ht.ne']
  calc
    _ = s * w.1 z + t * w.2 (s ^ 2 * z / t ^ 2) -
        (s * z ^ 2 + t * (s ^ 2 * z / t ^ 2) ^ 2) := by ring
    _ = _ := by rw [hparabola]

private theorem measure_le_of_real_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω) {c : ℝ} (h : μ.real A ≤ c) :
    μ A ≤ ENNReal.ofReal c := by
  rw [← ofReal_measureReal (μ := μ) (s := A)]
  exact ENNReal.ofReal_le_ofReal h

private theorem onePoint_topRow (L : ProbabilityMeasure LineEnsemble)
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ)
    (hL : Tendsto paddedLaw atTop (𝓝 L)) :
    let μ := (L.map airySheetActualTopRow).toMeasure
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ t m : ℝ, 0 < m →
      μ {f | m < |f t|} ≤ ENNReal.ofReal (C * Real.exp (-d * m ^ ((3 : ℝ) / 2))) := by
  intro μ
  obtain ⟨C, d, hC, hd, htail⟩ := airySheet_actual_scaled_one_point_tail L hL σ hσ
  refine ⟨C, d, hC, hd, fun t m hm => ?_⟩
  -- Use stationarity to reduce to the origin of the coupled unit-sheet row.
  have hstat : MeasurePreserving (ErgodicTheory.curveTimeShift t) μ μ :=
    (airy_actualTopRow_stationary_ergodic paddedLaw
      (fun _ => ProbabilityMeasure.toMeasure_map _) L hL).1 t
  let A : Set Curve := {f | m < |f 0|}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (ContinuousMap.measurable_eval (0 : ℝ)).abs
  have heval : μ {f | m < |f t|} = μ A := calc
    _ = (μ.map (ErgodicTheory.curveTimeShift t)) A := by
      rw [Measure.map_apply hstat.measurable hA]
      simp only [A, ErgodicTheory.curveTimeShift, preimage_ofPred_eq,
        ContinuousMap.coe_comp, ContinuousMap.coe_mk, Function.comp_apply, zero_add]
    _ = _ := congrArg (fun ν : Measure Curve => ν A) hstat.map_eq
  rw [heval]
  change ((L.map airySheetActualTopRow).toMeasure) A ≤ _
  rw [ProbabilityMeasure.toMeasure_map, ← detrendedZeroRow_law L σ hσ,
    Measure.map_apply measurable_detrendedRow hA]
  have hunit : continuumLandscapeScaleSheet 1 one_pos = (id : Sheet → Sheet) := by
    funext f
    ext p
    change (1 : ℝ) ^ ((1 : ℝ) / 3) *
      f (p.1 * (1 : ℝ) ^ (-(2 : ℝ) / 3), p.2 * (1 : ℝ) ^ (-(2 : ℝ) / 3)) = f p
    simp
  have h := htail 1 one_pos 0 0 m hm
  rw [hunit, Measure.map_id] at h
  apply measure_le_of_real_le
  simpa only [A, preimage_ofPred_eq, airySheetDetrendedZeroRow, ContinuousMap.coe_mk,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.one_rpow, mul_one, sub_self, zero_div] using
      h

private theorem gaussian_topRow (L : ProbabilityMeasure LineEnsemble)
    (hL : Tendsto paddedLaw atTop (𝓝 L)) :
    let μ := (L.map airySheetActualTopRow).toMeasure
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ t s m : ℝ, 0 < s → 0 < m →
      μ {f | m * Real.sqrt s < |f t - f (t + s)|} ≤
        ENNReal.ofReal (C * Real.exp (-d * m ^ 2)) := by
  intro μ
  obtain ⟨C, d, hC, hd, htail⟩ := airy_actual_gaussian_increment_tail L hL
  refine ⟨C, d, hC, hd, fun t s m hs hm => ?_⟩
  -- Evaluate both increments on the same detrended row.
  have hset : MeasurableSet {f : Curve | m * Real.sqrt s < |f t - f (t + s)|} :=
    measurableSet_lt measurable_const
      ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval (t + s))).abs
  change (L.map airySheetActualTopRow).toMeasure _ ≤ _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_airySheet_actualTopRow hset]
  exact measure_le_of_real_le L.toMeasure _ (htail t s m hs hm)

private theorem seam_tail_transport
    {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (μ : Measure Curve)
    (Q : Ω → Sheet × Sheet) (hQ : Measurable Q)
    (W : Ω → Curve × Curve) (hW : Measurable W) (hWlaw : ρ.map W = μ.prod μ)
    {s t : ℝ} (hs : 0 < s)
    (hprofile : ∀ q z, seamProfile s t (W q) z =
      (Q q).1 (0, s ^ 2 * z) + (Q q).2 (s ^ 2 * z, 0))
    (hcompose : ∀ᵐ q ∂ρ.map Q,
      (∃ v : ℝ, airySheetMeasurableComposition q (0, 0) = q.1 (0, v) + q.2 (v, 0)) ∧
      ∀ v : ℝ, q.1 (0, v) + q.2 (v, 0) ≤ airySheetMeasurableComposition q (0, 0))
    (M : Curve × Curve → ℝ) (hM : Measurable M)
    (hmax : ∀ᵐ w ∂(μ.prod μ),
      (∃ z : ℝ, seamProfile s t w z = M w) ∧ ∀ z : ℝ, seamProfile s t w z ≤ M w)
    (m : ℝ) :
    (ρ.map Q).real {q | m * s <
      airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} =
      (μ.prod μ).real {w | m * s < M w - seamProfile s t w 0} := by
  -- The two attained maximum values agree after the bijective seam change of variables.
  have hmax' : ∀ᵐ q ∂ρ,
      (∃ z : ℝ, seamProfile s t (W q) z = M (W q)) ∧
      ∀ z : ℝ, seamProfile s t (W q) z ≤ M (W q) :=
    ae_of_ae_map hW.aemeasurable (hWlaw.symm ▸ hmax)
  have hvalue : ∀ᵐ q ∂ρ, airySheetMeasurableComposition (Q q) (0, 0) = M (W q) := by
    filter_upwards [ae_of_ae_map hQ.aemeasurable hcompose, hmax'] with q hq hqmax
    obtain ⟨v, hv⟩ := hq.1
    obtain ⟨z, hz⟩ := hqmax.1
    apply le_antisymm
    · have hphysical := hprofile q (v / s ^ 2)
      rw [mul_div_cancel₀ v (pow_ne_zero _ hs.ne'), ← hv] at hphysical
      exact hphysical ▸ hqmax.2 (v / s ^ 2)
    · calc
        M (W q) = seamProfile s t (W q) z := hz.symm
        _ = (Q q).1 (0, s ^ 2 * z) + (Q q).2 (s ^ 2 * z, 0) := hprofile q z
        _ ≤ _ := hq.2 (s ^ 2 * z)
  -- Pull back both strict exceedance events on the same original pair of sheets.
  let A : Set (Sheet × Sheet) := {q | m * s <
    airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))}
  let B : Set (Curve × Curve) := {w | m * s < M w - seamProfile s t w 0}
  have h0 : Measurable (fun w : Curve × Curve => seamProfile s t w 0) :=
    ((((ContinuousMap.measurable_eval (0 : ℝ)).comp measurable_fst).const_mul s).add
      (((ContinuousMap.measurable_eval (s ^ 2 * 0 / t ^ 2)).comp measurable_snd).const_mul t)).sub
      measurable_const
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (((ContinuousMap.measurable_eval (0, 0)).comp measurable_airySheetMeasurableComposition).sub
      (((ContinuousMap.measurable_eval (0, 0)).comp measurable_fst).add
        ((ContinuousMap.measurable_eval (0, 0)).comp measurable_snd)))
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hM.sub h0)
  change (ρ.map Q).real A = (μ.prod μ).real B
  rw [← hWlaw, measureReal_def, measureReal_def, Measure.map_apply hQ hA,
    Measure.map_apply hW hB]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hvalue] with q hq
  have horigin : seamProfile s t (W q) 0 = (Q q).1 (0, 0) + (Q q).2 (0, 0) := by
    simpa only [mul_zero] using hprofile q 0
  change (m * s < airySheetMeasurableComposition (Q q) (0, 0) -
      ((Q q).1 (0, 0) + (Q q).2 (0, 0))) ↔ m * s < M (W q) - seamProfile s t (W q) 0
  rw [hq, horigin]

/-- The strict excess tail in DOV `L:airy-max` for the actual product of
duration-scaled sheets. The accepted metric and symmetry cores use
`airySheet_actual_exists_and_tendsto` from
DL-PROVE-DOV-SHEET-ACTUAL-EXISTENCE-QUANTITATIVE. -/
theorem airySheet_actual_seam_excess_tail_of_deps
    (h_airySheet_actual_exists_and_tendsto :
      ∀ (β : ProbabilityMeasure SheetBrownianEnvironment),
      (∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure) →
      iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure →
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
        ∃ σ : ProbabilityMeasure Sheet, IsAirySheetLaw P σ ∧
          (∀ τ : ProbabilityMeasure Sheet, IsAirySheetLaw P τ → τ = σ) ∧
          Tendsto (fun n : ℕ => ProbabilityMeasure.map β
            (fun B => preliminaryAirySheet (sheetBrownianRows n B))) atTop (𝓝 σ))
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        let ν := (σ.toMeasure.map (continuumLandscapeScaleSheet a ha)).prod
          (σ.toMeasure.map (continuumLandscapeScaleSheet b hb))
        (∀ᵐ q ∂ν, q ∈ airySheetCompositionDomain) ∧
        ∀ m : ℝ, 0 < m →
          ν.real {q | m * min (a ^ ((1 : ℝ) / 3)) (b ^ ((1 : ℝ) / 3)) <
            airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤
            c * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
  -- Apply the stationary-curve estimate with the tails of the same coupled top row.
  let μ := (L.map airySheetActualTopRow).toMeasure
  have : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (L.map airySheetActualTopRow).toMeasure)
  have hStationary := (airy_actualTopRow_stationary_ergodic paddedLaw
    (fun _ => ProbabilityMeasure.toMeasure_map _) L hL).1
  obtain ⟨K, k, hK, hk, hGaussian⟩ := gaussian_topRow L hL
  obtain ⟨C, δ, hC, hδ, hOnePoint⟩ := onePoint_topRow L σ hσ hL
  obtain ⟨c, d, hc, hd, hseam⟩ := airy_seam_excess_tail μ hStationary hK hk hGaussian hC hδ
    hOnePoint
  have hreflect := (airySheet_actual_symmetries_of_deps airySheet_brownian_environment_exists
    h_airySheet_actual_exists_and_tendsto L hL σ hσ).2
  obtain ⟨hcolumn, hrow, hstrips⟩ := seam_strips_law L hL σ hσ hreflect
  have hmetric := (airySheet_actual_metric_law_of_deps
    h_airySheet_actual_exists_and_tendsto L hL σ hσ).2
  refine ⟨c, d, hc, hd, ?_⟩
  intro a b ha hb ν
  -- Use compact attainment in the product metric law to identify the composer.
  have hattained := (hmetric a b ha hb).2
  have hcompose : ∀ᵐ q ∂ν, q ∈ airySheetCompositionDomain ∧
      (∃ v : ℝ, airySheetMeasurableComposition q (0, 0) = q.1 (0, v) + q.2 (v, 0)) ∧
      ∀ v : ℝ, q.1 (0, v) + q.2 (v, 0) ≤ airySheetMeasurableComposition q (0, 0) := by
    filter_upwards [hattained] with q hq
    have hcompact (n : ℕ) : ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare n,
        ∃ w ∈ Icc (-(N : ℝ)) (N : ℝ),
          ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤ q.1 (p.1, w) + q.2 (w, p.2) := by
      obtain ⟨N, hN⟩ := hq.1 n
      refine ⟨N, fun p hp => ?_⟩
      obtain ⟨w, hw, hval⟩ := hN p hp
      exact ⟨w, hw, fun v => hval ▸ hq.2.1 p.1 p.2 v⟩
    have horigin : (0, 0) ∈ airySheetEndpointSquare 0 := by
      simp [airySheetEndpointSquare]
    obtain ⟨N, hN⟩ := hcompact 0
    obtain ⟨w, _, hw⟩ := hN (0, 0) horigin
    have hval := airySheetMeasurableComposition_eq_of_maximizers q hcompact (0, 0) w hw
    exact ⟨mem_airySheetCompositionDomain_of_maximizers q hcompact, ⟨w, hval⟩,
      fun v => hval.symm ▸ hw v⟩
  refine ⟨hcompose.mono fun _ hq => hq.1, ?_⟩
  intro m hm
  let ρ := σ.toMeasure.prod σ.toMeasure
  let Q := Prod.map (continuumLandscapeScaleSheet a ha) (continuumLandscapeScaleSheet b hb)
  let W := Prod.map seamRow seamColumn
  have hscale (x : ℝ) (hx : 0 < x) : Measurable (continuumLandscapeScaleSheet x hx) :=
    (continuous_scaleField_positive.comp
      (continuous_id.prodMk (continuous_const (y := (⟨x, hx⟩ : {c : ℝ // 0 < c}))))).measurable
  have hQ : Measurable Q := (hscale a ha).prodMap (hscale b hb)
  have hQlaw : ρ.map Q = ν := (Measure.map_prod_map _ _ (hscale a ha) (hscale b hb)).symm
  have hW : Measurable W := hrow.prodMap hcolumn
  have hWlaw : ρ.map W = μ.prod μ := by
    simpa only [μ, ProbabilityMeasure.toMeasure_map] using hstrips
  have hcomp : ∀ᵐ q ∂ρ.map Q,
      (∃ v : ℝ, airySheetMeasurableComposition q (0, 0) = q.1 (0, v) + q.2 (v, 0)) ∧
      ∀ v : ℝ, q.1 (0, v) + q.2 (v, 0) ≤ airySheetMeasurableComposition q (0, 0) :=
    hQlaw.symm ▸ hcompose.mono fun _ hq => hq.2
  let s := a ^ ((1 : ℝ) / 3)
  let t := b ^ ((1 : ℝ) / 3)
  have hs : 0 < s := Real.rpow_pos_of_pos ha _
  have ht : 0 < t := Real.rpow_pos_of_pos hb _
  change ν.real {q | m * min s t < airySheetMeasurableComposition q (0, 0) -
    (q.1 (0, 0) + q.2 (0, 0))} ≤ _
  rw [← hQlaw]
  -- Use the smaller cube scale as the spatial coordinate in `L:airy-max`.
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst]
    obtain ⟨M, hM, hmax, _, htail⟩ := hseam hs hst
    have hprofile (q : Sheet × Sheet) (z : ℝ) : seamProfile s t (W q) z =
        (Q q).1 (0, s ^ 2 * z) + (Q q).2 (s ^ 2 * z, 0) := by
      change _ = continuumLandscapeScaleSheet a ha q.1 (0, s ^ 2 * z) +
        continuumLandscapeScaleSheet b hb q.2 (s ^ 2 * z, 0)
      rw [(continuumScale_at_seam ha q.1 _).1, (continuumScale_at_seam hb q.2 _).2]
      exact (seamProfile_eq s t hs ht (W q) z).symm
    rw [seam_tail_transport ρ μ Q hQ W hW hWlaw hs hprofile hcomp M hM hmax m]
    exact htail m hm
  · rw [min_eq_right hts]
    let V := Prod.swap ∘ W
    have hV : Measurable V := measurable_swap.comp hW
    have hVlaw : ρ.map V = μ.prod μ := by
      change ρ.map (Prod.swap ∘ W) = _
      rw [← Measure.map_map measurable_swap hW, hWlaw, Measure.prod_swap]
    obtain ⟨M, hM, hmax, _, htail⟩ := hseam ht hts
    have hprofile (q : Sheet × Sheet) (z : ℝ) : seamProfile t s (V q) z =
        (Q q).1 (0, t ^ 2 * z) + (Q q).2 (t ^ 2 * z, 0) := by
      change _ = continuumLandscapeScaleSheet a ha q.1 (0, t ^ 2 * z) +
        continuumLandscapeScaleSheet b hb q.2 (t ^ 2 * z, 0)
      rw [(continuumScale_at_seam ha q.1 _).1, (continuumScale_at_seam hb q.2 _).2, add_comm]
      exact (seamProfile_eq t s ht hs (V q) z).symm
    rw [seam_tail_transport ρ μ Q hQ V hV hVlaw ht hprofile hcomp M hM hmax m]
    exact htail m hm

end PathLaws.DL
