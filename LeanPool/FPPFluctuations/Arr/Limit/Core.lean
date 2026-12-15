/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Arr.Abstract.Integral
import LeanPool.FPPFluctuations.Arr.Abstract.Limit
import LeanPool.FPPFluctuations.Arr.Abstract.Tight
import LeanPool.FPPFluctuations.Arr.Local.Confinement
import LeanPool.FPPFluctuations.Arr.Local.Independence
import LeanPool.FPPFluctuations.Arr.Local.Stationarity
import LeanPool.FPPFluctuations.Arr.Modulus.Main
import LeanPool.FPPFluctuations.Arr.Point.Moments
import LeanPool.FPPFluctuations.Arr.Point.Unity
import LeanPool.FPPFluctuations.Many.Rise
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Mean
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Compactness, moments, composition and independence of record limits -/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open IsotropicVariance IsotropicVariance.Paper FPPFluctuations.Record FPPFluctuations.Strip
open scoped ENNReal

namespace FPPFluctuations.Arr.ArrLimit

universe u

private theorem dur_cast (p : TimePair) : (p.dur : ℝ) = (p.v : ℝ) - p.u :=
  Rat.cast_sub p.v p.u

private theorem dur_cast_pos (p : TimePair) : 0 < (p.dur : ℝ) :=
  by exact_mod_cast p.dur_pos

/-- The trial-scale estimates apply eventually at every fixed positive cutoff along records. -/
theorem eventually_record_trialScale {X : Setting.{u} 1} (hnorm : X.IsNormalized)
    {m M : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    {L : ℕ → ℝ} (hL : IsRecordSeq X L) (L₀ : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ k in atTop, L₀ ≤ L k ∧ TrialScale X (L k) (envelope X (L k)) ∧
      envelope X (L k) ≤ ε₀ * L k := by
  have hdiv := (tendsto_envelope_div X hnorm hm hX).comp hL.2
  filter_upwards [hL.2.eventually_ge_atTop L₀, hL.2.eventually_ge_atTop 1,
    hdiv.eventually_lt_const hε₀] with k hk h1 hsmall
  exact ⟨hk, trialScale_envelope X h1,
    ((div_lt_iff₀ (zero_lt_one.trans_le h1)).mp hsmall).le⟩

theorem continuous_arrEval (p : TimePair) (z : ℝ × ℝ) :
    Continuous fun ζ : FieldArray => ζ p z :=
  (continuous_eval_const z).comp (continuous_apply p)

theorem prelimLaw_apply_of_measurableSet (X : Setting.{u} 1) (L A : ℝ) {s : Set FieldArray}
    (hs : MeasurableSet s) :
    (prelimLaw X L A : Measure FieldArray) s = X.P (prelimField X L A ⁻¹' s) :=
  Measure.map_apply_of_aemeasurable (aemeasurable_prelimField X L A) hs

theorem lintegral_prelimLaw (X : Setting.{u} 1) (L A : ℝ) {f : FieldArray → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ζ, f ζ ∂(prelimLaw X L A : Measure FieldArray) =
      ∫⁻ ω, f (prelimField X L A ω) ∂X.P :=
  lintegral_map' hf.aemeasurable (aemeasurable_prelimField X L A)

private theorem continuous_cellSup (p : TimePair) (r x₀ y₀ : ℝ) :
    Continuous fun ζ : FieldArray =>
      ⨆ (x : Icc x₀ (x₀ + 1)) (y : Icc y₀ (y₀ + 1)),
        |ζ p ((x : ℝ), (y : ℝ)) - kin r x y| := by
  let f (ζ : FieldArray) (z : ℝ × ℝ) := |ζ p z - kin r z.1 z.2|
  have hf : Continuous (Function.uncurry f) :=
    (((continuous_apply p).comp continuous_fst).eval continuous_snd |>.sub
      (show Continuous fun q : FieldArray × (ℝ × ℝ) => kin r q.2.1 q.2.2 by
        unfold kin
        fun_prop)).abs
  let K := Icc x₀ (x₀ + 1) ×ˢ Icc y₀ (y₀ + 1)
  have heq (ζ : FieldArray) : (⨆ (x : Icc x₀ (x₀ + 1)) (y : Icc y₀ (y₀ + 1)),
      |ζ p ((x : ℝ), (y : ℝ)) - kin r x y|) = sSup (f ζ '' K) := by
    let F (z : Icc x₀ (x₀ + 1) × Icc y₀ (y₀ + 1)) := f ζ (z.1, z.2)
    have hF : BddAbove (range F) := by
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
        (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
      exact ⟨B, forall_mem_range.mpr fun z => hB ⟨_, ⟨z.1.property, z.2.property⟩, rfl⟩⟩
    change (⨆ x, ⨆ y, F (x, y)) = _
    rw [← ciSup_prod hF]
    change sSup (range F) = sSup (f ζ '' K)
    apply congrArg sSup
    ext a
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨(x, y), ⟨x.property, y.property⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, hz, rfl⟩
      exact ⟨(⟨x, hz.1⟩, ⟨y, hz.2⟩), rfl⟩
  simp_rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).continuous_sSup hf

private theorem abs_eval_le_cellSup (ζ : FieldArray) (p : TimePair) (r x₀ y₀ : ℝ)
    (x : Icc x₀ (x₀ + 1)) (y : Icc y₀ (y₀ + 1)) :
    |ζ p ((x : ℝ), (y : ℝ)) - kin r x y| ≤
      ⨆ (x' : Icc x₀ (x₀ + 1)) (y' : Icc y₀ (y₀ + 1)),
        |ζ p ((x' : ℝ), (y' : ℝ)) - kin r x' y'| := by
  let f (z : ℝ × ℝ) := |ζ p z - kin r z.1 z.2|
  have hf : Continuous f :=
    ((ζ p).continuous.sub (by unfold kin; fun_prop)).abs
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hf.continuousOn
  have hle (x' : Icc x₀ (x₀ + 1)) (y' : Icc y₀ (y₀ + 1)) :
      f (x', y') ≤ B := hB ⟨_, ⟨x'.property, y'.property⟩, rfl⟩
  have : Nonempty (Icc y₀ (y₀ + 1)) := ⟨y⟩
  exact (le_ciSup ⟨B, forall_mem_range.mpr (hle x)⟩ y).trans
    (le_ciSup ⟨B, forall_mem_range.mpr (fun x' => ciSup_le (hle x'))⟩ x)

private theorem eventually_lintegral_exp_sup_prelim (m M : ℝ) (r : ℚ) (hr : 0 < r)
    (θ : ℝ) (hθ : 0 < θ) : ∃ C : ℝ,
      ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
      (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L : ℕ → ℝ) (_ : IsRecordSeq X L)
      (p : TimePair), p.dur = r → ∀ x₀ y₀ : ℝ, ∀ᶠ k in atTop,
        ∫⁻ ζ, ENNReal.ofReal (Real.exp (θ * ⨆ (x : Icc x₀ (x₀ + 1)) (y : Icc y₀ (y₀ + 1)),
          |ζ p ((x : ℝ), (y : ℝ)) - kin r x y|))
          ∂(prelimLaw X (L k) (envelope X (L k)) : Measure FieldArray) ≤ ENNReal.ofReal C := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨C, hC⟩ := lintegral_exp_sup_prelim_of_trialScale m M r r θ hrR le_rfl hθ
  refine ⟨C, ?_⟩
  intro X hnorm hm hX L hL p hp x₀ y₀
  obtain ⟨ε₀, L₀, hε₀, hbound⟩ := hC x₀ y₀
  have hdur : (p.v : ℝ) - p.u = r := (dur_cast p).symm.trans (congrArg Rat.cast hp)
  have hf := ((continuous_cellSup p r x₀ y₀).const_mul θ).rexp.measurable.ennreal_ofReal
  filter_upwards [eventually_record_trialScale hnorm hm hX hL L₀ hε₀] with k hk
  rw [lintegral_prelimLaw X _ _ hf]
  simpa only [prelimField, ContinuousMap.coe_mk, hdur] using
    hbound X hnorm hm hX (L k) (envelope X (L k)) hk.1 hk.2.1 hk.2.2
      p.u p.v hdur.ge hdur.le

private theorem exp_origin_le_cellSup (ζ : FieldArray) (p : TimePair) (θ : ℝ) (hθ : 0 ≤ θ) :
    Real.exp (θ * |ζ p (0, 0)|) ≤ Real.exp (θ *
      ⨆ (x : Icc (0 : ℝ) (0 + 1)) (y : Icc (0 : ℝ) (0 + 1)),
        |ζ p ((x : ℝ), (y : ℝ)) - kin p.dur x y|) := by
  let o : Icc (0 : ℝ) (0 + 1) := ⟨0, left_mem_Icc.mpr (by norm_num)⟩
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hθ
  have h := abs_eval_le_cellSup ζ p p.dur 0 0 o o
  change |ζ p (0, 0) - kin p.dur 0 0| ≤ _ at h
  simpa only [kin, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] using h

/-- Lemma `arr`, first sentence (l.262): along every diverging record sequence there is a
subsequence along which the laws of the prelimit arrays converge. -/
theorem exists_isArrLimit (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L : ℕ → ℝ) (hL : IsRecordSeq X L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : ProbabilityMeasure FieldArray, IsArrLimit X (L ∘ φ) μ := by
  let ν (k : ℕ) := prelimLaw X (L k) (envelope X (L k))
  have h0 (p : TimePair) (ε : ℝ) (hε : 0 < ε) :
      ∃ A : ℝ, ∀ᶠ k in atTop, (ν k : Measure FieldArray) {ζ | A < |ζ p (0, 0)|} ≤
        ENNReal.ofReal ε := by
    obtain ⟨C, hC⟩ := eventually_lintegral_exp_sup_prelim m M p.dur p.dur_pos 1 one_pos
    let A := C / ε
    have hA : C / ε < Real.exp A := (lt_add_one A).trans_le (Real.add_one_le_exp A)
    have hCε : C ≤ ε * Real.exp A := by
      rw [mul_comm]
      exact ((div_lt_iff₀ hε).mp hA).le
    refine ⟨A, ?_⟩
    have hf := (continuous_arrEval p (0, 0)).abs.rexp.measurable.ennreal_ofReal
    filter_upwards [hC X hnorm hm hX L hL p rfl 0 0] with k hk
    have hMarkov := mul_meas_ge_le_lintegral hf (ENNReal.ofReal (Real.exp A))
      (μ := (ν k : Measure FieldArray))
    have hmoment := lintegral_mono (μ := (ν k : Measure FieldArray))
      (fun ζ => ENNReal.ofReal_le_ofReal (show Real.exp |ζ p (0, 0)| ≤
        Real.exp (1 * ⨆ (x : Icc (0 : ℝ) (0 + 1)) (y : Icc (0 : ℝ) (0 + 1)),
          |ζ p ((x : ℝ), (y : ℝ)) - kin p.dur x y|) from
        by simpa only [one_mul] using exp_origin_le_cellSup ζ p 1 zero_le_one))
    have hle : ENNReal.ofReal (Real.exp A) *
        (ν k : Measure FieldArray) {ζ | A < |ζ p (0, 0)|} ≤ ENNReal.ofReal (ε * Real.exp A) :=
      calc
        _ ≤ ENNReal.ofReal (Real.exp A) *
            (ν k : Measure FieldArray) {ζ | ENNReal.ofReal (Real.exp A) ≤
              ENNReal.ofReal (Real.exp |ζ p (0, 0)|)} := by
          gcongr
          exact fun hζ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hζ.le)
        _ ≤ ∫⁻ ζ, ENNReal.ofReal (Real.exp |ζ p (0, 0)|) ∂(ν k : Measure FieldArray) := hMarkov
        _ ≤ ENNReal.ofReal C := hmoment.trans hk
        _ ≤ _ := ENNReal.ofReal_le_ofReal hCε
    rw [ENNReal.ofReal_mul hε.le, mul_comm (ENNReal.ofReal ε)] at hle
    exact (ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mp hle
  have h1 (p : TimePair) (N : ℕ) (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
        (ν k : Measure FieldArray) {ζ | η < fieldModulus (ζ p) N δ} ≤ ENNReal.ofReal ε := by
    obtain ⟨δ, ε₀, L₀, hδ, hε₀, hb⟩ :=
      spatial_modulus_of_trialScale m M p.dur p.dur N η ε (dur_cast_pos p) le_rfl hη hε
    refine ⟨δ, hδ, ?_⟩
    have hcont : Continuous fun ζ : FieldArray => fieldModulus (ζ p) N δ :=
      (continuous_fieldModulus (Nat.cast_nonneg N) hδ.le).comp
        (continuous_apply p : Continuous fun ζ : FieldArray => ζ p)
    filter_upwards [eventually_record_trialScale hnorm hm hX hL L₀ hε₀] with k hk
    rw [prelimLaw_apply_of_measurableSet X _ _ (isOpen_lt continuous_const hcont).measurableSet]
    exact hb X hnorm hm hX _ _ hk.1 hk.2.1 hk.2.2 p.u p.v (dur_cast p).le (dur_cast p).ge
  obtain ⟨φ, hφ, μ, hμ⟩ := exists_tendsto_subseq_of_tight ν h0 h1
  exact ⟨φ, hφ, μ, hμ⟩

/-- (2) The suprema of `|𝒮|` on pairs of unit intervals have exponential moments of every fixed
order, bounded uniformly over their location, for each duration (l.268, l.280). -/
theorem lintegral_exp_sup (m M : ℝ) : ∀ r : ℚ, 0 < r → ∀ θ : ℝ, 0 < θ → ∃ C : ℝ,
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L : ℕ → ℝ) (_ : IsRecordSeq X L)
    (μ : ProbabilityMeasure FieldArray) (_ : IsArrLimit X L μ) (p : TimePair), p.dur = r →
    ∀ x₀ y₀ : ℝ,
      ∫⁻ ζ, ENNReal.ofReal (Real.exp (θ * ⨆ (x : Set.Icc x₀ (x₀ + 1)) (y : Set.Icc y₀ (y₀ + 1)),
        |ζ p ((x : ℝ), (y : ℝ)) - kin r x y|)) ∂(μ : Measure FieldArray) ≤ ENNReal.ofReal C := by
  intro r hr θ hθ
  obtain ⟨C, hC⟩ := eventually_lintegral_exp_sup_prelim m M r hr θ hθ
  refine ⟨C, ?_⟩
  intro X hnorm hm hX L hL μ hμ p hp x₀ y₀
  exact lintegral_le_of_tendsto hμ ((continuous_cellSup p r x₀ y₀).const_mul θ).rexp
    (fun _ => (Real.exp_pos _).le) (hC X hnorm hm hX L hL p hp x₀ y₀)

/-- (1) The law is time stationary (l.264). -/
theorem map_timeShift (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (hμ : IsArrLimit X L μ) (r : ℚ) :
    (μ : Measure FieldArray).map (timeShift r) = μ := by
  exact map_timeShift_of_tendsto hμ r
    (Eventually.of_forall fun k => prelimLaw_map_timeShift X (L k) (envelope X (L k)) r)

/-- R2-2 in the limit: along rational time pairs converging to `p`, the fields at fixed spatial
points converge in probability (l.286 "differences at fixed spatial points tend to zero in
probability"). -/
theorem tendstoInMeasure_eval (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (hL : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (hμ : IsArrLimit X L μ) (p : TimePair) (x y : ℝ)
    (q : ℕ → TimePair) (hu : Tendsto (fun k => ((q k).u : ℝ)) atTop (𝓝 (p.u : ℝ)))
    (hv : Tendsto (fun k => ((q k).v : ℝ)) atTop (𝓝 (p.v : ℝ))) :
    TendstoInMeasure (μ : Measure FieldArray) (fun k (ζ : FieldArray) => ζ (q k) (x, y)) atTop
      (fun ζ => ζ p (x, y)) := by
  refine tendstoInMeasure_eval_of_tendsto hμ ?_ p x y q hu hv
  intro s a b η ε hη hε
  obtain ⟨δ, ε₀, L₀, hδ, hε₀, hb⟩ := time_modulus_of_trialScale m M s.dur s.dur
    (max |a| |b|) η ε (dur_cast_pos s) le_rfl hη hε
  refine ⟨δ, hδ, fun t hut hvt => ?_⟩
  have hcont : Continuous fun ζ : FieldArray => |ζ s (a, b) - ζ t (a, b)| :=
    ((continuous_arrEval s (a, b)).sub (continuous_arrEval t (a, b))).abs
  filter_upwards [eventually_record_trialScale hnorm hm hX hL L₀ hε₀] with k hk
  rw [prelimLaw_apply_of_measurableSet X _ _ (isOpen_lt continuous_const hcont).measurableSet]
  exact hb X hnorm hm hX _ _ hk.1 hk.2.1 hk.2.2 s.u s.v t.u t.v a b
    (dur_cast s).le (dur_cast s).ge hut hvt (le_max_left ..) (le_max_right ..)

/-- (1) (comp), simultaneously at all consecutive rational pairs and all spatial arguments
(l.266, l.284). -/
theorem ae_isComposable (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (hL : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (hμ : IsArrLimit X L μ) :
    ∀ᵐ ζ ∂(μ : Measure FieldArray), IsComposable ζ := by
  refine ae_isComposable_of_tendsto hμ ?_ ?_ ?_
  · intro p q hpq
    have hs : IsClosed {ζ : FieldArray | ∀ x y z : ℝ,
        ζ (p.join q hpq) (x, y) ≤ ζ p (x, z) + ζ q (z, y)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
        isClosed_le (continuous_arrEval _ _) ((continuous_arrEval _ _).add (continuous_arrEval _ _))
    filter_upwards [hL.2.eventually_ge_atTop (1 : ℝ)] with k hk
    rw [prelimLaw_apply_of_measurableSet X _ _ hs.measurableSet]
    have hA := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hk) rhoExp).trans_le
      (trialScale_envelope X hk).2.1
    have hall : prelimField X (L k) (envelope X (L k)) ⁻¹'
        {ζ | ∀ x y z : ℝ, ζ (p.join q hpq) (x, y) ≤ ζ p (x, z) + ζ q (z, y)} =
          (univ : Set X.Ω) := by
      apply eq_univ_of_forall
      intro ω x y z
      have htri := Infra.TimeConstant.setting_passTime_triangle X ω
        (pt ((p.u : ℝ) * L k) (x * arrW (L k) (envelope X (L k))))
        (pt ((q.u : ℝ) * L k) (z * arrW (L k) (envelope X (L k))))
        (pt ((q.v : ℝ) * L k) (y * arrW (L k) (envelope X (L k))))
      change prelimReal X _ _ ω p.u q.v (x, y) ≤
        prelimReal X _ _ ω p.u p.v (x, z) + prelimReal X _ _ ω q.u q.v (z, y)
      rw [hpq]
      simp only [prelimReal, ← add_div, div_le_div_iff_of_pos_right hA]
      linarith only [htri, show ((q.v : ℝ) - p.u) * L k =
        ((q.u : ℝ) - p.u) * L k + ((q.v : ℝ) - q.u) * L k by ring]
    rw [hall, measure_univ]
  · intro p q hpq N η ε hη hε
    let s := p.join q hpq
    obtain ⟨K, ε₀, L₀, hK, hε₀, hb⟩ := comp_confine_of_trialScale m M
      s.dur s.dur N η ε (dur_cast_pos s) le_rfl hη hε
    refine ⟨K, hK, ?_⟩
    have hs : IsOpen {ζ : FieldArray | ∃ x y : ℝ, |x| ≤ N ∧ |y| ≤ N ∧
        ζ s (x, y) + η < infOver K (ζ p) (ζ q) x y} := by
      simp only [ofPred_exists]
      apply isOpen_iUnion
      intro x
      apply isOpen_iUnion
      intro y
      by_cases hxy : |x| ≤ N ∧ |y| ≤ N
      · simp only [hxy.1, hxy.2, true_and]
        exact isOpen_lt ((continuous_arrEval s (x, y)).add continuous_const)
          (show Continuous ((fun w : FieldMap × FieldMap × (ℝ × ℝ) =>
              infOver K w.1 w.2.1 w.2.2.1 w.2.2.2) ∘
              (fun ζ : FieldArray => (ζ p, ζ q, (x, y)))) from
            (continuous_infOver hK).comp
              ((continuous_apply p).prodMk ((continuous_apply q).prodMk continuous_const)))
      · have he : {ζ : FieldArray | |x| ≤ N ∧ |y| ≤ N ∧
            ζ s (x, y) + η < infOver K (ζ p) (ζ q) x y} = ∅ := by
          ext ζ
          exact ⟨fun hz => hxy ⟨hz.1, hz.2.1⟩, False.elim⟩
        rw [he]
        exact isOpen_empty
    have hpu : (p.u : ℝ) < p.v := by exact_mod_cast p.u_lt_v
    have hqv : (p.v : ℝ) < q.v := by rw [hpq]; exact_mod_cast q.u_lt_v
    have hd : (s.dur : ℝ) = (q.v : ℝ) - p.u := dur_cast s
    filter_upwards [eventually_record_trialScale hnorm hm hX hL L₀ hε₀] with k hk
    rw [prelimLaw_apply_of_measurableSet X _ _ hs.measurableSet]
    change X.P {ω | ∃ x y : ℝ, |x| ≤ N ∧ |y| ≤ N ∧
      prelimReal X _ _ ω p.u q.v (x, y) + η < ⨅ z : Icc (-K) K,
        (prelimReal X _ _ ω p.u p.v (x, z) + prelimReal X _ _ ω q.u q.v (z, y))} ≤ _
    simpa only [hpq] using
      hb X hnorm hm hX _ _ hk.1 hk.2.1 hk.2.2 p.u p.v q.v hpu hqv hd.le hd.ge
  · intro p
    obtain ⟨C, hC⟩ := lintegral_exp_sup m M p.dur p.dur_pos 1 one_pos
    exact ⟨C, fun x y => by simpa only [one_mul] using hC X hnorm hm hX L hL μ hμ p rfl x y⟩

/-- (1) Fields belonging to time intervals with disjoint interiors are independent (l.264, l.286):
the sub-arrays of consecutive intervals of a finite rational partition are independent. -/
theorem iIndepFun_restrictIn (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (hL : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (hμ : IsArrLimit X L μ) (n : ℕ) (t : Fin (n + 1) → ℚ)
    (ht : StrictMono t) :
    iIndepFun (fun (i : Fin n) (ζ : FieldArray) => restrictIn (t i.castSucc) (t i.succ) ζ)
      (μ : Measure FieldArray) := by
  refine iIndepFun_restrictIn_of_tendsto hμ ?_ (ae_isComposable m M X hnorm hm hX hL hμ)
    (tendstoInMeasure_eval m M X hnorm hm hX hL hμ) n t ht
  intro g hg
  obtain ⟨δ, hδ, hb⟩ := iIndepFun_prelim_of_trialScale m M g hg
  refine ⟨δ, hδ, fun N n' S hS hgap => ?_⟩
  obtain ⟨ε₀, L₀, hε₀, hloc⟩ := hb N
  let f (i : Fin n') (ζ : FieldArray) (q : S i) :=
    ζ (q : TimePair × (ℝ × ℝ)).1 (q : TimePair × (ℝ × ℝ)).2
  have hf (i : Fin n') : Measurable (f i) :=
    (continuous_pi fun q : S i => continuous_arrEval q.val.1 q.val.2).measurable
  filter_upwards [eventually_record_trialScale hnorm hm hX hL L₀ hε₀] with k hk
  let F := prelimField X (L k) (envelope X (L k))
  have hF := aemeasurable_prelimField X (L k) (envelope X (L k))
  have hind := hloc X hnorm hm hX _ _ hk.1 hk.2.1 hk.2.2 n' S hS hgap
  change iIndepFun f (X.P.map F)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)).mpr
  rw [AEMeasurable.map_map_of_aemeasurable (Measurable.of_eval hf).aemeasurable hF]
  change X.P.map (fun ω i => (f i ∘ F) ω) = _
  rw [iIndepFun.map_fun_eq_pi_map (fun i => (hf i).comp_aemeasurable hF) hind]
  congr 1
  funext i
  exact (AEMeasurable.map_map_of_aemeasurable (hf i).aemeasurable hF).symm

/-- The form consumed by `negative` (l.307) and `ratio` (l.336, l.338): the step fields of a
partition are independent. -/
theorem iIndepFun_steps (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (hL : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (hμ : IsArrLimit X L μ) (n : ℕ) (t : Fin (n + 1) → ℚ)
    (ht : StrictMono t) :
    iIndepFun (fun (i : Fin n) (ζ : FieldArray) =>
      ζ (pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ))) (μ : Measure FieldArray) := by
  let step (i : Fin n) : pairsIn (t i.castSucc) (t i.succ) :=
    ⟨pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ), ⟨le_rfl, le_rfl⟩⟩
  exact (iIndepFun_restrictIn m M X hnorm hm hX hL hμ n t ht).comp
    (fun i f => f (step i)) (fun i => measurable_pi_apply (step i))

/-- (2) (unity), l.271 and l.280. -/
theorem unity (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (hL : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (hμ : IsArrLimit X L μ) :
    ∫⁻ ζ, ENNReal.ofReal (Real.exp |ζ unitPair (0, 0)|) ∂(μ : Measure FieldArray) = 2 := by
  let f (ζ : FieldArray) := Real.exp |ζ unitPair (0, 0)|
  let ν (k : ℕ) := prelimLaw X (L k) (envelope X (L k))
  have hf : Continuous f := (continuous_arrEval unitPair (0, 0)).abs.rexp
  obtain ⟨C, hC⟩ := eventually_lintegral_exp_sup_prelim m M unitPair.dur unitPair.dur_pos 2 two_pos
  have hs : ∀ᶠ k in atTop, ∫⁻ ζ, ENNReal.ofReal (f ζ ^ 2) ∂(ν k : Measure FieldArray) ≤
      ENNReal.ofReal C := by
    filter_upwards [hC X hnorm hm hX L hL unitPair rfl 0 0] with k hk
    refine (lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal ?_).trans hk
    change Real.exp |ζ unitPair (0, 0)| ^ 2 ≤ _
    rw [pow_two, ← Real.exp_add, ← two_mul]
    exact exp_origin_le_cellSup ζ unitPair 2 zero_le_two
  obtain ⟨L₀, htwo⟩ := lintegral_exp_prelim_unit_eq_two m M X hnorm hm hX
  have hpre : ∀ᶠ k in atTop,
      ∫⁻ ζ, ENNReal.ofReal (f ζ) ∂(ν k : Measure FieldArray) = 2 := by
    filter_upwards [hL.2.eventually_ge_atTop L₀] with k hk
    change ∫⁻ ζ, ENNReal.ofReal (f ζ) ∂(prelimLaw X (L k) (envelope X (L k)) : Measure FieldArray) =
    2
    rw [lintegral_prelimLaw X _ _ hf.measurable.ennreal_ofReal]
    have hunit (ω : X.Ω) : prelimField X (L k) (envelope X (L k)) ω unitPair (0, 0) =
        prelimReal X (L k) (envelope X (L k)) ω 0 1 (0, 0) := by
      change prelimReal X _ _ ω (↑(0 : ℚ)) (↑(1 : ℚ)) (0, 0) = _
      rw [Rat.cast_zero, Rat.cast_one]
    simpa only [f, hunit] using htwo (L k) hk (hL.1 k)
  have he {P : Measure FieldArray} : ∫ ζ, f ζ ∂P =
      (∫⁻ ζ, ENNReal.ofReal (f ζ) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ζ => (Real.exp_pos _).le)
      hf.measurable.aestronglyMeasurable
  have hlim := tendsto_integral_of_tendsto_of_sq hμ hf ENNReal.ofReal_ne_top hs
  have hlim₂ : Tendsto (fun k => ∫ ζ, f ζ ∂(ν k : Measure FieldArray)) atTop (𝓝 (2 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hpre] with k hk
    rw [he, hk, ENNReal.toReal_ofNat]
  have htwoReal := tendsto_nhds_unique hlim hlim₂
  rw [he] at htwoReal
  have hbound : ∫⁻ ζ, ENNReal.ofReal (f ζ) ∂(μ : Measure FieldArray) ≤ ENNReal.ofReal 2 :=
    lintegral_le_of_tendsto hμ hf (fun ζ => (Real.exp_pos _).le)
      (hpre.mono fun k hk => by rw [hk, ENNReal.ofReal_ofNat])
  change ∫⁻ ζ, ENNReal.ofReal (f ζ) ∂(μ : Measure FieldArray) = 2
  rw [← ENNReal.ofReal_toReal (hbound.trans_lt ENNReal.ofReal_lt_top).ne, htwoReal,
    ENNReal.ofReal_ofNat]

end FPPFluctuations.Arr.ArrLimit
