/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApCells.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.ApLarge
import LeanPool.FPPFluctuations.Lattice.ApRecord.Admissible
import LeanPool.FPPFluctuations.Lattice.ApRecord.Passage
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Contradiction from the aperture record tail

The trial bound controls the positive parts in the layer-cake formula. Nonnegativity
of the signed mean then transfers their integral bound to the absolute excess.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem apertureCentral_integral_posPart_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ℕ → Ω → ℝ) (hf : ∀ j, Integrable (f j) P)
    (htail : ∀ j v, 1 ≤ v → P {ω | v < f j ω} ≤ ENNReal.ofReal (Real.exp (-v)))
    (hlim : TendstoInMeasure P (fun j ω => max 0 (f j ω)) atTop (fun _ => 0)) :
    Tendsto (fun j => ∫ ω, max 0 (f j ω) ∂P) atTop (𝓝 0) := by
  let V := (volume : Measure ℝ).restrict (Ioi 0)
  let G (j : ℕ) (v : ℝ) := P {ω | v < max 0 (f j ω)}
  let B (v : ℝ) := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) v +
    ENNReal.ofReal (Real.exp (-v))
  have hB : (∫⁻ v, B v ∂V) ≠ ∞ := by
    have hm : Measurable (fun v : ℝ => ENNReal.ofReal (Real.exp (-v))) := by fun_prop
    change (∫⁻ v, _ + ENNReal.ofReal (Real.exp (-v)) ∂V) ≠ ∞
    rw [lintegral_add_right _ hm,
      lintegral_indicator measurableSet_Ioc]
    exact ENNReal.add_ne_top.mpr ⟨by
      simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact ne_top_of_le_ne_top (by simp : volume (Ioc (0 : ℝ) 1) ≠ ∞)
        (Measure.restrict_apply_le _ _),
      ((integrableOn_exp_neg_Ioi 0).lintegral_lt_top).ne⟩
  have hG : Tendsto (fun j => ∫⁻ v, G j v ∂V) atTop (𝓝 0) := by
    have :=
      tendsto_lintegral_filter_of_dominated_convergence (μ := V) (F := G) (f := fun _ => 0) B
        (Eventually.of_forall fun j => Antitone.measurable fun _ _ hab =>
          measure_mono fun _ hw => hab.trans_lt hw)
        (Eventually.of_forall fun j => (ae_restrict_iff' measurableSet_Ioi).2
          (ae_of_all _ fun v hv => by
            by_cases h : v ≤ 1
            · have hG₁ : G j v ≤ 1 := by
                simpa only [measure_univ] using
                  (measure_mono (subset_univ {ω | v < max 0 (f j ω)}) :
                    G j v ≤ P univ)
              simpa only [B, indicator_of_mem (show v ∈ Ioc (0 : ℝ) 1 from ⟨hv, h⟩)] using
                hG₁.trans le_self_add
            · have he : {ω | v < max 0 (f j ω)} = {ω | v < f j ω} :=
                Set.ext fun ω => (lt_max_iff).trans (or_iff_right (not_lt_of_ge hv.le))
              exact ((le_of_eq (congrArg P he)).trans (htail j v (le_of_not_ge h))).trans
                le_add_self)) hB
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => by
          have ht := tendstoInMeasure_iff_norm.mp hlim v hv
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
            (fun _ => zero_le) (fun j => measure_mono ?_)
          intro ω hw
          change v ≤ ‖max 0 (f j ω) - 0‖
          rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 (f j ω))]
          exact (show v < max 0 (f j ω) from hw).le))
    simpa only [lintegral_zero] using this
  have hEq j : (∫ ω, max 0 (f j ω) ∂P) = (∫⁻ v, G j v ∂V).toReal := by
    have hp : Integrable (fun ω => max 0 (f j ω)) P := by
      simpa only [Real.coe_toNNReal', max_comm] using (hf j).real_toNNReal
    have hnon : 0 ≤ᵐ[P] fun ω => max 0 (f j ω) := ae_of_all _ fun _ => le_max_left _ _
    rw [integral_eq_lintegral_of_nonneg_ae hnon hp.aestronglyMeasurable,
      lintegral_eq_lintegral_meas_lt P hnon hp.aemeasurable]
  have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hG
  change Tendsto (fun j => (∫⁻ v, G j v ∂V).toReal) atTop (𝓝 ((0 : ℝ≥0∞).toReal)) at ht
  simpa only [← hEq, ENNReal.toReal_zero] using ht

private theorem apertureCentral_apertureQ_mul_le (t₀ n t z v : ℝ) (hn : 0 ≤ n) (hz : 0 ≤ z)
    (hv : 1 ≤ v) : apertureQ t₀ n t (z * v) ≤ v * apertureQ t₀ n t z := by
  have hv₀ := zero_le_one.trans hv
  have hp : v ^ ((7 : ℝ) / 10) ≤ v := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (7 : ℝ) / 10 ≤ 1))
  simp only [apertureQ, Real.mul_rpow hz hv₀, mul_add]
  calc
    _ = v * (n ^ ((1 : ℝ) / 3) * z) +
        v ^ ((7 : ℝ) / 10) * (n ^ ((8 : ℝ) / 15) *
          |t - t₀| ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10)) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hp (show 0 ≤ n ^ ((8 : ℝ) / 15) *
      |t - t₀| ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10) by positivity)) _

private theorem apertureCentral_half_le_apertureQ (t₀ n t z : ℝ) (hn : 0 ≤ n) (hz : 0 ≤ z) :
    (1 / 2 : ℝ) * apertureQ t₀ n t z ≤ apertureQ t₀ n t (z / 2) := by
  have hp : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((7 : ℝ) / 10) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (by norm_num : (7 : ℝ) / 10 ≤ 1))
  rw [show z / 2 = z * (1 / 2) by ring, apertureQ, apertureQ,
    Real.mul_rpow hz (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_add]
  calc
    _ ≤ (1 / 2) * (n ^ ((1 : ℝ) / 3) * z) +
        (1 / 2 : ℝ) ^ ((7 : ℝ) / 10) * (n ^ ((8 : ℝ) / 15) *
          |t - t₀| ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10)) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hp (show 0 ≤ n ^ ((8 : ℝ) / 15) *
      |t - t₀| ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10) by positivity)) _
    _ = _ := by ring

/-- Bounded failure parameters and the trial bound rule out a vanishing positive excess. -/
theorem apertureRecord_not_posPart_tendstoInMeasure (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ)
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) (hx : BddAbove (range S.x)) :
    ¬ TendstoInMeasure P (fun j ω => max 0
      (((passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ) -
        (S.n j : ℝ) * slopeCost μ ((S.y j : ℝ) / S.n j)) / (S.chart hQ j).Q))
      atTop (fun _ => 0) := by
  intro hlim
  let A (j : ℕ) := apertureA P μ t₀ (S.n j)
  let t (j : ℕ) := (S.y j : ℝ) / S.n j
  let Y (j : ℕ) (ω : Config 1) :=
    ((passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ) -
      (S.n j : ℝ) * slopeCost μ (t j)) / S.Q j
  obtain ⟨_, _, htrial⟩ := exists_apertureA_le F hW
  have hadm j : IsApertureAdmissible P μ t₀ (S.n j) (A j) :=
    isApertureAdmissible_apertureA P μ t₀ (S.n j) (S.one_le j)
      ⟨_, htrial P hP μ hμ t₀ (S.n j) (S.one_le j)⟩
  have hz j : 0 ≤ S.z j :=
    mul_nonneg (zero_le_one.trans (hadm j).1) (zero_le_one.trans (S.one_le_x j))
  have htail j v (hv : 1 ≤ v) :
      P {ω | v < Y j ω} ≤ ENNReal.ofReal (Real.exp (-v)) := by
    refine (measure_mono ?_).trans ((hadm j).2 _ (S.abs_y_le j) v hv)
    intro ω hω
    have hq : apertureQ t₀ (S.n j) (t j) (A j * v) ≤ apertureQ t₀ (S.n j) (t j) (S.z j * v) := by
      have ha : 0 ≤ A j := zero_le_one.trans (hadm j).1
      have hav := mul_nonneg ha (zero_le_one.trans hv)
      have hle : A j * v ≤ S.z j * v :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha (S.one_le_x j)) (zero_le_one.trans hv)
      unfold apertureQ
      exact add_le_add (mul_le_mul_of_nonneg_left hle (by positivity))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hav hle (by norm_num)) (by positivity))
    have hres := (lt_div_iff₀ (hQ j)).mp (show v < Y j ω from hω)
    exact (hq.trans (apertureCentral_apertureQ_mul_le _ _ _ _ _ (Nat.cast_nonneg _) (hz j)
      hv)).trans_lt
      (hres.trans_le (le_abs_self _))
  have hI j : Integrable (Y j) P :=
    ((integrable_passageTime_of_exp F hW.1 P hP 0 (vtx (S.n j) (S.y j))).sub
      (integrable_const _)).div_const _
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  have hEY j : 0 ≤ ∫ ω, Y j ω ∂P := by
    have hne : (0 : Vertex 1) ≠ vtx (S.n j) (S.y j) := by
      intro he
      have he' : (0 : ℤ) = (S.n j : ℤ) := congrArg Prod.fst he
      have := S.one_le j
      omega
    have hm := (hmean P hP μ hμ 0 (vtx (S.n j) (S.y j)) hne).1
    rw [CurvatureVariance.Infra.FPP.point_zero, sub_zero, norm_point_vtx_eq_mul_slopeCost μ _
      (S.one_le j)] at hm
    simp only [Y, integral_div, integral_sub (integrable_passageTime_of_exp F hW.1 P hP _ _)
      (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact div_nonneg (sub_nonneg.mpr hm) (hQ j).le
  have hp := apertureCentral_integral_posPart_tendsto_zero P Y hI htail hlim
  obtain ⟨X, hX⟩ := hx
  let p := Real.exp (-X)
  have hp₀ : 0 < p := Real.exp_pos _
  have hlow j : p / 2 < ∫ ω, |Y j ω| ∂P := by
    have hq := apertureCentral_half_le_apertureQ t₀ (S.n j) (t j) (S.z j) (Nat.cast_nonneg _) (hz j)
    rw [show S.z j / 2 = A j / 2 * S.x j by unfold ApertureRecordSeq.z A; ring] at hq
    have hsub : {ω | apertureQ t₀ (S.n j) (t j) (A j / 2 * S.x j) <
        |(passageTime ω 0 (vtx (S.n j) (S.y j)) : ℝ) - (S.n j : ℝ) * slopeCost μ (t j)|}
        ⊆ {ω | (1 / 2 : ℝ) ≤ |Y j ω|} := by
      intro ω hw
      change 1 / 2 ≤ |Y j ω|
      unfold Y
      rw [abs_div, abs_of_pos (hQ j), le_div_iff₀ (hQ j)]
      exact (hq.trans_lt hw).le
    have he : ENNReal.ofReal p < P {ω | (1 / 2 : ℝ) ≤ |Y j ω|} :=
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (neg_le_neg (hX (mem_range_self j))))).trans_lt ((S.fail j).trans_le (measure_mono hsub))
    have he' : p < P.real {ω | (1 / 2 : ℝ) ≤ |Y j ω|} := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top P _)).mpr he
      simpa only [ENNReal.toReal_ofReal hp₀.le, measureReal_def] using h
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all P fun ω => abs_nonneg (Y j ω)) (hI j).abs (1 / 2)
    linarith only [hm, he']
  have hp' : ∀ᶠ j in atTop, (∫ ω, max 0 (Y j ω) ∂P) < p / 4 :=
    hp.eventually (gt_mem_nhds (by positivity : 0 < p / 4))
  obtain ⟨j, hj⟩ := hp'.exists
  have he := integral_abs_eq_two_mul_integral_posPart_sub_integral (hI j)
  simp only [PosPart.posPart, max_comm (Y j _) 0] at he
  linarith only [hlow j, hEY j, hj, he]

end FPPLattice
