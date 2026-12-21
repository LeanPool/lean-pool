/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Energy
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Attainment and the first variation of overlap energy

Regularity of Haar measure gives continuity of the covariogram. The energy is
then weakly continuous on the compact set of admissible probability measures.
-/

open Filter MeasureTheory Set ConvexGeom
open scoped ENNReal NNReal Pointwise Topology

namespace Hadwiger

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The covariogram of a compact tile is continuous. An open neighborhood with small
excess volume controls the effect of small translations uniformly. -/
theorem continuous_toReal_covariogram {T : Set E} (hT : IsCompact T) :
    Continuous (fun x : E => (covariogram volume T x).toReal) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  have he : 0 < ε / 2 := by positivity
  obtain ⟨U, hTU, ho, hUfin, hUD⟩ := hT.isClosed.measurableSet.exists_isOpen_sdiff_lt
    (μ := volume) hT.measure_lt_top.ne (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨r, hr, hR⟩ := hT.exists_thickening_subset_open ho hTU
  refine ⟨r, hr, fun y hy => ?_⟩
  have hDfin : volume (U \ T) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt hUfin).ne
  have hD : (volume (U \ T)).toReal < ε / 2 := by
    simpa [ENNReal.toReal_ofReal he.le] using
      (ENNReal.toReal_lt_toReal hDfin ENNReal.ofReal_ne_top).mpr hUD
  have hshift (a b : E) (hab : dist a b < r) :
      covariogram volume T a ≤ covariogram volume U b := by
    apply measure_mono
    intro z hz
    refine ⟨hTU hz.1, hR (Metric.mem_thickening_iff.mpr ⟨z - a, hz.2, ?_⟩)⟩
    rw [dist_eq_norm] at hab ⊢
    convert hab using 2
    abel
  have hbound (a b : E) (hab : dist a b < r) :
      (covariogram volume T a).toReal ≤
        (covariogram volume T b).toReal + 2 * (volume (U \ T)).toReal := by
    have hTb : covariogram volume T b ≠ ⊤ :=
      ((covariogram_le_self volume T b).trans_lt hT.measure_lt_top).ne
    have h2D : 2 * volume (U \ T) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hDfin
    have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hTb, h2D⟩)
      ((hshift a b hab).trans (covariogram_le_add_volume_sdiff b))
    simpa [ENNReal.toReal_add hTb h2D, ENNReal.toReal_mul] using hl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hbound x y (by simpa [dist_comm] using hy)],
    by linarith [hbound y x hy]⟩

theorem continuous_covariogram {T : Set E} (hT : IsCompact T) :
    Continuous (covariogram volume T) := by
  have hc := ENNReal.continuous_ofReal.comp (continuous_toReal_covariogram hT)
  have he :
      ENNReal.ofReal ∘ (fun x => (covariogram volume T x).toReal) = covariogram volume T := by
    funext x
    exact ENNReal.ofReal_toReal ((covariogram_le_self volume T x).trans_lt hT.measure_lt_top).ne
  exact he ▸ hc

private noncomputable def boundedCovariogramKernel {T : Set E} (hT : IsCompact T) :
    BoundedContinuousFunction (E × E) ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p => ((covariogram volume T (p.1 - p.2)).toReal).toNNReal,
      (continuous_real_toNNReal.comp (continuous_toReal_covariogram hT)).comp
        (continuous_fst.sub continuous_snd)⟩ (volume T).toReal <| by
    let V := (volume T).toReal
    intro p q
    change dist ((covariogram volume T (p.1 - p.2)).toReal.toNNReal)
      ((covariogram volume T (q.1 - q.2)).toReal.toNNReal) ≤ V
    have hb (p : E × E) : (covariogram volume T (p.1 - p.2)).toReal ≤ V :=
      ENNReal.toReal_mono hT.measure_lt_top.ne (covariogram_le_self volume T _)
    change dist (↑((covariogram volume T (p.1 - p.2)).toReal.toNNReal) : ℝ)
      (↑((covariogram volume T (q.1 - q.2)).toReal.toNNReal) : ℝ) ≤ V
    rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
      Real.dist_eq, abs_le]
    exact ⟨by linarith [hb q, ENNReal.toReal_nonneg (a := covariogram volume T (p.1 - p.2))],
      by linarith [hb p, ENNReal.toReal_nonneg (a := covariogram volume T (q.1 - q.2))]⟩

/-- Weak continuity of the energy follows from weak continuity of product measures. -/
theorem continuous_overlapEnergy {T : Set E} (hT : IsCompact T) :
    Continuous (fun μ : ProbabilityMeasure E => overlapEnergy T (μ : Measure E)) := by
  let k := boundedCovariogramKernel hT
  have hk (p : E × E) : (k p : ℝ≥0∞) = covariogram volume T (p.1 - p.2) :=
    ENNReal.ofReal_toReal
      ((covariogram_le_self volume T (p.1 - p.2)).trans_lt hT.measure_lt_top).ne
  have hCont : Continuous (fun μ : ProbabilityMeasure E => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  refine ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction k).comp hCont).congr
    fun μ => ?_
  change ∫⁻ p, (k p : ℝ≥0∞) ∂((μ : Measure E).prod (μ : Measure E)) =
    overlapEnergy T (μ : Measure E)
  simp_rw [hk]
  exact lintegral_prod _ ((continuous_covariogram hT).measurable.comp
    (measurable_fst.sub measurable_snd)).aemeasurable

/-- The energy infimum is attained on every nonempty compact target set. -/
theorem exists_minimumOverlapEnergy_measure {A T : Set E} (hA : IsCompact A) (hAne : A.Nonempty)
    (hT : IsCompact T) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) Aᶜ = 0 ∧
      overlapEnergy T (μ : Measure E) = minimumOverlapEnergy A T := by
  let P : Set (ProbabilityMeasure E) := {μ | (μ : Measure E) Aᶜ = 0}
  have hP : IsCompact P := by
    convert isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => 0) (K := fun _ : ℕ => A) tendsto_const_nhds (fun _ => hA)
      (Or.inr monotone_const) using 1
    ext μ
    simp [P, ProbabilityMeasure.null_iff_toMeasure_null]
  have hPne : P.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    refine ⟨⟨Measure.dirac a, inferInstance⟩, ?_⟩
    change Measure.dirac a Aᶜ = 0
    rw [Measure.dirac_apply' _ hA.isClosed.measurableSet.compl]
    simp [ha]
  obtain ⟨μ, hμ, hmin⟩ := hP.exists_isMinOn hPne (continuous_overlapEnergy hT).continuousOn
  refine ⟨μ, hμ, le_antisymm ?_ (minimumOverlapEnergy_le hμ)⟩
  exact le_iInf fun ν => hmin ν.property

private theorem overlapEnergy_smul_measure {T : Set E} (μ : Measure E) (c : ℝ≥0∞)
    (hc : c ≠ ⊤) : overlapEnergy T (c • μ) = (c * c) * overlapEnergy T μ := by
  unfold overlapEnergy overlapPotential
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ hc, mul_assoc]

private theorem overlapEnergy_add_smul_dirac {T : Set E} (hT : IsCompact T)
    (μ : Measure E) (a : E) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    overlapEnergy T (μ + c • Measure.dirac a) =
      overlapEnergy T μ + 2 * c * overlapPotential T μ a + c * c * volume T := by
  have hp (x : E) :
      overlapPotential T (μ + c • Measure.dirac a) x =
        overlapPotential T μ x + c * covariogram volume T (x - a) := by
    simp [overlapPotential, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  have hcov : Measurable (fun x => covariogram volume T (x - a)) :=
    (continuous_covariogram hT).measurable.comp (measurable_id.sub measurable_const)
  have he : ∫⁻ x, covariogram volume T (x - a) ∂μ = overlapPotential T μ a := by
    refine lintegral_congr fun x => ?_
    have hxa : x - a = -(a - x) := by abel
    rw [hxa, covariogram_neg]
  calc
    overlapEnergy T (μ + c • Measure.dirac a) =
        (∫⁻ x, overlapPotential T (μ + c • Measure.dirac a) x ∂μ) +
          c * overlapPotential T (μ + c • Measure.dirac a) a := by
      simp [overlapEnergy, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    _ = overlapEnergy T μ + 2 * c * overlapPotential T μ a + c * c * volume T := by
      simp_rw [hp]
      rw [lintegral_add_right _ (hcov.const_mul c), lintegral_const_mul' _ _ hc, he,
        sub_self, covariogram_zero, ← overlapEnergy]
      ring

/-- Adding a small Dirac mass and renormalizing gives the pointwise first variation. -/
theorem minimumOverlapEnergy_le_overlapPotential {A T : Set E} (hA : MeasurableSet A)
    (hT : IsCompact T) {μ : ProbabilityMeasure E} (hμ : (μ : Measure E) Aᶜ = 0)
    (he : overlapEnergy T (μ : Measure E) = minimumOverlapEnergy A T)
    {a : E} (ha : a ∈ A) :
    overlapEnergy T (μ : Measure E) ≤ overlapPotential T (μ : Measure E) a := by
  let e := overlapEnergy T (μ : Measure E)
  let p := overlapPotential T (μ : Measure E) a
  let V := volume T
  have hVT : V ≠ ⊤ := hT.measure_lt_top.ne
  have hET : e ≠ ⊤ := ((overlapEnergy_le_volume T μ).trans_lt hT.measure_lt_top).ne
  have hP : p ≤ V := by
    calc
      p ≤ ∫⁻ _ : E, V ∂(μ : Measure E) :=
        lintegral_mono fun b => covariogram_le_self volume T (a - b)
      _ = V := by rw [lintegral_const, measure_univ, mul_one]
  have hPT : p ≠ ⊤ := ne_top_of_le_ne_top hVT hP
  change e ≤ p
  by_contra hn
  have hlt : p.toReal < e.toReal := (ENNReal.toReal_lt_toReal hPT hET).mpr (lt_of_not_ge hn)
  let s := (e.toReal - p.toReal) / (V.toReal + 1)
  have hs : 0 < s := div_pos (sub_pos.mpr hlt) (by positivity)
  have hsV : s * V.toReal < e.toReal - p.toReal := calc
    s * V.toReal < s * (V.toReal + 1) := by gcongr; linarith
    _ = e.toReal - p.toReal := div_mul_cancel₀ _ (by positivity)
  let c := ENNReal.ofReal s
  let b : ℝ≥0∞ := 1 + c
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb₀ : b ≠ 0 := by simp [b]
  have hbT : b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨by norm_num, hc⟩
  let ω : Measure E := b⁻¹ • ((μ : Measure E) + c • Measure.dirac a)
  have hω : ω univ = 1 := by
    simp only [ω, smul_apply, smul_eq_mul, add_apply, measure_univ, mul_one]
    exact ENNReal.inv_mul_cancel hb₀ hbT
  let ν : ProbabilityMeasure E := ⟨ω, ⟨hω⟩⟩
  have hν : (ν : Measure E) Aᶜ = 0 := by
    change ω Aᶜ = 0
    have hDirac : Measure.dirac a Aᶜ = 0 := by
      rw [Measure.dirac_apply' _ hA.compl]
      simp [ha]
    simp [ω, smul_apply, hμ, hDirac]
  have hMin := minimumOverlapEnergy_le (A := A) (T := T) hν
  rw [← he] at hMin
  change e ≤ overlapEnergy T ω at hMin
  rw [show ω = b⁻¹ • ((μ : Measure E) + c • Measure.dirac a) from rfl,
    overlapEnergy_smul_measure _ _ (ENNReal.inv_ne_top.mpr hb₀),
    overlapEnergy_add_smul_dirac hT _ _ _ hc] at hMin
  have hfin : (b⁻¹ * b⁻¹) * (e + 2 * c * p + c * c * V) ≠ ⊤ := by
    have hbInv := ENNReal.inv_ne_top.mpr hb₀
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hbInv hbInv)
      (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨hET, ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (by norm_num) hc) hPT⟩,
          ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hc) hVT⟩)
  have hR := ENNReal.toReal_mono hfin hMin
  have hbr : b.toReal = 1 + s := by
    rw [show b = 1 + c from rfl, ENNReal.toReal_add (by norm_num) hc, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hs.le]
  have hMidFin : 2 * c * p ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) hc) hPT
  have hLastFin : c * c * V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hc) hVT
  have hReal : e.toReal ≤ (1 + s)⁻¹ * (1 + s)⁻¹ *
      (e.toReal + 2 * s * p.toReal + s * s * V.toReal) := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add hET hMidFin,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hET, hMidFin⟩) hLastFin,
      hbr, c, ENNReal.toReal_ofReal hs.le] using hR
  have hBs : 0 < 1 + s := by linarith
  have hCancel : (1 + s)⁻¹ * (1 + s)⁻¹ *
        (e.toReal + 2 * s * p.toReal + s * s * V.toReal) * (1 + s) ^ 2 =
      e.toReal + 2 * s * p.toReal + s * s * V.toReal := by
    field_simp [hBs.ne']
  have hMult := mul_le_mul_of_nonneg_right hReal (sq_nonneg (1 + s))
  rw [hCancel] at hMult
  have hStep : (2 * e.toReal + s * e.toReal) * s ≤
      (2 * p.toReal + s * V.toReal) * s := by
    linarith only [hMult]
  have hStep' := (mul_le_mul_iff_of_pos_right hs).mp hStep
  linarith only [hStep', hlt, hsV, mul_nonneg hs.le (ENNReal.toReal_nonneg (a := e))]

/-- Compactness and the first variation provide all the inputs for the covering construction. -/
theorem overlapMinimization : OverlapMinimization E := by
  intro A T hA hAne hT _
  obtain ⟨μ, hμ, hMin⟩ := exists_minimumOverlapEnergy_measure hA hAne hT
  exact ⟨μ, hμ, hMin, fun _ ha =>
    minimumOverlapEnergy_le_overlapPotential hA.isClosed.measurableSet hT hμ hMin ha⟩

end

end Hadwiger
