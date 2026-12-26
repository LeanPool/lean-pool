/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Geometry.Volume.BrunnConcavity
public import LeanPool.Hadwiger.Geometry.Volume.FractionalCovering
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.TypeStar

/-!
# Overlap energy and covering measures

The covariogram is supplied by Lean Convex Geometry. This file connects it to the
convolution density and pointwise covering condition in §2 of the preprint.
-/

open Set MeasureTheory ConvexGeom
open scoped ENNReal Pointwise

namespace Hadwiger

public section

section TranslateMass

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E]

/-- The mass of translation vectors for which the translate of the tile contains the point. -/
@[expose]
noncomputable def translateMass (T : Set E) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  μ ((fun b => x - b) ⁻¹' T)

theorem measurable_translateMass [MeasurableSub₂ E] (T : Set E) (hT : MeasurableSet T)
    (μ : Measure E) [SFinite μ] : Measurable (translateMass T μ) :=
  measurable_measure_prodMk_left ((measurable_fst.sub measurable_snd) hT)

theorem translateMass_eq_zero_of_notMem_add {A T : Set E} {μ : Measure E}
    (hμ : μ Aᶜ = 0) {x : E} (hx : x ∉ A + T) : translateMass T μ x = 0 := by
  apply measure_mono_null _ hμ
  intro b hb hba
  exact hx (Set.mem_add.mpr ⟨b, hba, x - b, hb, by abel⟩)

end TranslateMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The overlap potential of a measure at a point. -/
@[expose]
noncomputable def overlapPotential (T : Set E) (μ : Measure E) (a : E) : ℝ≥0∞ :=
  ∫⁻ b, covariogram volume T (a - b) ∂μ

/-- The double integral of the covariogram against a measure. -/
@[expose]
noncomputable def overlapEnergy (T : Set E) (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻ a, overlapPotential T μ a ∂μ

/-- The infimum of overlap energy among probability measures carried by the target set. -/
@[expose]
noncomputable def minimumOverlapEnergy (A T : Set E) : ℝ≥0∞ :=
  ⨅ p : {μ : ProbabilityMeasure E // (μ : Measure E) Aᶜ = 0},
    overlapEnergy T (p.val : Measure E)

/-- Integrating the translate mass over all points gives the tile volume times the total mass. -/
theorem lintegral_translateMass {T : Set E} (hT : MeasurableSet T) (μ : Measure E)
    [SFinite μ] : ∫⁻ x, translateMass T μ x = volume T * μ univ := by
  let R : Set (E × E) := (fun p => p.1 - p.2) ⁻¹' T
  have hR : MeasurableSet R := (measurable_fst.sub measurable_snd) hT
  calc
    ∫⁻ x, translateMass T μ x = (volume.prod μ) R := (Measure.prod_apply hR).symm
    _ = ∫⁻ b, volume ((fun x => x - b) ⁻¹' T) ∂μ := Measure.prod_apply_symm hR
    _ = volume T * μ univ := by
      simp only [sub_eq_add_neg, measure_preimage_add_right, lintegral_const]

private theorem volume_neg_eq (S : Set E) : volume (-S) = volume S := by
  have he : -S = (-1 : ℝ) • S := by
    ext x
    simp
  rw [he, Measure.addHaar_smul]
  simp

private theorem measurePreserving_sub_from (a : E) :
    MeasurePreserving (fun y : E => a - y) volume volume := by
  have hneg : MeasurePreserving (fun y : E => -y) volume volume := by
    refine ⟨measurable_neg, Measure.ext fun S hS => ?_⟩
    rw [Measure.map_apply measurable_neg hS]
    exact volume_neg_eq S
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left volume a).comp hneg

private theorem density_apply {T U : Set E} (hT : MeasurableSet T) (hU : MeasurableSet U)
    (μ : Measure E) [SFinite μ] :
    (volume.withDensity (translateMass T μ)) U =
      ∫⁻ b, volume (U ∩ (fun y => y - b) ⁻¹' T) ∂μ := by
  let R : Set (E × E) := {p | p.1 ∈ U ∧ p.1 - p.2 ∈ T}
  have hR : MeasurableSet R := (measurable_fst hU).inter ((measurable_fst.sub measurable_snd) hT)
  have hslice (y : E) :
      μ (Prod.mk y ⁻¹' R) = U.indicator (translateMass T μ) y := by
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      congr 1
      ext b
      simp [R, hy]
    · have hEmpty : Prod.mk y ⁻¹' R = ∅ := by
        ext b
        simp [R, hy]
      simp [hEmpty, hy]
  calc
    (volume.withDensity (translateMass T μ)) U =
        ∫⁻ y in U, translateMass T μ y := withDensity_apply _ hU
    _ = ∫⁻ y, μ (Prod.mk y ⁻¹' R) := by
      simp_rw [hslice]
      exact (lintegral_indicator hU _).symm
    _ = (volume.prod μ) R := (Measure.prod_apply hR).symm
    _ = _ := Measure.prod_apply_symm hR

/-- Convolution with the reflected tile, followed by convolution with the tile, gives the
overlap potential. This form computes how much of the density covers a particular point. -/
theorem reflectedDensity_apply {T : Set E} (hT : MeasurableSet T) (μ : Measure E)
    [SFinite μ] (a : E) :
    (volume.withDensity (translateMass (-T) μ)) ((fun y => a - y) ⁻¹' T) =
      overlapPotential T μ a := by
  have hU : MeasurableSet ((fun y : E => a - y) ⁻¹' T) := (measurable_const.sub measurable_id) hT
  rw [density_apply hT.neg hU]
  apply lintegral_congr
  intro b
  have hpre : (fun y => a - y) ⁻¹' T ∩ (fun y => y - b) ⁻¹' (-T) =
      (fun y => a - y) ⁻¹' {z | z ∈ T ∧ z - (a - b) ∈ T} := by
    ext y
    change (a - y ∈ T ∧ -(y - b) ∈ T) ↔ (a - y ∈ T ∧ a - y - (a - b) ∈ T)
    have he : a - y - (a - b) = -(y - b) := by abel
    rw [he]
  rw [hpre]
  exact (measurePreserving_sub_from a).measure_preimage
    (hT.inter ((measurable_id.sub measurable_const) hT)).nullMeasurableSet

private theorem density_apply_translate {T : Set E} (hT : MeasurableSet T) (μ : Measure E)
    [SFinite μ] (a : E) :
    (volume.withDensity (translateMass T μ)) ((fun y => y - a) ⁻¹' T) =
      overlapPotential T μ a := by
  have hU : MeasurableSet ((fun y : E => y - a) ⁻¹' T) := (measurable_id.sub measurable_const) hT
  rw [density_apply hT hU]
  apply lintegral_congr
  intro b
  have hpre : (fun y => y - a) ⁻¹' T ∩ (fun y => y - b) ⁻¹' T =
      (fun y => y - b) ⁻¹' {z | z ∈ T ∧ z - (a - b) ∈ T} := by
    ext y
    change (y - a ∈ T ∧ y - b ∈ T) ↔ (y - b ∈ T ∧ y - b - (a - b) ∈ T)
    have he : y - b - (a - b) = y - a := by abel
    rw [he, and_comm]
  have hsub : (fun y : E => y - b) = fun y => y + -b := funext fun _ => sub_eq_add_neg _ _
  rw [hpre, hsub, measure_preimage_add_right]
  rfl

/-- The overlap energy is the integral of the square of the convolution density. -/
theorem overlapEnergy_eq_lintegral_sq {T : Set E} (hT : IsCompact T) (μ : ProbabilityMeasure E) :
    overlapEnergy T (μ : Measure E) = ∫⁻ x, (translateMass T (μ : Measure E) x) ^ 2 := by
  let f := translateMass T (μ : Measure E)
  let ν := volume.withDensity f
  let R : Set (E × E) := (fun p => p.1 - p.2) ⁻¹' T
  have hTm := hT.isClosed.measurableSet
  have hR : MeasurableSet R := (measurable_fst.sub measurable_snd) hTm
  have hν : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity (by rw [lintegral_translateMass hTm, measure_univ, mul_one]
                                    exact hT.measure_lt_top.ne)
  have hf := measurable_translateMass T hTm (μ : Measure E)
  calc
    _ = ∫⁻ a, ν ((fun y => y - a) ⁻¹' T) ∂(μ : Measure E) := by
      simp_rw [ν, f, density_apply_translate hTm]
      rfl
    _ = (ν.prod (μ : Measure E)) R := (Measure.prod_apply_symm hR).symm
    _ = ∫⁻ y, f y ∂ν := Measure.prod_apply hR
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hf hf]
      simp only [Pi.mul_apply, pow_two]

/-- The Cauchy–Schwarz bound (3), for any admissible probability measure. -/
theorem volume_sq_le_mul_overlapEnergy {A T : Set E} (hA : IsCompact A)
    (hT : IsCompact T) {μ : ProbabilityMeasure E} (hμ : (μ : Measure E) Aᶜ = 0) :
    volume T * volume T ≤ volume (A + T) * overlapEnergy T (μ : Measure E) := by
  let f := translateMass T (μ : Measure E)
  let W := A + T
  have hm : MeasurableSet W := (hA.add hT).isClosed.measurableSet
  have hf := measurable_translateMass T hT.isClosed.measurableSet (μ : Measure E)
  have hZero {x : E} (hx : x ∉ W) : f x = 0 := translateMass_eq_zero_of_notMem_add hμ hx
  have hLin : ∫⁻ x in W, f x = volume T := by
    rw [← lintegral_indicator hm]
    have he : W.indicator f = f := by
      ext x
      by_cases hx : x ∈ W <;> simp [hx, hZero]
    rw [he, lintegral_translateMass hT.isClosed.measurableSet, measure_univ, mul_one]
  have hSq : ∫⁻ x in W, f x ^ 2 = overlapEnergy T (μ : Measure E) := by
    rw [← lintegral_indicator hm, overlapEnergy_eq_lintegral_sq hT]
    refine lintegral_congr fun x => ?_
    change W.indicator (fun y => f y ^ (2 : ℕ)) x = f x ^ (2 : ℕ)
    by_cases hx : x ∈ W
    · simp [hx]
    · simp [hx, hZero hx]
  have hTwo : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict W) hTwo
    (f := f) (g := fun _ => 1) hf.aemeasurable measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.rpow_two, hLin, hSq] at hHolder
  have h := pow_le_pow_left hHolder 2
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast] at h
  norm_num [pow_two, mul_comm, W] at h ⊢
  exact h

/-- If the potential is everywhere at least the positive energy value, the reflected
density yields the covering measure with the mass asserted in Proposition 1. -/
theorem exists_coveringMeasure_of_potential {A T : Set E} (hA : IsCompact A)
    (hT : IsCompact T) (hT0 : volume T ≠ 0) {μ : ProbabilityMeasure E}
    (hμ : (μ : Measure E) Aᶜ = 0) {e : ℝ≥0∞} (he0 : e ≠ 0) (heTop : e ≠ ⊤)
    (hPotential : ∀ a ∈ A, e ≤ overlapPotential T (μ : Measure E) a)
    (hEnergy : volume T * volume T ≤ volume (A + T) * e) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧ IsFractionalTranslativeCover A T ν ∧
      ν ≪ volume ∧ ν (A - T)ᶜ = 0 ∧
      ν univ = volume T / e ∧ ν univ ≤ volume (A + T) / volume T := by
  let f := translateMass (-T) (μ : Measure E)
  let ν : Measure E := e⁻¹ • (volume.withDensity f)
  have hTm := hT.isClosed.measurableSet
  have hTTop : volume T ≠ ⊤ := hT.measure_lt_top.ne
  have hMass : ν univ = volume T / e := by
    change (e⁻¹ • volume.withDensity f) univ = _
    rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ]
    rw [Measure.restrict_univ]
    change e⁻¹ * (∫⁻ y, translateMass (-T) (μ : Measure E) y) = _
    rw [lintegral_translateMass hTm.neg, volume_neg_eq, measure_univ, mul_one, div_eq_mul_inv,
      mul_comm]
  have hMassLe : ν univ ≤ volume (A + T) / volume T := by
    rw [hMass]
    apply (ENNReal.le_div_iff_mul_le (Or.inl hT0) (Or.inl hTTop)).mpr
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    exact (ENNReal.div_le_iff_le_mul (Or.inl he0) (Or.inl heTop)).mpr hEnergy
  refine ⟨ν, ⟨?_⟩, ?_, (withDensity_absolutelyContinuous _ _).smul_left _, ?_, hMass, hMassLe⟩
  · rw [hMass, div_eq_mul_inv]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hTTop (ENNReal.inv_ne_top.mpr he0))
  · intro a ha
    change 1 ≤ (e⁻¹ • volume.withDensity f) ((fun y => a - y) ⁻¹' T)
    rw [smul_apply, smul_eq_mul, reflectedDensity_apply hTm]
    calc
      1 = e⁻¹ * e := (ENNReal.inv_mul_cancel he0 heTop).symm
      _ ≤ e⁻¹ * overlapPotential T (μ : Measure E) a := mul_le_mul_right (hPotential a ha) _
  · have hset : A - T = A + -T := sub_eq_add_neg A T
    have hMeas : MeasurableSet (A - T)ᶜ := (hset ▸ (hA.add hT.neg).isClosed.measurableSet.compl)
    change (e⁻¹ • volume.withDensity f) (A - T)ᶜ = _
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hMeas]
    have hz : ∫⁻ y in (A - T)ᶜ, f y = 0 :=
      setLIntegral_eq_zero hMeas fun _ hy =>
        translateMass_eq_zero_of_notMem_add hμ (hset ▸ hy)
    rw [hz, mul_zero]

/-- Every overlap energy is bounded by the volume of the tile. -/
theorem overlapEnergy_le_volume (T : Set E) (μ : ProbabilityMeasure E) :
    overlapEnergy T (μ : Measure E) ≤ volume T := by
  have hPotential (a : E) : overlapPotential T (μ : Measure E) a ≤ volume T := calc
    _ ≤ ∫⁻ _ : E, volume T ∂(μ : Measure E) :=
      lintegral_mono fun b => covariogram_le_self volume T (a - b)
    _ = _ := by simp
  calc
    _ ≤ ∫⁻ _ : E, volume T ∂(μ : Measure E) := lintegral_mono hPotential
    _ = _ := by simp

/-- The attainment and first-variation inputs of §2, stated at a common minimizing measure. -/
@[expose]
def OverlapMinimization (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ {A T : Set E}, IsCompact A → A.Nonempty → IsCompact T → volume T ≠ 0 →
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) Aᶜ = 0 ∧
      overlapEnergy T (μ : Measure E) = minimumOverlapEnergy A T ∧
      ∀ a ∈ A, overlapEnergy T (μ : Measure E) ≤ overlapPotential T (μ : Measure E) a

/-- Proposition 1, reduced to attainment of the minimum and the first variation. -/
theorem exists_coveringMeasure (hMin : OverlapMinimization E) {A T : Set E}
    (hA : IsCompact A) (hAne : A.Nonempty) (hT : IsCompact T) (hT0 : volume T ≠ 0) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧ IsFractionalTranslativeCover A T ν ∧
      ν ≪ volume ∧ ν (A - T)ᶜ = 0 ∧
      ν univ = volume T / minimumOverlapEnergy A T ∧
      ν univ ≤ volume (A + T) / volume T := by
  obtain ⟨μ, hμ, hEq, hPotential⟩ := hMin hA hAne hT hT0
  have hEnergy := volume_sq_le_mul_overlapEnergy hA hT hμ
  rw [← hEq]
  have he0 : overlapEnergy T (μ : Measure E) ≠ 0 := by
    intro he
    rw [he, mul_zero, nonpos_iff_eq_zero] at hEnergy
    exact mul_ne_zero hT0 hT0 hEnergy
  have heTop : overlapEnergy T (μ : Measure E) ≠ ⊤ :=
    ((overlapEnergy_le_volume T μ).trans_lt hT.measure_lt_top).ne
  exact exists_coveringMeasure_of_potential hA hT hT0 hμ he0 heTop hPotential hEnergy

/-- For nested tiles the covariogram changes by at most twice the volume of the difference. -/
theorem covariogram_le_add_volume_sdiff {S T : Set E} (z : E) :
    covariogram volume T z ≤ covariogram volume S z + 2 * volume (T \ S) := by
  let B : Set E := {y | y ∈ S ∧ y - z ∈ S}
  let D := T \ S
  let D' := (fun y => y - z) ⁻¹' D
  have hsub : {y | y ∈ T ∧ y - z ∈ T} ⊆ B ∪ D ∪ D' := by
    intro y hy
    by_cases hys : y ∈ S
    · by_cases hyzs : y - z ∈ S
      · exact Or.inl (Or.inl ⟨hys, hyzs⟩)
      · exact Or.inr ⟨hy.2, hyzs⟩
    · exact Or.inl (Or.inr ⟨hy.1, hys⟩)
  have he : volume D' = volume D := by
    simp [D', sub_eq_add_neg, measure_preimage_add_right]
  calc
    covariogram volume T z ≤ volume (B ∪ D ∪ D') := measure_mono hsub
    _ ≤ volume (B ∪ D) + volume D' := measure_union_le _ _
    _ ≤ volume B + volume D + volume D' := add_le_add_left (measure_union_le _ _) _
    _ = covariogram volume S z + 2 * volume (T \ S) := by
      rw [he, two_mul, add_assoc]
      rfl

/-- Monotonicity of overlap energy in the tile. -/
theorem overlapEnergy_mono {S T : Set E} (hST : S ⊆ T) (μ : Measure E) :
    overlapEnergy S μ ≤ overlapEnergy T μ :=
  lintegral_mono fun _ => lintegral_mono fun _ => measure_mono
    (fun _ hy => ⟨hST hy.1, hST hy.2⟩)

/-- The change in energy is bounded uniformly over all probability measures. -/
theorem overlapEnergy_le_add_volume_sdiff {S T : Set E}
    (μ : ProbabilityMeasure E) :
    overlapEnergy T (μ : Measure E) ≤ overlapEnergy S (μ : Measure E) + 2 * volume (T \ S) := by
  let c : ℝ≥0∞ := 2 * volume (T \ S)
  have hp (a : E) :
      overlapPotential T (μ : Measure E) a ≤ overlapPotential S (μ : Measure E) a + c := calc
    _ ≤ ∫⁻ b, (covariogram volume S (a - b) + c) ∂(μ : Measure E) :=
      lintegral_mono fun b => covariogram_le_add_volume_sdiff (a - b)
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rfl
  calc
    _ ≤ ∫⁻ a, (overlapPotential S (μ : Measure E) a + c) ∂(μ : Measure E) := lintegral_mono hp
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rfl

/-- The infimum of the energy is bounded by the energy of any admissible measure. -/
theorem minimumOverlapEnergy_le {A T : Set E} {μ : ProbabilityMeasure E}
    (hμ : (μ : Measure E) Aᶜ = 0) :
    minimumOverlapEnergy A T ≤ overlapEnergy T (μ : Measure E) :=
  iInf_le (fun p : {ν : ProbabilityMeasure E // (ν : Measure E) Aᶜ = 0} =>
    overlapEnergy T (p.val : Measure E)) ⟨μ, hμ⟩

end

end Hadwiger
