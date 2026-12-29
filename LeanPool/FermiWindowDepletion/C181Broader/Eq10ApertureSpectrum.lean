/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.UnitCircleHaar
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10BandMaps
public import LeanPool.C182DirectionalRank.C182TriadOp.HilbertSchmidt
public import LeanPool.FermiWindowDepletion.C182Physical.Restriction
import LeanPool.C182DirectionalRank.C182Rank.FourierRepresentative
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring

/-! # Eq10 Aperture Spectrum -/

public section
noncomputable section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped ENNReal FourierTransform InnerProductSpace Pointwise ComplexConjugate Topology

namespace C181Broader

/-- The cycle-frequency set corresponding to the printed angular body. -/
@[expose] def eq10CycleBand {d : ℕ} (F : Set (PhysicalSpace d)) : Set (PhysicalSpace d) :=
  {p | (2 * Real.pi) • p ∈ F}

/-- Convert the angular-frequency body to cycle-frequency coordinates. -/
theorem eq10CycleBand_eq_smul {d : ℕ} (F : Set (PhysicalSpace d)) :
    eq10CycleBand F = ((2 * Real.pi)⁻¹ : ℝ) • F := by
  have hπ : 0 < 2 * Real.pi := by positivity
  ext p
  change (2 * Real.pi) • p ∈ F ↔ p ∈ ((2 * Real.pi)⁻¹ : ℝ) • F
  rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hπ.ne'), inv_inv]

/-- The cycle-frequency body of a compact angular body is compact. -/
theorem eq10CycleBand_isCompact {d : ℕ} {F : Set (PhysicalSpace d)} (hF : IsCompact F) :
    IsCompact (eq10CycleBand F) := by
  rw [eq10CycleBand_eq_smul]
  exact hF.smul _

/-- Lebesgue measure restricted to a compact frequency band is finite. -/
theorem eq10CycleBand_restrict_finite {d : ℕ} {F : Set (PhysicalSpace d)} (hF : IsCompact F) :
    IsFiniteMeasure (volume.restrict (eq10CycleBand F)) :=
  isFiniteMeasure_restrict.mpr (eq10CycleBand_isCompact hF).measure_lt_top.ne

/-- Compact windows supply positive norm bounds for both the cycle-frequency and spatial bodies. -/
theorem eq10_compact_body_norm_bounds {d : ℕ} {A F : Set (PhysicalSpace d)}
    (hA : IsCompact A) (hF : IsCompact F) :
    ∃ M L : ℝ, 1 ≤ M ∧ 1 ≤ L ∧ (∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M) ∧ ∀ x ∈ A, ‖x‖ ≤ L := by
  obtain ⟨L, hLB⟩ := hA.isBounded.subset_closedBall 0
  obtain ⟨M, hMB⟩ := (eq10CycleBand_isCompact hF).isBounded.subset_closedBall 0
  refine ⟨max M 1, max L 1, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro p hp
    have h := hMB hp
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  · intro x hx
    have h := hLB hx
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)

private theorem eq10CycleBand_measurable {d : ℕ} {F : Set (PhysicalSpace d)} (hF : MeasurableSet
  F) :
    MeasurableSet (eq10CycleBand F) :=
  hF.preimage (continuous_const_smul (2 * Real.pi : ℝ)).measurable

private def planeFrequency {d : ℕ} (F : Set (PhysicalSpace d)) :
    eq10PlaneBand F →L[ℂ] Lp ℂ 2 (volume.restrict (eq10CycleBand F)) :=
  (LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 (eq10CycleBand F)).comp
    ((Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).toLinearIsometry.toContinuousLinearMap.comp
      (eq10PlaneBand F).subtypeL)

private theorem planeFrequency_norm {d : ℕ} {F : Set (PhysicalSpace d)} (hF : MeasurableSet F)
    (v : eq10PlaneBand F) : ‖planeFrequency F v‖ = ‖v‖ := by
  let Q := eq10CycleBand F
  let u := Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ (v : PhysicalL2 d)
  let O := LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Qᶜ
  have hQ : MeasurableSet Q := eq10CycleBand_measurable hF
  have supp : ∀ᵐ p ∂volume, p ∈ Qᶜ → u p = 0 :=
    (eq10PlaneBand_iff hF (v : PhysicalL2 d)).mp v.property
  have hO : O u = 0 := by
    apply Lp.ext
    refine (LpToLpRestrictCLM_coeFn ℂ Qᶜ u).trans ?_
    have hu : ⇑u =ᵐ[volume.restrict Qᶜ] 0 := (ae_restrict_iff' hQ.compl).2 supp
    exact hu.trans (Lp.coeFn_zero ℂ 2 _).symm
  have h := physicalPlane_aperture_sq_split Q hQ u
  change ‖u‖ ^ 2 - ‖planeFrequency F v‖ ^ 2 = ‖O u‖ ^ 2 at h
  rw [hO, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hu : ‖u‖ = ‖v‖ := (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).norm_map _
  rw [← hu]
  linarith only [h]

private def planeWindowKernel (d : ℕ) : C182TriadOp.Kernel (PhysicalSpace d) (PhysicalSpace d)
  where
  amp p x := Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I)
  continuous := by
    change Continuous (fun q : PhysicalSpace d × PhysicalSpace d =>
      Complex.exp (↑(2 * Real.pi * inner ℝ q.1 q.2) * Complex.I))
    fun_prop
  cap := 1
  cap_nonneg := zero_le_one
  norm_le p x := (Complex.norm_exp_ofReal_mul_I _).le

private theorem planeInside_kernel {d : ℕ} {F : Set (PhysicalSpace d)} (hF : MeasurableSet F)
    (H : Set (PhysicalSpace d)) [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict H)] (v : eq10PlaneBand F) :
    eq10PlaneInside F H v =
      (planeWindowKernel d).operator (volume.restrict (eq10CycleBand F)) (volume.restrict H)
        (planeFrequency F v) := by
  let Q := eq10CycleBand F
  let f := Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ (v : PhysicalL2 d)
  let K := planeWindowKernel d
  have hQ : MeasurableSet Q := eq10CycleBand_measurable hF
  have hz : ∀ᵐ p ∂volume, p ∉ Q → f p = 0 :=
    (eq10PlaneBand_iff hF (v : PhysicalL2 d)).mp v.property
  have pf : ⇑(planeFrequency F v) =ᵐ[volume.restrict Q] f :=
    LpToLpRestrictCLM_coeFn ℂ Q f
  have hi : Integrable (f : PhysicalSpace d → ℂ) := by
    have hcut : Q.indicator (⇑f) =ᵐ[volume] (f : PhysicalSpace d → ℂ) := by
      filter_upwards [hz] with p hp
      by_cases hs : p ∈ Q
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs, hp hs]
    exact ((integrable_indicator_iff hQ).2
      (((Lp.memLp f).restrict Q).integrable (by norm_num))).congr hcut
  have hLp : (Lp.memLp f).toLp (⇑f) = f := Lp.ext (Lp.memLp f).coeFn_toLp
  have rep := C182Rank.unitary_eq_classical_inverse_ae hi (Lp.memLp f)
  have hinv : (𝓕⁻ f : PhysicalL2 d) = (v : PhysicalL2 d) :=
    (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).symm_apply_apply (v : PhysicalL2 d)
  rw [hLp, hinv] at rep
  have point (x : PhysicalSpace d) : (𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) x =
      K.form (planeFrequency F v) x := by
    rw [Real.fourierInv_eq', C182TriadOp.Kernel.form]
    change (∫ p, K.amp p x * f p) = ∫ p in Q, K.amp p x * planeFrequency F v p
    calc
      _ = ∫ p, Q.indicator (fun t => K.amp t x * f t) p := by
        apply integral_congr_ae
        filter_upwards [hz] with p hp
        by_cases h : p ∈ Q
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h, hp h, mul_zero]
      _ = ∫ p in Q, K.amp p x * f p := integral_indicator hQ
      _ = _ := integral_congr_ae (pf.mono (fun p hp => congrArg (K.amp p x * ·) hp.symm))
  apply Lp.ext
  have hp : ⇑(v : PhysicalL2 d) =ᵐ[volume.restrict H] K.form (planeFrequency F v) :=
    ae_restrict_of_ae (rep.trans (Eventually.of_forall point))
  exact (LpToLpRestrictCLM_coeFn ℂ H (v : PhysicalL2 d)).trans
    (hp.trans (K.operator_rep (ν := volume.restrict H) (planeFrequency F v)).symm)

/-- Cycle-frequency volume includes the physical dilation factor in every dimension. -/
theorem eq10CycleBand_volume {d : ℕ} (F : Set (PhysicalSpace d)) :
    volume.real (eq10CycleBand F) = volume.real F / (2 * Real.pi) ^ d := by
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [eq10CycleBand_eq_smul, MeasureTheory.measureReal_def,
    Measure.addHaar_smul_of_nonneg _ (inv_nonneg.mpr hπ.le), ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin, inv_pow,
    div_eq_mul_inv,
    mul_comm]
  rfl

/-- Printed plane budget from the exact aperture and actual unitary band coordinates.
This uses the retained Fourier-kernel Bessel estimate, not a supplied trace. -/
theorem eq10PlaneInside_traceBudget {d : ℕ} {F H : Set (PhysicalSpace d)}
    (hF : MeasurableSet F) (fF : volume (eq10CycleBand F) ≠ ⊤) (fH : volume H ≠ ⊤)
    {I : Type*} (v : I → eq10PlaneBand F) (hv : Orthonormal ℂ v) (s : Finset I) :
    (∑ i ∈ s, ‖eq10PlaneInside F H (v i)‖ ^ 2) ≤
      volume.real H * volume.real F / (2 * Real.pi) ^ d := by
  let Q := eq10CycleBand F
  let K := planeWindowKernel d
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr fF
  let : IsFiniteMeasure (volume.restrict H) := isFiniteMeasure_restrict.mpr fH
  let W : eq10PlaneBand F →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Q) :=
    ⟨(planeFrequency F).toLinearMap, planeFrequency_norm hF⟩
  have hB := K.finite_HS_energy (μ := volume.restrict Q) (ν := volume.restrict H)
    (fun i => W (v i)) (hv.comp_linearIsometry W) s
  change (∑ i ∈ s, ‖K.operator (volume.restrict Q) (volume.restrict H)
      (planeFrequency F (v i))‖ ^ 2) ≤ _ at hB
  have hEq : (∑ i ∈ s, ‖eq10PlaneInside F H (v i)‖ ^ 2) =
      ∑ i ∈ s, ‖K.operator (volume.restrict Q) (volume.restrict H) (planeFrequency F (v i))‖ ^ 2
        := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun w : Lp ℂ 2 (volume.restrict H) => ‖w‖ ^ 2) (planeInside_kernel hF H (v i))
  rw [hEq]
  apply hB.trans_eq
  have one (p x : PhysicalSpace d) : ‖K.amp p x‖ ^ 2 = 1 := by
    change ‖Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I)‖ ^ 2 = 1
    rw [Complex.norm_exp_ofReal_mul_I, one_pow]
  simp_rw [one]
  simp only [integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
    Measure.restrict_apply_univ,
    mul_one]
  change volume.real H * volume.real Q = _
  rw [eq10CycleBand_volume, mul_div_assoc]
  rfl


open scoped C181Broader.UnitCircleHaar

private def torusCharacter {d : ℕ} (h : ℝ) (k : Fin d → ℤ) (x : PhysicalSpace d) : ℂ :=
  UnitAddTorus.mFourier k (fun i => ((h * x.ofLp i : ℝ) : UnitAddCircle))

private theorem torusCharacter_norm {d : ℕ} (h : ℝ) (k : Fin d → ℤ) (x : PhysicalSpace d) :
    ‖torusCharacter h k x‖ = 1 := by
  simp only [torusCharacter, UnitAddTorus.mFourier, AddCircle.fourier_apply, ContinuousMap.coe_mk,
      norm_prod,
    Circle.norm_coe, Finset.prod_const_one]

/-- Exact physical aperture representative for a finite Haar-band vector. -/
theorem eq10TorusInside_readback {d : ℕ} {h : ℝ} (hh : 0 < h)
    (K : Finset (Fin d → ℤ)) (H : Set (PhysicalSpace d))
    (inside : H ⊆ centralSpatialCell hh) (v : eq10TorusBand K) :
    ⇑(eq10TorusInside hh K H inside v) =ᵐ[volume.restrict H]
      forwardTorusPolynomial h K (physicalForwardCoefficients h (UnitAddTorus.mFourierCoeff (v :
        UnitCellL2 d))) := by
  let b := UnitAddTorus.mFourierCoeff (v : UnitCellL2 d)
  have rep := torusForward_readback hh H inside K b
  have hv : forwardTorusSource K b = (v : UnitCellL2 d) := eq10TorusBand_source v
  rw [hv] at rep
  exact rep

private def torusEvaluation {d : ℕ} (h : ℝ) (K : Finset (Fin d → ℤ)) (x : PhysicalSpace d) :
    UnitCellL2 d :=
  ∑ k ∈ K, (star (torusCharacter h k x)) • UnitAddTorus.mFourierBasis k

private theorem torusEvaluation_norm {d : ℕ} (h : ℝ) (K : Finset (Fin d → ℤ)) (x : PhysicalSpace
  d) :
    ‖torusEvaluation h K x‖ ^ 2 = (K.card : ℝ) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  unfold torusEvaluation
  rw [UnitAddTorus.mFourierBasis.orthonormal.inner_sum]
  have he (k : Fin d → ℤ) : conj (star (torusCharacter h k x)) * star (torusCharacter h k x) = 1
    := by
    change star (star (torusCharacter h k x)) * star (torusCharacter h k x) = 1
    rw [star_star]
    change torusCharacter h k x * conj (torusCharacter h k x) = 1
    rw [Complex.mul_conj', torusCharacter_norm]
    norm_num
  simp_rw [he]
  simp

private theorem torusEvaluation_apply {d : ℕ} (h : ℝ) (K : Finset (Fin d → ℤ)) (x : PhysicalSpace
  d)
    (v : UnitCellL2 d) :
    forwardTorusPolynomial h K (physicalForwardCoefficients h (UnitAddTorus.mFourierCoeff v)) x =
      (Real.sqrt (h ^ d) : ℂ) * inner ℂ (torusEvaluation h K x) v := by
  unfold forwardTorusPolynomial torusEvaluation
  rw [sum_inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_left, ← HilbertBasis.repr_apply_apply, UnitAddTorus.mFourierBasis_repr]
  change (↑(Real.sqrt (h ^ d)) * UnitAddTorus.mFourierCoeff v k) * torusCharacter h k x =
    ↑(Real.sqrt (h ^ d)) * (star (star (torusCharacter h k x)) * UnitAddTorus.mFourierCoeff v k)
  rw [star_star]
  ring

/-- The exact printed finite torus trace budget `|H| #K / L^d`, on the same
physical Haar aperture restriction used by both leakage maps. -/
theorem eq10TorusInside_traceBudget {d : ℕ} {L : ℝ} (hL : 0 < L)
    (K : Finset (Fin d → ℤ)) (H : Set (PhysicalSpace d)) (hH : volume H ≠ ⊤)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    {I : Type*} (v : I → eq10TorusBand K) (hv : Orthonormal ℂ v) (s : Finset I) :
    (∑ i ∈ s, ‖eq10TorusInside (inv_pos.mpr hL) K H inside (v i)‖ ^ 2) ≤
      volume.real H * (K.card : ℝ) / L ^ d := by
  let h := L⁻¹
  let hh := inv_pos.mpr hL
  let ν : Measure (PhysicalSpace d) := volume.restrict H
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hH
  let j := eq10TorusInside hh K H inside
  let b (i : I) := UnitAddTorus.mFourierCoeff (v i : UnitCellL2 d)
  let p (i : I) := forwardTorusPolynomial h K (physicalForwardCoefficients h (b i))
  have hi (i : I) : Integrable (fun x => ‖p i x‖ ^ 2) ν :=
    ((Lp.memLp (j (v i))).integrable_norm_pow (p := 2) (by decide)).congr
      ((eq10TorusInside_readback hh K H inside (v i)).mono
        (fun x hx => congrArg (fun a : ℂ => ‖a‖ ^ 2) hx))
  have bound (x : PhysicalSpace d) : ∑ i ∈ s, ‖p i x‖ ^ 2 ≤ h ^ d * (K.card : ℝ) := by
    have ht : ∑ i ∈ s, ‖inner ℂ (torusEvaluation h K x) (v i : UnitCellL2 d)‖ ^ 2 ≤ (K.card : ℝ)
      := by
      have hs := (hv.comp_linearIsometry (eq10TorusBand K).subtypeₗᵢ).sum_inner_products_le
        (s := s) (torusEvaluation h K x)
      rw [torusEvaluation_norm] at hs
      simpa only [Function.comp_apply, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply,
        norm_inner_symm (𝕜 := ℂ) (torusEvaluation h K x)] using hs
    have hpow : ‖(Real.sqrt (h ^ d) : ℂ)‖ ^ 2 = h ^ d := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by
        positivity)]
    simp only [p, b, torusEvaluation_apply, norm_mul, mul_pow, hpow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  calc
    _ = ∫ x, ∑ i ∈ s, ‖p i x‖ ^ 2 ∂ν := by
      rw [integral_finsetSum s (fun i _ => hi i)]
      apply Finset.sum_congr rfl
      intro i _
      exact C182TriadOp.normSq_of_rep _ (eq10TorusInside_readback hh K H inside (v i))
    _ ≤ ∫ _, h ^ d * (K.card : ℝ) ∂ν :=
      integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _) bound
    _ = _ := by
      rw [integral_const, smul_eq_mul]
      change (volume.restrict H).real univ * (h ^ d * (K.card : ℝ)) = _
      rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
      dsimp only [h]
      rw [inv_pow, div_eq_mul_inv]
      ring


/-- A strictly positive fixed-radius plane deficiency from the retained physical floor,
rather than a uniform-in-R gap or an assumption on the spectrum. -/
theorem eq10PlaneInside_norm_lt_one {d : ℕ} (hd : 0 < d)
    {F H : Set (PhysicalSpace d)} (hF : MeasurableSet F) (hH : MeasurableSet H)
    {M A R : ℝ} (hM : 1 ≤ M) (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hFreq : ∀ p ∈ eq10CycleBand F, ‖p‖ ≤ M)
    (hSp : ∀ x ∈ H, ‖x‖ ≤ A * R) : ‖eq10PlaneInside F H‖ < 1 := by
  let e := Real.exp (-(C182LargeR.shiftRate M A) * R)
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (C182LargeR.shiftRate_pos hM hA).le)
      (zero_le_one.trans hR))
  have cap (v : eq10PlaneBand F) :
      ‖eq10PlaneInside F H v‖ ^ 2 ≤ (1 - e) * ‖v‖ ^ 2 := by
    let f := (v : PhysicalL2 d)
    have hSupport : ∀ᵐ p ∂volume, p ∉ eq10CycleBand F →
      (𝓕 f : PhysicalL2 d) p = 0 := (eq10PlaneBand_iff hF f).mp v.property
    have hf := C182LargeR.finite_shift_exponential_floor hd hM hA hR hFreq hSp hH f hSupport
    have same : C182TriadOp.restrictL2 volume Hᶜ f =
      LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Hᶜ f := by
      apply Lp.ext
      exact (C182TriadOp.restrictL2_rep _ _ _).trans (LpToLpRestrictCLM_coeFn ℂ Hᶜ f).symm
    rw [same, ← physicalPlane_aperture_sq_split H hH f] at hf
    change e * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖eq10PlaneInside F H v‖ ^ 2 at hf
    linarith only [hf]
  have hs : 0 ≤ 1 - e := sub_nonneg.mpr he1
  have hnorm : ‖eq10PlaneInside F H‖ ≤ Real.sqrt (1 - e) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hs]
    exact cap v
  have ht : Real.sqrt (1 - e) < 1 := (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp (by
    rw [Real.sq_sqrt hs, one_pow]; linarith only [he])
  exact hnorm.trans_lt ht

/-- A compact fixed body at any radius at least one has a strict plane-aperture gap. -/
theorem eq10PlaneInside_norm_lt_one_of_compact {d : ℕ} (hd : 0 < d)
    {A F : Set (PhysicalSpace d)} (hA : IsCompact A) (hF : IsCompact F)
    {R : ℝ} (hR : 1 ≤ R) : ‖eq10PlaneInside F (R • A)‖ < 1 := by
  obtain ⟨M, L, hM, hL, hFreq, hSp⟩ := eq10_compact_body_norm_bounds hA hF
  refine eq10PlaneInside_norm_lt_one hd hF.measurableSet (hA.smul R).measurableSet hM
    (zero_le_one.trans hL) hR hFreq ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hR), mul_comm L]
  exact mul_le_mul_of_nonneg_left (hSp x hx) (zero_le_one.trans hR)

private theorem eq10TorusBand_finite {d : ℕ} (K : Finset (Fin d → ℤ)) :
    Module.Finite ℂ (eq10TorusBand K) := by
  classical
  let B : Finset (UnitCellL2 d) := K.image UnitAddTorus.mFourierBasis
  let V := Submodule.span ℂ (B : Set (UnitCellL2 d))
  have hV : eq10TorusBand K ≤ V := by
    intro g hg
    let b := UnitAddTorus.mFourierCoeff g
    have hg' : forwardTorusSource K b = g := eq10TorusBand_source (⟨g, hg⟩ : eq10TorusBand K)
    rw [← hg', forwardTorusSource]
    exact V.sum_mem (fun k hk => V.smul_mem _ (Submodule.subset_span (Finset.mem_image.mpr
      ⟨k, hk, rfl⟩)))
  let : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ B.finite_toSet
  exact Module.Finite.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)

private theorem torusCharacter_analytic {d : ℕ} (h : ℝ) (k : Fin d → ℤ) :
    AnalyticOnNhd ℝ (torusCharacter h k) Set.univ := by
  have expEq (x : PhysicalSpace d) : torusCharacter h k x =
      Complex.exp (↑(2 * Real.pi * inner ℝ (forwardCycleMode h k) x) * Complex.I) := by
    symm
    simp only [torusCharacter, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
        AddCircle.fourier_coe_apply,
      PiLp.inner_apply, Real.inner_apply, forwardCycleMode, ← Complex.exp_sum]
    congr 1
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  intro x _
  rw [show torusCharacter h k = (fun y =>
    Complex.exp (↑(2 * Real.pi * inner ℝ (forwardCycleMode h k) y) * Complex.I)) from funext expEq]
  have lin : AnalyticAt ℝ (fun y : PhysicalSpace d => 2 * Real.pi * inner ℝ (forwardCycleMode h
    k) y) x :=
    analyticAt_const.mul ((innerSL ℝ (forwardCycleMode h k)).analyticAt x)
  have comp : AnalyticAt ℝ (fun y : PhysicalSpace d =>
      (↑(2 * Real.pi * inner ℝ (forwardCycleMode h k) y) : ℂ) * Complex.I) x :=
    ((Complex.ofRealCLM.analyticAt _).comp lin).mul analyticAt_const
  have he : AnalyticAt ℝ Complex.exp
    ((↑(2 * Real.pi * inner ℝ (forwardCycleMode h k) x) : ℂ) * Complex.I) :=
    analyticAt_cexp.restrictScalars
  exact AnalyticAt.comp (f := fun y : PhysicalSpace d =>
    (↑(2 * Real.pi * inner ℝ (forwardCycleMode h k) y) : ℂ) * Complex.I) he comp

private theorem torusOpenExterior {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (H : Set (PhysicalSpace d)) (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8) :
    ∃ U : Set (PhysicalSpace d), IsOpen U ∧ U.Nonempty ∧
      U ⊆ centralSpatialCell (inv_pos.mpr hL) \ H := by
  let i₀ : Fin d := ⟨0, hd⟩
  let x₀ : PhysicalSpace d := EuclideanSpace.single i₀ (L / 3)
  let U := Metric.ball x₀ (L / 16)
  refine ⟨U, Metric.isOpen_ball, ⟨x₀, Metric.mem_ball_self (by positivity)⟩, ?_⟩
  intro x hx
  have hNear : ‖x - x₀‖ < L / 16 := by simpa only [U, Metric.mem_ball, dist_eq_norm] using hx
  have hCoord i : |x.ofLp i - x₀.ofLp i| < L / 16 := by
    exact (PiLp.norm_apply_le (x-x₀) i).trans_lt hNear
  have h₀ : ‖x₀‖ = L / 3 := by
    change ‖PiLp.single (β := fun _ : Fin d => ℝ) 2 i₀ (L / 3)‖ = _
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  constructor
  · apply (centralSpatialCell_inv_iff hL x).2
    intro i
    have hci : |x₀.ofLp i| ≤ L / 3 := by
      simpa only [Real.norm_eq_abs, h₀] using PiLp.norm_apply_le x₀ i
    have hx' := (abs_lt.mp (hCoord i))
    have hci' := abs_le.mp hci
    exact ⟨by linarith only [hL, hx'.1, hci'.1], by linarith only [hL, hx'.2, hci'.2]⟩
  · intro hxH
    have hs := (abs_le.mp (hSmall x hxH i₀)).2
    have hp := (abs_lt.mp (hCoord i₀)).1
    have hc : x₀.ofLp i₀ = L / 3 := by simp [x₀, EuclideanSpace.single]
    linarith only [hL, hp, hs, hc]

--
/-- Positivity of the hard torus determinant: if a finite trigonometric component
lost no mass outside the physical aperture, its exact analytic representative
would vanish on an open subcell and hence would be zero. -/
private theorem torusInside_vector_strict {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (K : Finset (Fin d → ℤ))
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL))
    (v : eq10TorusBand K) (hv : v ≠ 0) :
    ‖eq10TorusInside (inv_pos.mpr hL) K H inside v‖ < ‖v‖ := by
  let hh : 0 < L⁻¹ := inv_pos.mpr hL
  let J : Set (PhysicalSpace d) := centralSpatialCell (d := d) hh
  let u : Lp ℂ 2 (volume.restrict H) := eq10TorusInside hh K H inside v
  let w : Lp ℂ 2 (volume.restrict J) := eq10TorusInside hh K J Subset.rfl v
  let b : (Fin d → ℤ) → ℂ :=
    physicalForwardCoefficients L⁻¹ (UnitAddTorus.mFourierCoeff (v : UnitCellL2 d))
  let P : PhysicalSpace d → ℂ := forwardTorusPolynomial L⁻¹ K b
  let e : PhysicalSpace d → ℝ := fun x => ‖P x‖ ^ 2
  have hu : ⇑u =ᵐ[volume.restrict H] P := eq10TorusInside_readback hh K H inside v
  have hw : ⇑w =ᵐ[volume.restrict J] P := eq10TorusInside_readback hh K J Subset.rfl v
  have hn : ‖w‖ = ‖v‖ := by
    change ‖scaledApertureRestriction hh J Subset.rfl (v : UnitCellL2 d)‖ = ‖(v : UnitCellL2 d)‖
    exact scaledApertureRestriction_central_norm hh (v : UnitCellL2 d)
  have hi : Integrable e (volume.restrict J) :=
    ((Lp.memLp w).integrable_norm_pow (p := 2) (by decide)).congr
      (hw.mono (fun x hx => congrArg (fun a : ℂ => ‖a‖ ^ 2) hx))
  have split : (∫ x in H, e x) + (∫ x in J \ H, e x) = ∫ x in J, e x := by
    have hs := integral_add_compl hH hi
    rw [Measure.restrict_restrict hH, Measure.restrict_restrict hH.compl,
      inter_eq_self_of_subset_left inside, inter_comm Hᶜ J] at hs
    exact hs
  have heU : ‖u‖ ^ 2 = ∫ x in H, e x := C182TriadOp.normSq_of_rep u hu
  have heW : ‖w‖ ^ 2 = ∫ x in J, e x := C182TriadOp.normSq_of_rep w hw
  have hPos : 0 ≤ ∫ x in J \ H, e x := integral_nonneg (fun _ => sq_nonneg _)
  by_contra hc
  have hnle : ‖v‖ ≤ ‖u‖ := le_of_not_gt hc
  have sq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hnle 2
  have hsqn : ‖w‖ ^ 2 = ‖v‖ ^ 2 := congrArg (fun t : ℝ => t ^ 2) hn
  have hZero : (∫ x in J \ H, e x) = 0 := by linarith only [split, heU, heW, hPos, sq, hsqn]
  have hs : J \ H ⊆ J := Set.sdiff_subset
  have hi' : Integrable e (volume.restrict (J \ H)) :=
    hi.mono_measure (Measure.restrict_mono_set volume hs)
  have hnon : 0 ≤ᵐ[volume.restrict (J \ H)] e := Eventually.of_forall fun _ => sq_nonneg _
  have heAe : e =ᵐ[volume.restrict (J \ H)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnon hi').mp hZero
  have hP : P =ᵐ[volume.restrict (J \ H)] 0 := by
    filter_upwards [heAe] with x hx
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
  obtain ⟨O, hO, ⟨y, hy⟩, hExt⟩ := torusOpenExterior hd hL H hSmall
  have hpa : AnalyticOnNhd ℝ P univ := by
    intro z hz
    have all (B : Finset (Fin d → ℤ)) :
        AnalyticAt ℝ (fun x => ∑ k ∈ B, b k * torusCharacter L⁻¹ k x) z := by
      classical
      induction B using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (analyticAt_const : AnalyticAt ℝ (fun _ =>
        (0 : ℂ)) z)
      | insert a B ha hB =>
        simp only [Finset.sum_insert ha]
        exact (analyticAt_const.mul (torusCharacter_analytic L⁻¹ a z hz)).add hB
    exact all K
  have hcont : ContinuousOn P O := hpa.continuousOn.mono (subset_univ O)
  have hPopen : EqOn P 0 O := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset hExt hP) hO hcont continuous_const.continuousOn
  have hPE : P =ᶠ[𝓝 y] 0 := Filter.eventually_of_mem (hO.mem_nhds hy) hPopen
  have heAll : EqOn P 0 univ := hpa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ y) hPE
  have hall : P =ᵐ[volume.restrict J] 0 := Eventually.of_forall fun x => heAll (mem_univ x)
  have hw0 : w = 0 := by
    apply Lp.ext
    exact hw.trans (hall.trans (Lp.coeFn_zero ℂ 2 _).symm)
  apply hv
  apply norm_eq_zero.mp
  rw [← hn, hw0, norm_zero]

/-- The actual finite Haar aperture operator has norm strictly below one.
Compactness is only used on this finite band unit sphere. -/
theorem eq10TorusInside_norm_lt_one {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (K : Finset (Fin d → ℤ))
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H)
    (hSmall : ∀ x ∈ H, ∀ i, |x.ofLp i| ≤ L / 8)
    (inside : H ⊆ centralSpatialCell (inv_pos.mpr hL)) :
    ‖eq10TorusInside (inv_pos.mpr hL) K H inside‖ < 1 := by
  classical
  let X := eq10TorusBand K
  let G := eq10TorusInside (inv_pos.mpr hL) K H inside
  let : Module.Finite ℂ X := eq10TorusBand_finite K
  let : ProperSpace X := FiniteDimensional.proper ℂ X
  let normalize (v : X) : X := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have unit (v : X) (hv : v ≠ 0) : ‖normalize v‖ = 1 := by
    dsimp only [normalize]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  by_cases ht : ∀ v : X, v = 0
  · have hG : G = 0 := by ext v; rw [ht v]; simp
    change ‖G‖ < 1
    rw [hG, ContinuousLinearMap.opNorm_zero]
    exact zero_lt_one
  push Not at ht
  obtain ⟨v, hv⟩ := ht
  have hm : (Metric.sphere (0 : X) 1).Nonempty := ⟨normalize v, by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using unit v hv⟩
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (0 : X) 1).exists_isMaxOn
    hm (continuous_norm.comp G.continuous).continuousOn
  have nw : ‖w‖ = 1 := by simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hw
  have hw0 : w ≠ 0 := fun e => by rw [e, norm_zero] at nw; exact zero_ne_one nw
  have hg (z : X) : ‖G z‖ ≤ ‖G w‖ * ‖z‖ := by
    by_cases hz : z = 0
    · simp [hz]
    have hmem : normalize z ∈ Metric.sphere (0 : X) 1 := by
      simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using unit z hz
    have htop : ‖G (normalize z)‖ ≤ ‖G w‖ := hmax hmem
    dsimp only [normalize] at htop
    rw [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at htop
    apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mp
    simpa only [div_eq_mul_inv, mul_comm] using htop
  have hl := G.opNorm_le_bound (norm_nonneg _) hg
  have hs := torusInside_vector_strict hd hL K H hH hSmall inside w hw0
  exact hl.trans_lt (nw ▸ hs)

end C181Broader
