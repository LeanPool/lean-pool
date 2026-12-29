/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Convolution
import LeanPool.C182DirectionalRank.C182Rank.TransverseSinc
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Forward Sinc Spectrum -/

public section
noncomputable section

open scoped ENNReal FourierTransform Convolution Pointwise
open MeasureTheory Set Function

namespace C181Broader

/-- The ordinary density of the sum of n+1 uniform cycle-frequency boxes.
Index zero is a single box; the actual printed window uses n+1 even. -/
def sincPowerSpectrum (a : ℝ) : ℕ → ℝ → ℂ
  | 0 => C182Rank.sincBox a
  | n + 1 => sincPowerSpectrum a n ⋆[ContinuousLinearMap.mul ℂ ℂ] C182Rank.sincBox a

theorem sincPowerSpectrum_integrable (a : ℝ) (n : ℕ) :
    Integrable (sincPowerSpectrum a n) := by
  induction n with
  | zero => exact C182Rank.sincBox_L1 a
  | succ n hn =>
    exact hn.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (C182Rank.sincBox_L1 a)

private theorem sincBox_support (a : ℝ) :
    support (C182Rank.sincBox a) ⊆ Icc (-a) a := by
  intro x hx
  by_contra h
  exact hx (C182Rank.sincBox_zeros a x h)

theorem sincPowerSpectrum_support (a : ℝ) (n : ℕ) :
    support (sincPowerSpectrum a n) ⊆ Icc (-(n + 1 : ℝ) * a) ((n + 1 : ℝ) * a) := by
  induction n with
  | zero =>
    simpa [sincPowerSpectrum] using sincBox_support a
  | succ n hn =>
    intro x hx
    change x ∈ support (sincPowerSpectrum a n ⋆[ContinuousLinearMap.mul ℂ ℂ] C182Rank.sincBox a)
      at hx
    obtain ⟨u, hu, v, hv, rfl⟩ :=
      MeasureTheory.support_convolution_subset (ContinuousLinearMap.mul ℂ ℂ) hx
    have hu' := hn hu
    have hv' := sincBox_support a hv
    simp only [mem_Icc, Nat.cast_succ] at hu' hv' ⊢
    exact ⟨by linarith only [hu'.1, hv'.1], by linarith only [hu'.2, hv'.2]⟩

theorem sincPowerSpectrum_memLp (a : ℝ) (n : ℕ) :
    MemLp (sincPowerSpectrum a n) 2 := by
  induction n with
  | zero => exact C182Rank.sincBox_L2 a
  | succ n hn =>
    let f := sincPowerSpectrum a n
    let g := C182Rank.sincBox a
    let m : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
    let H := Icc (-((n + 1 : ℕ) + 1 : ℝ) * a) (((n + 1 : ℕ) + 1 : ℝ) * a)
    let C := ‖m‖ₑ * eLpNorm f 2 volume * eLpNorm g 2 volume
    have hg := C182Rank.sincBox_L2 a
    have hC : C ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) hn.eLpNorm_ne_top) hg.eLpNorm_ne_top
    have bound (x : ℝ) : ‖(f ⋆[m] g) x‖ ≤ C.toReal := by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hC
        (MeasureTheory.eNorm_convolution_le (p := 2) (q := 2) m
          hn.aestronglyMeasurable hg.aestronglyMeasurable x)
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict H) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have hb : MemLp (f ⋆[m] g) 2 ((volume : Measure ℝ).restrict H) :=
      MemLp.of_bound (hn.aestronglyMeasurable.convolution m hg.aestronglyMeasurable).restrict
        C.toReal (Filter.Eventually.of_forall bound)
    have hEq : H.indicator (f ⋆[m] g) = f ⋆[m] g := by
      funext x
      by_cases hx : x ∈ H
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        by_contra h
        exact hx (sincPowerSpectrum_support a (n + 1) (fun hzero => h hzero.symm))
    change MemLp (f ⋆[m] g) 2 volume
    rw [← hEq]
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hb

theorem sincPowerSpectrum_inverse {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    (𝓕⁻ (sincPowerSpectrum a n) : ℝ → ℂ) x = (Real.sinc (2 * Real.pi * a * x) : ℂ) ^ (n + 1) := by
  induction n with
  | zero =>
    simpa [sincPowerSpectrum, C182Rank.sincWindow] using C182Rank.sincBox_inverse ha x
  | succ n hn =>
    change (𝓕⁻ (sincPowerSpectrum a n ⋆[ContinuousLinearMap.mul ℂ ℂ] C182Rank.sincBox a) : ℝ → ℂ)
      x = _
    rw [Real.fourierInv_eq_fourier_neg,
      Real.fourier_mul_convolution_eq (sincPowerSpectrum_integrable a n) (C182Rank.sincBox_L1 a),
      ← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg,
      hn, C182Rank.sincBox_inverse ha, C182Rank.sincWindow]
    rfl

/-- Compact actual L² spectrum of the sinc-power factor in the printed window. -/
theorem sincPower_unitary_synthesis {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ⇑((Lp.fourierTransformₗᵢ ℝ ℂ).symm
        ((sincPowerSpectrum_memLp a n).toLp (sincPowerSpectrum a n))) =ᵐ[volume]
      fun x => (Real.sinc (2 * Real.pi * a * x) : ℂ) ^ (n + 1) := by
  refine Filter.EventuallyEq.trans (C182Rank.unitary_eq_classical_inverse_ae
    (sincPowerSpectrum_integrable a n) (sincPowerSpectrum_memLp a n)) ?_
  exact Filter.Eventually.of_forall (sincPowerSpectrum_inverse ha n)

-- Base: src/C181Broader/ForwardSincSpectrum.lean.
-- SHA-256 1aa32fd12c540e1fb2f07285272321c02127566e575d820f88eb07e21adb3f13.
-- Insert before the terminal end C181Broader, with the following imports added to the header:
--   import Mathlib.MeasureTheory.Integral.Pi
--   import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
--   import Mathlib.Tactic.Ring

/-- Euclidean space carrying the Fourier integral in the forward transfer. -/
abbrev ForwardSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def sincTensorSpectrum {d : ℕ} (a : ℝ) (n : ℕ) (p : ForwardSpace d) : ℂ :=
  ∏ i, sincPowerSpectrum a n (p.ofLp i)

private def sincTensorKernel {d : ℕ} (a : ℝ) (n : ℕ) (x : ForwardSpace d) : ℂ :=
  ∏ i, (Real.sinc (2 * Real.pi * a * x.ofLp i) : ℂ) ^ (n + 1)

private theorem sincTensor_integrable {d : ℕ} (a : ℝ) (n : ℕ) :
    Integrable (sincTensorSpectrum (d := d) a n) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have h : Integrable (fun p : Fin d → ℝ => ∏ i, sincPowerSpectrum a n (p i))
      (volume : Measure (Fin d → ℝ)) :=
    Integrable.fintype_prod (fun _ => sincPowerSpectrum_integrable a n)
  exact ((PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb e.measurableEmbedding).mpr h

private theorem sincTensor_memLp {d : ℕ} (a : ℝ) (n : ℕ) :
    MemLp (sincTensorSpectrum (d := d) a n) 2 := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have h₁ := sincPowerSpectrum_memLp a n
  have h₂ := (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₁
  have h : Integrable (fun p : Fin d → ℝ => ∏ i, ‖sincPowerSpectrum a n (p i)‖ ^ 2)
      (volume : Measure (Fin d → ℝ)) := Integrable.fintype_prod (fun _ => h₂)
  apply (memLp_two_iff_integrable_sq_norm (sincTensor_integrable (d := d) a
    n).aestronglyMeasurable).mpr
  simp_rw [sincTensorSpectrum, norm_prod, ← Finset.prod_pow]
  exact ((PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb e.measurableEmbedding).mpr h

private theorem sincTensor_inverse {d : ℕ} {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ForwardSpace d) :
    (𝓕⁻ (sincTensorSpectrum (d := d) a n) : ForwardSpace d → ℂ) x = sincTensorKernel a n x := by
  rw [Real.fourierInv_eq']
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let χ (i : Fin d) (t : ℝ) : ℂ :=
    Complex.exp (↑(2 * Real.pi * (t * x.ofLp i)) * Complex.I) * sincPowerSpectrum a n t
  have he (p : ForwardSpace d) :
      Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I) • sincTensorSpectrum a n p =
        ∏ i, χ i (e p i) := by
    rw [smul_eq_mul]
    simp only [χ, sincTensorSpectrum, Finset.prod_mul_distrib]
    congr 1
    rw [PiLp.inner_apply, ← Complex.exp_sum]
    congr 1
    have ec (i : Fin d) : e p i = p.ofLp i := rfl
    simp only [ec, Real.inner_apply]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [he]
  rw [(PiLp.volume_preserving_ofLp (Fin d)).integral_comp'
    (f := e) (fun p => ∏ i, χ i (p i)), integral_fintype_prod_volume_eq_prod]
  unfold sincTensorKernel
  apply Finset.prod_congr rfl
  intro i _
  have hi := sincPowerSpectrum_inverse ha n (x.ofLp i)
  rw [Real.fourierInv_eq'] at hi
  simpa only [χ, smul_eq_mul, Real.inner_apply] using hi

/-- The actual spatial box in the printed forward spread window. -/
def forwardSpatialBox {d : ℕ} (L : ℝ) : Set (ForwardSpace d) :=
  (WithLp.ofLp : ForwardSpace d → Fin d → ℝ) ⁻¹'
    univ.pi (fun _ => Icc (-(L / 4)) (L / 4))

private def boxField {d : ℕ} (L : ℝ) : ForwardSpace d → ℂ :=
  (forwardSpatialBox L).indicator (fun _ => 1)

private theorem boxField_integrable {d : ℕ} (L : ℝ) :
    Integrable (boxField (d := d) L) := by
  have hpi : MeasurableSet (univ.pi (fun _ : Fin d => Icc (-(L / 4)) (L / 4))) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hm : MeasurableSet (forwardSpatialBox (d := d) L) :=
    hpi.preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable
  have hv : volume (forwardSpatialBox (d := d) L) ≠ ⊤ := by
    rw [forwardSpatialBox, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      hpi.nullMeasurableSet, volume_pi_pi]
    exact ENNReal.prod_ne_top (fun _ _ => isCompact_Icc.measure_lt_top.ne)
  exact (integrable_indicator_iff hm).mpr (integrableOn_const hv)

private def normalizedTensorSpectrum {d : ℕ} (a : ℝ) (n : ℕ) (c : ℝ) (p : ForwardSpace d) : ℂ :=
  ((c ^ d : ℝ) : ℂ) * sincTensorSpectrum a n p

private def normalizedTensorKernel {d : ℕ} (a : ℝ) (n : ℕ) (c : ℝ) (x : ForwardSpace d) : ℂ :=
  ((c ^ d : ℝ) : ℂ) * sincTensorKernel a n x

/-- The printed box-convolved sinc window. Set a=β/(2π) and n+1=2m. The
normalizing constant c is per coordinate, so the spatial factor is c^d. -/
def forwardSincWindow {d : ℕ} (L a : ℝ) (n : ℕ) (c : ℝ) : ForwardSpace d → ℂ :=
  boxField L ⋆[ContinuousLinearMap.mul ℂ ℂ] normalizedTensorKernel a n c

/-- An explicit spectral representative for the printed window. -/
def forwardSincWindowSpectrum {d : ℕ} (L a : ℝ) (n : ℕ) (c : ℝ) (p : ForwardSpace d) : ℂ :=
  (𝓕 (boxField (d := d) L) : ForwardSpace d → ℂ) p * normalizedTensorSpectrum a n c p

private theorem normalizedTensor_inverse {d : ℕ} {a : ℝ} (ha : 0 < a)
    (n : ℕ) (c : ℝ) (x : ForwardSpace d) :
    (𝓕⁻ (normalizedTensorSpectrum a n c) : ForwardSpace d → ℂ) x =
      normalizedTensorKernel a n c x := by
  rw [normalizedTensorKernel, ← sincTensor_inverse ha n]
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [normalizedTensorSpectrum]
  simp only [smul_eq_mul]
  ring

theorem forwardSincWindowSpectrum_support {d : ℕ} (L a : ℝ) (n : ℕ) (c : ℝ) :
    support (forwardSincWindowSpectrum (d := d) L a n c) ⊆
      {p | ∀ i, p.ofLp i ∈ Icc (-(n + 1 : ℝ) * a) ((n + 1 : ℝ) * a)} := by
  intro p hp i
  by_contra hn
  have hz : sincPowerSpectrum a n (p.ofLp i) = 0 := by
    by_contra h
    exact hn (sincPowerSpectrum_support a n h)
  have hprod : (∏ j : Fin d, sincPowerSpectrum a n (p.ofLp j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  exact hp (by simp only [forwardSincWindowSpectrum, normalizedTensorSpectrum, sincTensorSpectrum,
    hprod, mul_zero])

private theorem normalizedTensor_integrable {d : ℕ} (a : ℝ) (n : ℕ) (c : ℝ) :
    Integrable (normalizedTensorSpectrum (d := d) a n c) :=
  (sincTensor_integrable a n).const_mul _

private theorem normalizedTensor_memLp {d : ℕ} (a : ℝ) (n : ℕ) (c : ℝ) :
    MemLp (normalizedTensorSpectrum (d := d) a n c) 2 :=
  (sincTensor_memLp a n).const_smul (↑(c ^ d) : ℂ)

private theorem boxFourier_continuous {d : ℕ} (L : ℝ) :
    Continuous (𝓕 (boxField (d := d) L) : ForwardSpace d → ℂ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (boxField_integrable L)

theorem forwardSincWindowSpectrum_integrable {d : ℕ} (L a : ℝ) (n : ℕ) (c : ℝ) :
    Integrable (forwardSincWindowSpectrum (d := d) L a n c) := by
  let C := ∫ p : ForwardSpace d, ‖boxField L p‖
  have hg := normalizedTensor_integrable (d := d) a n c
  apply ((hg.norm.const_mul C)).mono'
  · unfold forwardSincWindowSpectrum
    exact (boxFourier_continuous L).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards with p
    rw [forwardSincWindowSpectrum, norm_mul]
    exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)

theorem forwardSincWindowSpectrum_memLp {d : ℕ} (L a : ℝ) (n : ℕ) (c : ℝ) :
    MemLp (forwardSincWindowSpectrum (d := d) L a n c) 2 := by
  let C := ∫ p : ForwardSpace d, ‖boxField L p‖
  have hg := normalizedTensor_memLp (d := d) a n c
  apply hg.of_le_mul (c := C)
  · unfold forwardSincWindowSpectrum
    exact (boxFourier_continuous L).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards with p
    rw [forwardSincWindowSpectrum, norm_mul]
    exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)

theorem forwardSincWindowSpectrum_inverse {d : ℕ} (L : ℝ) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (c : ℝ) (x : ForwardSpace d) :
    (𝓕⁻ (forwardSincWindowSpectrum (d := d) L a n c) : ForwardSpace d → ℂ) x =
      forwardSincWindow L a n c x := by
  let f : ForwardSpace d → ℂ := boxField L
  let g : ForwardSpace d → ℂ := normalizedTensorSpectrum a n c
  let phase (p : ForwardSpace d) : ℂ := Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I)
  let gₓ := fun p => phase p * g p
  have hg := normalizedTensor_integrable (d := d) a n c
  have hc : Continuous phase := by unfold phase; fun_prop
  have hgₓ : Integrable gₓ := by
    apply hg.mono (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards with p
    change ‖phase p * g p‖ ≤ ‖g p‖
    rw [norm_mul, show ‖phase p‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  have flip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ (ForwardSpace d))
    Real.continuous_fourierChar continuous_inner (boxField_integrable (d := d) L) hgₓ
  have phaseShift (t : ForwardSpace d) :
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (ForwardSpace d)).flip gₓ t =
        (𝓕⁻ g : ForwardSpace d → ℂ) (x - t) := by
    rw [Real.vector_fourierIntegral_eq_integral_exp_smul, Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with p
    simp only [LinearMap.flip_apply, innerₗ_apply_apply, gₓ, phase, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add, inner_sub_right, real_inner_comm t p]
    congr 2
    push_cast
    ring
  rw [Real.fourierInv_eq', forwardSincWindow, MeasureTheory.convolution_def]
  calc
    _ = ∫ p, (𝓕 f : ForwardSpace d → ℂ) p * gₓ p := by
      apply integral_congr_ae
      filter_upwards with p
      change phase p * ((𝓕 f : ForwardSpace d → ℂ) p * g p) = _
      dsimp [gₓ]
      ring
    _ = ∫ t, f t *
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (ForwardSpace d)).flip gₓ t
          := flip
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [phaseShift, normalizedTensor_inverse ha n]
      rfl

/-- Exact unitary spectral synthesis of the actual printed box-convolved window. -/
theorem forwardSincWindow_unitary_synthesis {d : ℕ} (L : ℝ) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (c : ℝ) :
    ⇑((Lp.fourierTransformₗᵢ (ForwardSpace d) ℂ).symm
       ((forwardSincWindowSpectrum_memLp L a n c).toLp (forwardSincWindowSpectrum L a n c)))
         =ᵐ[volume]
         forwardSincWindow L a n c := by
  refine Filter.EventuallyEq.trans (C182Rank.unitary_eq_classical_inverse_ae
    (forwardSincWindowSpectrum_integrable L a n c) (forwardSincWindowSpectrum_memLp L a n c)) ?_
  exact Filter.Eventually.of_forall (forwardSincWindowSpectrum_inverse L ha n c)


/-- The printed cycle-frequency lattice; use h = L⁻¹ for the side length L. -/
@[expose] def forwardCycleMode {d : ℕ} (h : ℝ) (k : Fin d → ℤ) : ForwardSpace d :=
  WithLp.toLp 2 (fun i => (k i : ℝ) * h)

private def forwardCharacter {d : ℕ} (v x : ForwardSpace d) : ℂ :=
  Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I)

private theorem norm_forwardCharacter {d : ℕ} (v x : ForwardSpace d) :
    ‖forwardCharacter v x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem continuous_forwardCharacter {d : ℕ} (x : ForwardSpace d) :
    Continuous (fun v => forwardCharacter v x) := by unfold forwardCharacter; fun_prop

/-- The printed finite torus polynomial evaluated on the plane. The coefficients
include whichever fixed normalization is used for the torus norm. -/
@[expose] def forwardTorusPolynomial {d : ℕ} (h : ℝ) (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ)
    (x : ForwardSpace d) : ℂ :=
  ∑ k ∈ K, b k * UnitAddTorus.mFourier k (fun i => ((h * x.ofLp i : ℝ) : UnitAddCircle))

private theorem forwardCharacter_eq_mFourier {d : ℕ} (h : ℝ) (k : Fin d → ℤ) (x : ForwardSpace d) :
    forwardCharacter (forwardCycleMode h k) x =
      UnitAddTorus.mFourier k (fun i => ((h * x.ofLp i : ℝ) : UnitAddCircle)) := by
  unfold forwardCharacter
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply,
    PiLp.inner_apply, Real.inner_apply, forwardCycleMode, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Actual density from the printed finite spread: each mode shifts the same
checked window in cycles, with no projection or replacement of the spatial map. -/
def forwardSpreadDensity {d : ℕ} (L h a : ℝ) (n : ℕ) (c : ℝ)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) (p : ForwardSpace d) : ℂ :=
  ∑ k ∈ K, b k * forwardSincWindowSpectrum L a n c (p - forwardCycleMode h k)

private theorem forwardSpreadDensity_integrable {d : ℕ} (L h a : ℝ) (n : ℕ) (c : ℝ)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) :
    Integrable (forwardSpreadDensity L h a n c K b) := by
  apply integrable_finsetSum
  intro k _
  exact ((measurePreserving_sub_right volume (forwardCycleMode h k)).integrable_comp_of_integrable
    (forwardSincWindowSpectrum_integrable L a n c)).const_mul (b k)

private theorem forwardSpreadDensity_memLp {d : ℕ} (L h a : ℝ) (n : ℕ) (c : ℝ)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) :
    MemLp (forwardSpreadDensity L h a n c K b) 2 := by
  apply memLp_finsetSum
  intro k _
  exact ((forwardSincWindowSpectrum_memLp (d := d) L a n c).comp_measurePreserving
    (measurePreserving_sub_right volume (forwardCycleMode h k))).const_smul (b k)

private theorem forwardSpreadDensity_inverse {d : ℕ} (L h : ℝ) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (c : ℝ) (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) (x : ForwardSpace d) :
    𝓕⁻ (forwardSpreadDensity L h a n c K b) x =
      forwardSincWindow L a n c x * forwardTorusPolynomial h K b x := by
  let G := forwardSincWindowSpectrum (d := d) L a n c
  let E := fun p => forwardCharacter p x
  let χ := fun k : Fin d → ℤ => forwardCycleMode h k
  let f := fun (k : Fin d → ℤ) p => E p * (b k * G (p - χ k))
  have hf (k : Fin d → ℤ) : Integrable (f k) := by
    have hg : Integrable (fun p => b k * G (p - χ k)) :=
      ((measurePreserving_sub_right volume (χ k)).integrable_comp_of_integrable
        (forwardSincWindowSpectrum_integrable L a n c)).const_mul _
    apply hg.mono ((continuous_forwardCharacter x).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    filter_upwards with p
    change ‖E p * (b k * G (p - χ k))‖ ≤ _
    rw [norm_mul, norm_forwardCharacter, one_mul]
  rw [Real.fourierInv_eq']
  change (∫ p, E p * ∑ k ∈ K, b k * G (p - χ k)) = _
  simp only [Finset.mul_sum]
  rw [integral_finsetSum K (fun k _ => hf k), forwardTorusPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  let F : ForwardSpace d → ℂ := fun p => E (p + χ k) * (b k * G p)
  have translate :
      (∫ p, f k p) = ∫ p, F p := by
    rw [← integral_sub_right_eq_self F (χ k)]
    simp only [f, F, sub_add_cancel]
  change (∫ p, f k p) =
    forwardSincWindow L a n c x *
      (b k * UnitAddTorus.mFourier k (fun i => ((h * x.ofLp i : ℝ) : UnitAddCircle)))
  rw [translate, ← forwardCharacter_eq_mFourier, ← forwardSincWindowSpectrum_inverse L ha n c x,
    Real.fourierInv_eq']
  change (∫ p, F p) = (∫ p, E p * G p) * (b k * E (χ k))
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with p
  have hE : E (p + χ k) = E p * E (χ k) := by
    simp only [E, forwardCharacter, inner_add_left, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [F, hE]
  ring

/-- Finite forward spread on the actual physical L² plane. -/
def forwardSincSpread {d : ℕ} (L h a : ℝ) (n : ℕ) (c : ℝ)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) :
    Lp ℂ 2 (volume : Measure (ForwardSpace d)) :=
  (Lp.fourierTransformₗᵢ (ForwardSpace d) ℂ).symm
    ((forwardSpreadDensity_memLp L h a n c K b).toLp (forwardSpreadDensity L h a n c K b))

/-- The L² spread is the exact printed pointwise multiplication a.e. -/
theorem forwardSincSpread_spatial {d : ℕ} (L h : ℝ) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (c : ℝ) (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) :
    ⇑(forwardSincSpread L h a n c K b) =ᵐ[volume]
      fun x => forwardSincWindow L a n c x * forwardTorusPolynomial h K b x :=
  (C182Rank.unitary_eq_classical_inverse_ae (forwardSpreadDensity_integrable L h a n c K b)
    (forwardSpreadDensity_memLp L h a n c K b)).trans
    (Filter.Eventually.of_forall (forwardSpreadDensity_inverse L h ha n c K b))

/-- The actual unitary Fourier transform of this spread has the explicit shifted density. -/
theorem forwardSincSpread_frequency {d : ℕ} (L h a : ℝ) (n : ℕ) (c : ℝ)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) :
    ⇑(Lp.fourierTransformₗᵢ (ForwardSpace d) ℂ (forwardSincSpread L h a n c K b)) =ᵐ[volume]
      forwardSpreadDensity L h a n c K b := by
  unfold forwardSincSpread
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (forwardSpreadDensity_memLp L h a n c K b).coeFn_toLp

/-- The exact angular band is inherited from the retained inner body and its
coordinate-box padding. In the print choices, 2π(n+1)a = Nβ ≤ δ. -/
theorem forwardSpreadDensity_angularSupport {d : ℕ} (L h : ℝ) {a : ℝ}
    (n : ℕ) (c : ℝ) (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ)
    (Fminus F : Set (ForwardSpace d)) (δ : ℝ) (hrad : 2 * Real.pi * ((n + 1 : ℝ) * a) ≤ δ)
    (hband : ∀ k ∈ K, (2 * Real.pi) • forwardCycleMode h k ∈ Fminus)
    (hpad : ∀ u ∈ Fminus, ∀ v : ForwardSpace d, (∀ i, |v.ofLp i| ≤ δ) → u + v ∈ F) :
    support (forwardSpreadDensity L h a n c K b) ⊆ {p | (2 * Real.pi) • p ∈ F} := by
  intro p hp
  by_contra hOutside
  apply hp
  apply Finset.sum_eq_zero
  intro k hk
  have hz : forwardSincWindowSpectrum L a n c (p - forwardCycleMode h k) = 0 := by
    by_contra hz
    have hs := forwardSincWindowSpectrum_support L a n c hz
    let q := forwardCycleMode h k
    have hin : (2 * Real.pi) • q + (2 * Real.pi) • (p - q) ∈ F := by
      exact hpad _ (hband k hk) _ (fun i => by
        have hc : |(p - q).ofLp i| ≤ (n + 1 : ℝ) * a :=
          abs_le.mpr ⟨by simpa only [neg_mul] using (hs i).1, (hs i).2⟩
        change |(2 * Real.pi) * (p - q).ofLp i| ≤ δ
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans hrad)
    apply hOutside
    change (2 * Real.pi : ℝ) • p ∈ F
    rwa [← smul_add, add_comm q (p - q), sub_add_cancel] at hin
  exact mul_eq_zero_of_right _ hz


/-- The literal nonnegative forward smoothing density when n+1 is even. -/
def forwardKernelReal {d : ℕ} (a : ℝ) (n : ℕ) (c : ℝ) (x : ForwardSpace d) : ℝ :=
  c ^ d * ∏ i, (Real.sinc (2 * Real.pi * a * x.ofLp i)) ^ (n + 1)

private theorem forwardKernelReal_nonneg {d : ℕ} (a : ℝ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (heven : Even (n + 1)) (x : ForwardSpace d) :
    0 ≤ forwardKernelReal a n c x :=
  mul_nonneg (pow_nonneg hc _) (Finset.prod_nonneg fun _ _ => heven.pow_nonneg _)

private theorem forwardWindow_setIntegral {d : ℕ} (L a : ℝ) (n : ℕ) (c : ℝ) (x : ForwardSpace d) :
    forwardSincWindow L a n c x =
      ((show ℝ from ∫ y in (fun y => x - y) ⁻¹' forwardSpatialBox L, forwardKernelReal a n c y) :
        ℂ) := by
  let f : ForwardSpace d → ℂ := fun t => boxField L t * normalizedTensorKernel a n c (x - t)
  have hc (y : ForwardSpace d) : normalizedTensorKernel a n c y = (forwardKernelReal a n c y : ℂ)
    := by
    simp only [normalizedTensorKernel, sincTensorKernel, forwardKernelReal, Complex.ofReal_mul,
      Complex.ofReal_prod, Complex.ofReal_pow]
  rw [forwardSincWindow, MeasureTheory.convolution_def]
  change (∫ t, f t) = _
  calc
    (∫ t, f t) = ∫ y, f (x - y) := by
      calc
        _ = ∫ u, f (x + u) := (integral_add_left_eq_self f x).symm
        _ = _ := by
          simpa only [sub_eq_add_neg] using (integral_neg_eq_self (fun u => f (x + u)) volume).symm
    _ = _ := by
      have hm : MeasurableSet (forwardSpatialBox (d := d) L) :=
        (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).preimage
          (PiLp.volume_preserving_ofLp (Fin d)).measurable
      have hp : MeasurableSet ((fun y => x - y) ⁻¹' forwardSpatialBox L) :=
        hm.preimage (continuous_const.sub continuous_id).measurable
      rw [← integral_complex_ofReal, ← integral_indicator hp]
      apply integral_congr_ae
      filter_upwards with y
      have hh : x - (x - y) = y := by abel
      change boxField L (x - y) * normalizedTensorKernel a n c (x - (x - y)) = _
      rw [hh, hc]
      by_cases hy : x - y ∈ forwardSpatialBox L
      · simp only [boxField, indicator_of_mem hy, one_mul,
          indicator_of_mem (show y ∈ ((fun y => x - y) ⁻¹' forwardSpatialBox L) from hy)]
      · simp only [boxField, indicator_of_notMem hy, zero_mul,
          indicator_of_notMem (show y ∉ ((fun y => x - y) ⁻¹' forwardSpatialBox L) from hy)]

/-- Centered half-open tile for the physical lattice of side L. -/
@[expose] def forwardCentralTile {d : ℕ} (L : ℝ) : Set (ForwardSpace d) :=
  (WithLp.ofLp : ForwardSpace d → Fin d → ℝ) ⁻¹'
    univ.pi (fun _ => Ioc (-(L / 2)) (L / 2))

private def forwardLatticeTile {d : ℕ} (L : ℝ) (k : Fin d → ℤ) : Set (ForwardSpace d) :=
  (fun x => x - forwardCycleMode L k) ⁻¹' forwardCentralTile L

private theorem forwardCentralTile_measurable {d : ℕ} (L : ℝ) :
    MeasurableSet (forwardCentralTile (d := d) L) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

private theorem forwardLatticeTile_measurable {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    MeasurableSet (forwardLatticeTile L k) :=
  (forwardCentralTile_measurable L).preimage (continuous_id.sub continuous_const).measurable

private theorem forwardLatticeTile_cover {d : ℕ} {L : ℝ} (hL : 0 < L) :
    (⋃ k : Fin d → ℤ, forwardLatticeTile L k) = (univ : Set (ForwardSpace d)) := by
  apply eq_univ_of_forall
  intro x
  let k : Fin d → ℤ := fun i => ⌈x.ofLp i / L - 1 / 2⌉
  apply mem_iUnion.mpr
  refine ⟨k, ?_⟩
  intro i _
  change -(L / 2) < x.ofLp i - (k i : ℝ) * L ∧
    x.ofLp i - (k i : ℝ) * L ≤ L / 2
  have hlow := Int.ceil_lt_add_one (x.ofLp i / L - 1 / 2)
  have hhi := Int.le_ceil (x.ofLp i / L - 1 / 2)
  change (k i : ℝ) < x.ofLp i / L - 1 / 2 + 1 at hlow
  change x.ofLp i / L - 1 / 2 ≤ (k i : ℝ) at hhi
  have h₁ := (lt_div_iff₀ hL).mp (show (k i : ℝ) - 1 / 2 < x.ofLp i / L by linarith only [hlow])
  have h₂ := (div_le_iff₀ hL).mp (show x.ofLp i / L ≤ (k i : ℝ) + 1 / 2 by linarith only [hhi])
  constructor <;> linarith only [h₁, h₂]

private theorem forwardLatticeTile_disjoint {d : ℕ} {L : ℝ} (hL : 0 < L) :
    Pairwise (fun j k : Fin d → ℤ => Disjoint (forwardLatticeTile L j) (forwardLatticeTile L k))
      := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro x hJ hK
  have hex : ∃ i, j i ≠ k i := by
    by_contra! hn
    exact hjk (funext hn)
  obtain ⟨i, hi⟩ := hex
  have h₁ : -(L / 2) < x.ofLp i - (j i : ℝ) * L ∧
      x.ofLp i - (j i : ℝ) * L ≤ L / 2 := hJ i (mem_univ i)
  have h₂ : -(L / 2) < x.ofLp i - (k i : ℝ) * L ∧
      x.ofLp i - (k i : ℝ) * L ≤ L / 2 := hK i (mem_univ i)
  rcases lt_or_gt_of_ne hi with h | h
  · have hc : (j i : ℝ) + 1 ≤ k i := by exact_mod_cast (show j i + 1 ≤ k i by omega)
    have hm := mul_le_mul_of_nonneg_right hc hL.le
    linarith only [h₁.2, h₂.1, hm]
  · have hc : (k i : ℝ) + 1 ≤ j i := by exact_mod_cast (show k i + 1 ≤ j i by omega)
    have hm := mul_le_mul_of_nonneg_right hc hL.le
    linarith only [h₂.2, h₁.1, hm]

private theorem forwardSpatialBox_subset_tile {d : ℕ} {L : ℝ} (hL : 0 < L) :
    forwardSpatialBox (d := d) L ⊆ forwardCentralTile L := by
  intro x hx i _
  have hh : -(L / 4) ≤ x.ofLp i ∧ x.ofLp i ≤ L / 4 := hx i (mem_univ i)
  change -(L / 2) < x.ofLp i ∧ x.ofLp i ≤ L / 2
  constructor <;> linarith only [hh.1, hh.2, hL]

/-- The squared-window estimate uses this genuine (unsquared) lattice mass bound:
the disjoint translates of the printed half-width box integrate against the same
nonnegative mass-one sinc kernel. -/
theorem forwardWindow_lattice_mass {d : ℕ} {L : ℝ} (hL : 0 < L) (a : ℝ) (n : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (heven : Even (n + 1))
    (hInt : Integrable (forwardKernelReal (d := d) a n c))
    (hMass : ∫ y : ForwardSpace d, forwardKernelReal a n c y = 1)
    (x : ForwardSpace d) :
    (∑' k : Fin d → ℤ,
      ENNReal.ofReal ‖forwardSincWindow L a n c (x + forwardCycleMode L k)‖) ≤ 1 := by
  let η := forwardKernelReal (d := d) a n c
  let μ := (volume : Measure (ForwardSpace d)).withDensity (fun y => ENNReal.ofReal (η y))
  let B := fun k : Fin d → ℤ => (fun y : ForwardSpace d => x + forwardCycleMode L k - y) ⁻¹'
    forwardSpatialBox L
  have hB (k : Fin d → ℤ) : MeasurableSet (B k) :=
    ((MeasurableSet.univ_pi (fun _ : Fin d => measurableSet_Icc)).preimage
      (PiLp.volume_preserving_ofLp (Fin d)).measurable).preimage
      (continuous_const.sub continuous_id).measurable
  have hNon : ∀ y, 0 ≤ η y := forwardKernelReal_nonneg a n hc heven
  have weight (k : Fin d → ℤ) :
      ENNReal.ofReal ‖forwardSincWindow L a n c (x + forwardCycleMode L k)‖ = μ (B k) := by
    rw [forwardWindow_setIntegral, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hNon)]
    change ENNReal.ofReal (∫ y in B k, η y) = μ (B k)
    rw [ofReal_integral_eq_lintegral_ofReal hInt.restrict (Filter.Eventually.of_forall hNon),
      withDensity_apply _ (hB k)]
  have hDisj : Pairwise (fun j k => Disjoint (B j) (B k)) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro y hyj hyk
    have hJ : x - y ∈ forwardLatticeTile L (-j) := by
      change x - y - forwardCycleMode L (-j) ∈ forwardCentralTile L
      apply forwardSpatialBox_subset_tile hL
      have he : forwardCycleMode L (-j) = -forwardCycleMode L j := by
        ext i
        change ((-j i : ℤ) : ℝ) * L = -((j i : ℝ) * L)
        push_cast
        ring
      rw [he]
      change x + forwardCycleMode L j - y ∈ forwardSpatialBox L at hyj
      rwa [show x - y - -forwardCycleMode L j = x + forwardCycleMode L j - y by abel]
    have hK : x - y ∈ forwardLatticeTile L (-k) := by
      change x - y - forwardCycleMode L (-k) ∈ forwardCentralTile L
      apply forwardSpatialBox_subset_tile hL
      have he : forwardCycleMode L (-k) = -forwardCycleMode L k := by
        ext i
        change ((-k i : ℤ) : ℝ) * L = -((k i : ℝ) * L)
        push_cast
        ring
      rw [he]
      change x + forwardCycleMode L k - y ∈ forwardSpatialBox L at hyk
      rwa [show x - y - -forwardCycleMode L k = x + forwardCycleMode L k - y by abel]
    exact Set.disjoint_left.mp (forwardLatticeTile_disjoint hL
      (show -j ≠ -k from fun h => hjk (neg_injective h))) hJ hK
  simp_rw [weight]
  rw [← measure_iUnion hDisj hB]
  calc
    μ (⋃ k, B k) ≤ μ univ := measure_mono (subset_univ _)
    _ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hNon), hMass,
        ENNReal.ofReal_one]


private theorem forwardTorusPolynomial_periodic {d : ℕ} {L : ℝ} (hL : 0 < L)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) (x : ForwardSpace d) (k : Fin d → ℤ) :
    forwardTorusPolynomial L⁻¹ K b (x + forwardCycleMode L k) =
      forwardTorusPolynomial L⁻¹ K b x := by
  have args :
      (fun i => ((L⁻¹ * (x + forwardCycleMode L k).ofLp i : ℝ) : UnitAddCircle)) =
        fun i => ((L⁻¹ * x.ofLp i : ℝ) : UnitAddCircle) := by
    funext i
    have arg : L⁻¹ * (x + forwardCycleMode L k).ofLp i = L⁻¹ * x.ofLp i + (k i : ℝ) := by
      change L⁻¹ * (x.ofLp i + (k i : ℝ) * L) = _
      field_simp [hL.ne']
    rw [arg, AddCircle.coe_add]
    have castzero : ((k i : ℝ) : UnitAddCircle) = 0 := by
      apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      exact ⟨k i, by simp⟩
    rw [castzero, add_zero]
  simp only [forwardTorusPolynomial, args]

private theorem forwardPolynomial_continuous {d : ℕ} (h : ℝ)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) :
    Continuous (forwardTorusPolynomial h K b) := by
  have hf (k : Fin d → ℤ) : Continuous (fun x : ForwardSpace d => forwardCharacter
    (forwardCycleMode h k) x) := by
    unfold forwardCharacter
    fun_prop
  have heq : forwardTorusPolynomial h K b =
      (fun x : ForwardSpace d => ∑ k ∈ K, b k * forwardCharacter (forwardCycleMode h k) x) := by
    funext x
    unfold forwardTorusPolynomial
    exact Finset.sum_congr rfl (fun k _ => congrArg (b k * ·) (forwardCharacter_eq_mFourier h k
      x).symm)
  rw [heq]
  exact continuous_finsetSum _ (fun k _ => continuous_const.mul (hf k))

private theorem forwardSincWindow_continuous {d : ℕ} (L : ℝ) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (c : ℝ) : Continuous (forwardSincWindow (d := d) L a n c) := by
  have h :
      Continuous (𝓕 (forwardSincWindowSpectrum (d := d) L a n c) : ForwardSpace d → ℂ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
      (forwardSincWindowSpectrum_integrable L a n c)
  have eq : forwardSincWindow L a n c =
      (fun x : ForwardSpace d => (𝓕 (forwardSincWindowSpectrum L a n c)) (-x)) := by
    funext x
    rw [← forwardSincWindowSpectrum_inverse L ha n c x, Real.fourierInv_eq_fourier_neg]
  rw [eq]
  exact h.comp continuous_neg

/-- Lebesgue energy in a physical region, before converting to the native L² norm. -/
@[expose] def forwardRegionalEnergy {d : ℕ} (f : ForwardSpace d → ℂ) (A : Set (ForwardSpace d)) :
  ℝ≥0∞ :=
  ∫⁻ x in A, (ENNReal.ofReal ‖f x‖) ^ 2

/-- The actual printed finite spread loses at most q+e² times the torus-cell
energy outside H; e is the central pointwise deficit of the same sinc window.
The claimed exponential estimate for e is a separate geometric input. -/
theorem forwardSincSpread_exterior_energy {d : ℕ} {L : ℝ} (hL : 0 < L) {a : ℝ} (ha : 0 < a)
    (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (heven : Even (n + 1))
    (hInt : Integrable (forwardKernelReal (d := d) a n c))
    (hMass : ∫ y : ForwardSpace d, forwardKernelReal a n c y = 1)
    (K : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ)
    (H : Set (ForwardSpace d)) (hH : MeasurableSet H) {q e : ℝ}
    (hq : 0 ≤ q) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hWin : ∀ x ∈ H, 1 - e ≤ ‖forwardSincWindow L a n c x‖)
    (hLeak : forwardRegionalEnergy (forwardTorusPolynomial L⁻¹ K b) (forwardCentralTile L \ H) ≤
      ENNReal.ofReal q * forwardRegionalEnergy (forwardTorusPolynomial L⁻¹ K b)
        (forwardCentralTile L)) :
    forwardRegionalEnergy (forwardSincSpread L L⁻¹ a n c K b) Hᶜ ≤
      ENNReal.ofReal (q + e ^ 2) *
        forwardRegionalEnergy (forwardTorusPolynomial L⁻¹ K b) (forwardCentralTile L) := by
  classical
  let T := forwardCentralTile (d := d) L
  let P := forwardTorusPolynomial L⁻¹ K b
  let W := forwardSincWindow (d := d) L a n c
  let D : ForwardSpace d → ℝ≥0∞ := fun x => (ENNReal.ofReal ‖P x‖) ^ 2
  let w : ForwardSpace d → ℝ≥0∞ := fun x => ENNReal.ofReal ‖W x‖
  let Q := Hᶜ.indicator (fun y => w y ^ 2 * D y)
  let s := forwardCycleMode (d := d) L
  have hT : MeasurableSet T := forwardCentralTile_measurable L
  have hD : Measurable D := ((forwardPolynomial_continuous L⁻¹ K
    b).norm.measurable.ennreal_ofReal).pow_const 2
  have hw : Measurable w := ((forwardSincWindow_continuous (d := d) L ha n
    c).norm.measurable.ennreal_ofReal)
  have hQ : Measurable Q := ((hw.pow_const 2).mul hD).indicator hH.compl
  have hS0 : s 0 = 0 := by ext i; change (↑((0 : Fin d → ℤ) i) : ℝ) * L = 0; simp
  have translate (k : Fin d → ℤ) :
      (∫⁻ y in forwardLatticeTile L k, Q y) = ∫⁻ x in T, Q (x + s k) := by
    rw [← lintegral_indicator (forwardLatticeTile_measurable L k), ← lintegral_indicator hT]
    rw [← lintegral_add_right_eq_self ((forwardLatticeTile L k).indicator Q) (s k)]
    apply lintegral_congr
    intro x
    have ht : x + s k ∈ forwardLatticeTile L k ↔ x ∈ T := by
      change x + s k - s k ∈ T ↔ x ∈ T
      rw [add_sub_cancel_right]
    by_cases hx : x ∈ T
    · rw [indicator_of_mem (ht.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt ht.mp hx), indicator_of_notMem hx]
  have split : (∫⁻ y, Q y) = ∫⁻ x in T, ∑' k, Q (x + s k) := by
    calc
      _ = ∫⁻ y in ⋃ k : Fin d → ℤ, forwardLatticeTile L k, Q y := by
        rw [forwardLatticeTile_cover hL, Measure.restrict_univ]
      _ = ∑' k, ∫⁻ y in forwardLatticeTile L k, Q y :=
        lintegral_iUnion (forwardLatticeTile_measurable L) (forwardLatticeTile_disjoint hL) Q
      _ = _ := by
        simp_rw [translate]
        exact (lintegral_tsum (fun k => (hQ.comp (continuous_id.add
          continuous_const).measurable).aemeasurable)).symm
  have pointwise (x : ForwardSpace d) :
      (∑' k, Q (x + s k)) ≤ Hᶜ.indicator D x + (ENNReal.ofReal e) ^ 2 * D x := by
    let v := fun k : Fin d → ℤ => w (x + s k)
    have hv : (∑' k, v k) ≤ 1 := forwardWindow_lattice_mass hL a n hc heven hInt hMass x
    have hv₁ (k : Fin d → ℤ) : v k ≤ 1 := (le_tsum v k).trans hv
    have hp (k : Fin d → ℤ) : D (x + s k) = D x := by
      change (ENNReal.ofReal ‖P (x + s k)‖) ^ 2 = _
      rw [show P (x + s k) = P x from forwardTorusPolynomial_periodic hL K b x k]
    have oneterm (k : Fin d → ℤ) : Q (x + s k) ≤ (v k) ^ 2 * D x := by
      by_cases hk : x + s k ∈ Hᶜ
      · rw [show Q (x + s k) = _ from indicator_of_mem hk _, hp]
      · exact (show Q (x + s k) = 0 from indicator_of_notMem hk _).le.trans bot_le
    by_cases hx : x ∈ H
    · let tail := fun k : Fin d → ℤ => if k = 0 then (0 : ℝ≥0∞) else v k
      have hzero : ENNReal.ofReal (1 - e) ≤ v 0 := by
        change ENNReal.ofReal (1 - e) ≤ w (x + s 0)
        rw [hS0, add_zero]
        exact ENNReal.ofReal_le_ofReal (hWin x hx)
      have htail : (∑' k, tail k) ≤ ENNReal.ofReal e := by
        have hEq : (∑' k, v k) = v 0 + ∑' k, tail k := by
          refine (tsum_eq_add_tsum_ite (f := v) 0).trans (congrArg (v 0 + ·) ?_)
          apply tsum_congr
          intro k
          by_cases hk : k = 0 <;> simp [tail, hk]
        have hsum : v 0 + ∑' k, tail k ≤ 1 := hEq.symm.trans_le hv
        have one : ENNReal.ofReal (1 - e) + ENNReal.ofReal e = 1 := by
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr he1) he, sub_add_cancel, ENNReal.ofReal_one]
        apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
        calc
          _ ≤ v 0 + ∑' k, tail k := add_le_add_left hzero _
          _ ≤ 1 := hsum
          _ = _ := one.symm
      have hpoint (k : Fin d → ℤ) : Q (x + s k) ≤ (ENNReal.ofReal e * tail k) * D x := by
        by_cases hk : k = 0
        · subst k
          simp [Q, hS0, tail, hx]
        · have hkt : tail k ≤ ENNReal.ofReal e := (le_tsum tail k).trans htail
          have hkE : v k ≤ ENNReal.ofReal e := by simpa only [tail, ite_eq_right hk] using hkt
          simp only [tail, ite_eq_right hk]
          exact (oneterm k).trans (mul_le_mul_left (by rw [pow_two]; exact mul_le_mul_left hkE _)
            _)
      rw [indicator_of_notMem (show x ∉ Hᶜ by simpa using hx), zero_add]
      calc
        _ ≤ ∑' k, (ENNReal.ofReal e * tail k) * D x := tsum_le_tsum hpoint
        _ = ENNReal.ofReal e * (∑' k, tail k) * D x := by rw [ENNReal.tsum_mul_right,
          ENNReal.tsum_mul_left]
        _ ≤ _ := by rw [pow_two]; exact mul_le_mul_left (mul_le_mul_right htail _) _
    · calc
        _ ≤ ∑' k, v k * D x := by
          apply tsum_le_tsum
          intro k
          refine (oneterm k).trans (mul_le_mul_left ?_ _)
          rw [pow_two]
          exact (mul_le_mul_left (hv₁ k) _).trans_eq (one_mul _)
        _ = (∑' k, v k) * D x := ENNReal.tsum_mul_right
        _ ≤ _ := by
          rw [indicator_of_mem (show x ∈ Hᶜ from hx)]
          exact ((mul_le_mul_left hv _).trans_eq (one_mul _)).trans (le_add_right (le_refl _))
  have phys : forwardRegionalEnergy (forwardSincSpread L L⁻¹ a n c K b) Hᶜ = ∫⁻ y, Q y := by
    rw [forwardRegionalEnergy]
    have hre := (ae_mono (Measure.restrict_le_self (s := Hᶜ))
      (forwardSincSpread_spatial L L⁻¹ ha n c K b))
    rw [show (∫⁻ y, Q y) = ∫⁻ y in Hᶜ, w y ^ 2 * D y from lintegral_indicator hH.compl _]
    apply lintegral_congr_ae
    filter_upwards [hre] with x hx
    rw [hx, norm_mul, ENNReal.ofReal_mul (norm_nonneg _), mul_pow]
  rw [phys, split]
  apply (lintegral_mono pointwise).trans
  rw [lintegral_add_left (hD.indicator hH.compl), setLIntegral_indicator hH.compl,
    lintegral_const_mul _ hD]
  have heT : Hᶜ ∩ T = T \ H := by ext x; simp [and_comm]
  rw [heT]
  calc
    _ ≤ ENNReal.ofReal q * (∫⁻ x in T, D x) + ENNReal.ofReal e ^ 2 * ∫⁻ x in T, D x :=
      add_le_add_left hLeak _
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_pow he, ← ENNReal.ofReal_add hq (sq_nonneg e)]; rfl


-- Bind to 976373df0c4294f4f58b11242af1c029f4fc6e7e19698f7947214a8198a49d3d.
-- New narrow imports: Mathlib.Analysis.SpecialFunctions.ImproperIntegrals,
-- Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds,
-- Mathlib.MeasureTheory.Measure.Lebesgue.Integral.

private def printSincPower (m : ℕ) (t : ℝ) : ℝ := Real.sinc t ^ (2 * m)

private theorem printSincPower_nonneg (m : ℕ) (t : ℝ) : 0 ≤ printSincPower m t :=
  (even_two_mul m).pow_nonneg _

private theorem printSincPower_even (m : ℕ) (t : ℝ) :
    printSincPower m (-t) = printSincPower m t := by
  simp only [printSincPower, Real.sinc_neg]

private theorem printSincPower_rightTail {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (printSincPower m) (Ioi (4 : ℝ)) ∧
      (∫ t in Ioi (4 : ℝ), printSincPower m t) ≤
        4 * ((4 : ℝ) ^ (2 * m))⁻¹ / (2 * (m : ℝ) - 1) := by
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hExp : -(↑(2 * m) : ℝ) < -1 := by push_cast; linarith only [hmR]
  let g := fun t : ℝ => t ^ (-(↑(2 * m) : ℝ))
  have hg : IntegrableOn g (Ioi (4 : ℝ)) := integrableOn_Ioi_rpow_of_lt hExp (by norm_num)
  have point (t : ℝ) (ht : t ∈ Ioi (4 : ℝ)) : printSincPower m t ≤ g t := by
    have ht4 : 4 < t := ht
    have ht0 : 0 < t := by linarith only [ht4]
    have hs : |Real.sinc t| ≤ t⁻¹ := by
      rw [Real.sinc_of_ne_zero ht0.ne', abs_div, abs_of_pos ht0, ← one_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) ht0.le
    calc
      _ = |Real.sinc t| ^ (2 * m) := by
        rw [← abs_pow]
        change printSincPower m t = |printSincPower m t|
        exact (abs_of_nonneg (printSincPower_nonneg m t)).symm
      _ ≤ (t⁻¹) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) hs _
      _ = _ := by
        dsimp only [g]
        rw [Real.rpow_neg ht0.le, Real.rpow_natCast, inv_pow]
  have hc : Continuous (printSincPower m) := Real.continuous_sinc.pow _
  have hf : IntegrableOn (printSincPower m) (Ioi (4 : ℝ)) := by
    apply hg.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (printSincPower_nonneg m t)]
    exact point t ht
  refine ⟨hf, (setIntegral_mono_on hf hg measurableSet_Ioi point).trans_eq ?_⟩
  dsimp only [g]
  rw [integral_Ioi_rpow_of_lt hExp (by norm_num)]
  have hFour : (4 : ℝ) ^ (-(↑(2 * m) : ℝ) + 1) = 4 * ((4 : ℝ) ^ (2 * m))⁻¹ := by
    rw [Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_one,
      mul_comm]
  rw [hFour]
  push_cast
  rw [show -(2 * (m : ℝ)) + 1 = -(2 * (m : ℝ) - 1) by ring, div_neg, neg_div, neg_neg]

private theorem printSincPower_integrable {m : ℕ} (hm : 1 ≤ m) :
    Integrable (printSincPower m) := by
  have hR := (printSincPower_rightTail hm).1
  have hL : IntegrableOn (printSincPower m) (Iio (-4 : ℝ)) := by
    have h := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg
      (volume : Measure ℝ)) (Homeomorph.neg ℝ).measurableEmbedding).2 hR
    simpa only [Function.comp_def, printSincPower_even, neg_preimage, neg_Ioi] using h
  have hC : IntegrableOn (printSincPower m) (Icc (-4 : ℝ) 4) :=
    ((Real.continuous_sinc.pow (2 * m)).continuousOn.integrableOn_compact isCompact_Icc)
  have hr : (Iio (-4 : ℝ) ∪ Icc (-4) 4) ∪ Ioi 4 = univ := by ext t; simp
  have h := (hL.union hC).union hR
  rwa [hr, integrableOn_univ] at h

private theorem printSincPower_core {m : ℕ} (hm : 1 ≤ m) :
    Real.pi / (8 * (m : ℝ)) ≤ ∫ t, printSincPower m t := by
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmPos : 0 < (m : ℝ) := by linarith only [hmR]
  let r : ℝ := Real.pi / (8 * (m : ℝ))
  have hr : 0 < r := div_pos Real.pi_pos (by positivity)
  have hr2 : r < Real.pi / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 8 * (m : ℝ))).2
    nlinarith only [Real.pi_pos, mul_le_mul_of_nonneg_left hmR Real.pi_pos.le]
  let u : ℝ := 1 / (4 * (m : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith only [hmR])
  have point (t : ℝ) (ht : t ∈ Icc (-r) r) : (1 / 2 : ℝ) ≤ printSincPower m t := by
    have hAbs : |t| ≤ r := abs_le.mpr ht
    have hSin : 1 - u ≤ Real.sinc t := by
      have hEq : (2 / Real.pi) * r = u := by
        dsimp [r, u]
        field_simp [Real.pi_ne_zero, hmPos.ne']
        ring
      have hA := mul_le_mul_of_nonneg_left hAbs (by positivity : 0 ≤ 2 / Real.pi)
      have hB := Real.one_sub_mul_le_cos (abs_nonneg t) (hAbs.trans hr2.le)
      have hC := Real.cos_le_sinc (hAbs.trans_lt hr2)
      have hC' : Real.cos |t| ≤ Real.sinc t := by
        rcases le_or_gt 0 t with ht0 | ht0
        · simpa only [abs_of_nonneg ht0] using hC
        · simpa only [abs_of_neg ht0, Real.cos_neg] using hC
      linarith only [hA, hB, hC', hEq]
    have bern := one_add_mul_le_pow (a := -u) (show -2 ≤ -u by linarith only [hu1]) (2 * m)
    have hcalc : (1 : ℝ) + ((2 * m : ℕ) : ℝ) * (-u) = 1 / 2 := by
      dsimp [u]
      push_cast
      field_simp [hmPos.ne']
      ring
    rw [hcalc, ← sub_eq_add_neg] at bern
    exact bern.trans (pow_le_pow_left₀ (sub_nonneg.mpr hu1) hSin _)
  have fI := printSincPower_integrable hm
  have fin : volume (Icc (-r) r) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hc : IntegrableOn (fun _ : ℝ => (1 / 2 : ℝ)) (Icc (-r) r) := integrableOn_const fin
  have hB := setIntegral_mono_on hc fI.integrableOn measurableSet_Icc point
  have hCore : (∫ _ in Icc (-r) r, (1 / 2 : ℝ)) = r := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only
      [hr])]
    simp only [smul_eq_mul]
    ring
  rw [hCore] at hB
  exact hB.trans (setIntegral_le_integral fI (Filter.Eventually.of_forall (printSincPower_nonneg
    m)))

/-- Printed per-coordinate normalizer, before tensoring. -/
def printSincNormalizer (β : ℝ) (m : ℕ) : ℝ :=
  β / ∫ t, printSincPower m t

private def printSincCoordinate (β : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  printSincNormalizer β m * printSincPower m (β * x)

private theorem printSincCoordinate_integral {β : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 1 ≤ m) :
    Integrable (printSincCoordinate β m) ∧ (∫ x, printSincCoordinate β m x) = 1 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hMass : 0 < ∫ t, printSincPower m t :=
    (div_pos Real.pi_pos (by positivity : 0 < 8 * (m : ℝ))).trans_le (printSincPower_core hm)
  refine ⟨((printSincPower_integrable hm).comp_mul_left' hβ.ne').const_mul _, ?_⟩
  simp only [printSincCoordinate, printSincNormalizer, integral_const_mul,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hβ), smul_eq_mul]
  field_simp [hβ.ne', hMass.ne']


private theorem printSincCoordinate_nonneg {β : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : 0 ≤ printSincCoordinate β m x := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hMass : 0 < ∫ t, printSincPower m t :=
    (div_pos Real.pi_pos (by positivity : 0 < 8 * (m : ℝ))).trans_le (printSincPower_core hm)
  exact mul_nonneg (div_nonneg hβ.le hMass.le) (printSincPower_nonneg m _)

private theorem printSincPower_twoSidedTail {m : ℕ} (hm : 1 ≤ m) :
    (∫ t in (Icc (-4 : ℝ) 4)ᶜ, printSincPower m t) ≤
      8 * ((4 : ℝ) ^ (2 * m))⁻¹ / (2 * (m : ℝ) - 1) := by
  have ha (t : ℝ) : printSincPower m |t| = printSincPower m t := by
    rcases le_or_gt 0 t with he | he
    · rw [abs_of_nonneg he]
    · rw [abs_of_neg he, printSincPower_even]
  have hF : (Icc (-4 : ℝ) 4)ᶜ.indicator (printSincPower m) =
      fun t => (Ioi (4 : ℝ)).indicator (printSincPower m) |t| := by
    funext t
    have hset : t ∈ Icc (-4 : ℝ) 4 ↔ |t| ∈ Iic (4 : ℝ) := abs_le.symm
    have hiff : t ∈ (Icc (-4 : ℝ) 4)ᶜ ↔ |t| ∈ Ioi (4 : ℝ) := by
      simpa only [mem_compl_iff, mem_Iic, not_le, mem_Ioi] using not_congr hset
    by_cases ht : t ∈ (Icc (-4 : ℝ) 4)ᶜ
    · rw [indicator_of_mem ht, indicator_of_mem (hiff.mp ht), ha]
    · rw [indicator_of_notMem ht, indicator_of_notMem (mt hiff.mpr ht)]
  rw [← integral_indicator measurableSet_Icc.compl, hF, integral_comp_abs,
    integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 4))]
  have h := mul_le_mul_of_nonneg_left (printSincPower_rightTail hm).2 (by norm_num : 0 ≤ (2 : ℝ))
  have heq : 2 * (4 * ((4 : ℝ) ^ (2 * m))⁻¹ / (2 * (m : ℝ) - 1)) =
      8 * ((4 : ℝ) ^ (2 * m))⁻¹ / (2 * (m : ℝ) - 1) := by ring
  rwa [heq] at h

private theorem printSincCoordinate_central {β : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 1 ≤ m) :
    1 - (64 / Real.pi) * ((4 : ℝ) ^ (2 * m))⁻¹ ≤
      ∫ x in Icc (-(4 / β)) (4 / β), printSincCoordinate β m x := by
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith only [hmR]
  let F := printSincPower m
  let D := ∫ t, F t
  let T := (Icc (-4 : ℝ) 4)ᶜ
  let U := (Icc (-(4 / β)) (4 / β))ᶜ
  have hD : 0 < D := (div_pos Real.pi_pos (by positivity : 0 < 8 * (m : ℝ))).trans_le
    (printSincPower_core hm)
  have hscale : ∀ t : ℝ, t ∈ U ↔ β * t ∈ T := by
    intro t
    change ¬ (-(4 / β) ≤ t ∧ t ≤ 4 / β) ↔ ¬(-4 ≤ β * t ∧ β * t ≤ 4)
    apply not_congr
    rw [← neg_div]
    constructor
    · intro ht
      exact ⟨by rw [mul_comm β t]; exact (div_le_iff₀ hβ).mp ht.1,
        by rw [mul_comm β t]; exact (le_div_iff₀ hβ).mp ht.2⟩
    · intro ht
      exact ⟨(div_le_iff₀ hβ).mpr (by simpa only [mul_comm β t] using ht.1),
        (le_div_iff₀ hβ).mpr (by simpa only [mul_comm β t] using ht.2)⟩
  have htail : (∫ t in U, printSincCoordinate β m t) = (∫ t in T, F t) / D := by
    unfold printSincCoordinate
    rw [integral_const_mul, ← integral_indicator (show MeasurableSet U from
      measurableSet_Icc.compl)]
    have heq : U.indicator (fun y => F (β * y)) =
        fun y => T.indicator F (β * y) := by
      funext y
      by_cases hy : y ∈ U
      · rw [indicator_of_mem hy, indicator_of_mem ((hscale y).mp hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (mt (hscale y).mpr hy)]
    rw [heq, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hβ), smul_eq_mul,
      integral_indicator (show MeasurableSet T from measurableSet_Icc.compl)]
    change (β / D) * (β⁻¹ * ∫ t in T, F t) = _
    field_simp [hD.ne', hβ.ne']
  let w : ℝ := ((4 : ℝ) ^ (2 * m))⁻¹
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hQuantity : (∫ t in T, F t) / D ≤ (64 / Real.pi) * w := by
    apply (div_le_iff₀ hD).2
    calc
      _ ≤ 8 * w / (2 * (m : ℝ) - 1) := printSincPower_twoSidedTail hm
      _ ≤ 8 * w / (m : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hw) hm0 (by linarith only [hmR])
      _ = ((64 / Real.pi) * w) * (Real.pi / (8 * (m : ℝ))) := by
        field_simp [hm0.ne', Real.pi_ne_zero]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (printSincPower_core hm) (by positivity)
  have h := printSincCoordinate_integral hβ hm
  have hsplit := integral_add_compl (s := Icc (-(4 / β)) (4 / β)) measurableSet_Icc h.1
  rw [h.2, show (Icc (-(4 / β)) (4 / β))ᶜ = U from rfl, htail] at hsplit
  have := hQuantity
  dsimp only [w] at this
  linarith only [hsplit, this]


private theorem forwardPrintedWindow_core {d : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    let β := 32 / L
    let a := β / (2 * Real.pi)
    let n := 2 * m - 1
    let c := printSincNormalizer β m
    0 < a ∧ 0 ≤ c ∧ Even (n + 1) ∧ Integrable (forwardKernelReal (d := d) a n c) ∧
      (∫ y : ForwardSpace d, forwardKernelReal a n c y) = 1 ∧
      ∀ x : ForwardSpace d, (∀ i, |x.ofLp i| ≤ L / 8) →
        1 - (64 / Real.pi) * (d : ℝ) * ((4 : ℝ) ^ (2 * m))⁻¹ ≤ ‖forwardSincWindow L a n c x‖ := by
  dsimp only
  let β := 32 / L
  let a := β / (2 * Real.pi)
  let n := 2 * m - 1
  let c := printSincNormalizer β m
  change 0 < a ∧ 0 ≤ c ∧ Even (n + 1) ∧ Integrable (forwardKernelReal (d := d) a n c) ∧
    (∫ y : ForwardSpace d, forwardKernelReal a n c y) = 1 ∧
    ∀ x : ForwardSpace d, (∀ i, |x.ofLp i| ≤ L / 8) →
      1 - (64 / Real.pi) * (d : ℝ) * ((4 : ℝ) ^ (2 * m))⁻¹ ≤ ‖forwardSincWindow L a n c x‖
  have hβ : 0 < β := by dsimp [β]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hMass : 0 < ∫ t, printSincPower m t :=
    (div_pos Real.pi_pos (by positivity : 0 < 8 * (m : ℝ))).trans_le (printSincPower_core hm)
  have hc : 0 ≤ c := div_nonneg hβ.le hMass.le
  have hn : n + 1 = 2 * m := Nat.sub_add_cancel (by omega)
  have hEven : Even (n + 1) := by rw [hn]; exact even_two_mul m
  have hAng : 2 * Real.pi * a = β := by
    dsimp [a]
    field_simp [Real.pi_ne_zero]
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let φ := printSincCoordinate β m
  have hI := printSincCoordinate_integral hβ hm
  have hEq : forwardKernelReal (d := d) a n c = fun x => ∏ i, φ (e x i) := by
    funext x
    simp only [forwardKernelReal, hAng, hn, φ, c, printSincCoordinate, printSincPower,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hMP := PiLp.volume_preserving_ofLp (Fin d)
  have hInt : Integrable (forwardKernelReal (d := d) a n c) := by
    rw [hEq]
    exact (hMP.integrable_comp_emb e.measurableEmbedding).mpr
      (Integrable.fintype_prod (fun _ : Fin d => hI.1))
  have hOne : (∫ y : ForwardSpace d, forwardKernelReal a n c y) = 1 := by
    rw [hEq, hMP.integral_comp' (f := e) (fun z => ∏ i, φ (z i)),
      integral_fintype_prod_volume_eq_prod]
    have hv : (∫ t, φ t) = 1 := hI.2
    simp only [hv, Finset.prod_const_one]
  refine ⟨ha, hc, hEven, hInt, hOne, ?_⟩
  intro x hx
  let S := Icc (-(4 / β)) (4 / β)
  let C : Set (ForwardSpace d) := e ⁻¹' univ.pi (fun _ => S)
  let J := ∫ t in S, φ t
  have hJ0 : 0 ≤ J := integral_nonneg (printSincCoordinate_nonneg hβ hm)
  have hCore : (∫ y in C, forwardKernelReal a n c y) = J ^ d := by
    have hmC : MeasurableSet C := (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)).preimage
      e.measurable
    rw [← integral_indicator hmC, hEq]
    have hInd : C.indicator (fun (y : ForwardSpace d) => ∏ i, φ (e y i)) =
        fun y => ∏ i, S.indicator φ (e y i) := by
      funext y
      by_cases hy : y ∈ C
      · rw [indicator_of_mem hy]
        exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (hy i (mem_univ i)) _).symm)
      · have hx : ∃ i : Fin d, e y i ∉ S := by
          by_contra! hn
          exact hy (fun i _ => hn i)
        obtain ⟨i, hi⟩ := hx
        rw [indicator_of_notMem hy]
        exact (Finset.prod_eq_zero (f := fun i => S.indicator φ (e y i))
          (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    rw [hInd, hMP.integral_comp' (f := e) (fun z => ∏ i, S.indicator φ (z i)),
      integral_fintype_prod_volume_eq_prod]
    simp_rw [integral_indicator (show MeasurableSet S from measurableSet_Icc)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hR : 4 / β = L / 8 := by
    dsimp only [β]
    field_simp [hL.ne']
    ring
  have hInside : C ⊆ ((fun y => x - y) ⁻¹' forwardSpatialBox L) := by
    intro y hy i _
    have hyi : |y.ofLp i| ≤ L / 8 := by
      have hi : -(4 / β) ≤ y.ofLp i ∧ y.ofLp i ≤ 4 / β := hy i (mem_univ i)
      exact (abs_le.mpr hi).trans_eq hR
    change -(L / 4) ≤ x.ofLp i - y.ofLp i ∧ x.ofLp i - y.ofLp i ≤ L / 4
    apply abs_le.mp
    have hb := abs_sub_le (x.ofLp i) 0 (y.ofLp i)
    rw [sub_zero, zero_sub, abs_neg] at hb
    linarith only [hx i, hyi, hb]
  have hNon := forwardKernelReal_nonneg (d := d) a n hc hEven
  have hDom : J ^ d ≤ ‖forwardSincWindow L a n c x‖ := by
    rw [← hCore, forwardWindow_setIntegral, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg hNon)]
    exact setIntegral_mono_set hInt.integrableOn (Filter.Eventually.of_forall hNon)
      (Filter.Eventually.of_forall hInside)
  have hJ := printSincCoordinate_central hβ hm
  have hBern := one_add_mul_sub_le_pow (a := J) (by linarith only [hJ0]) d
  apply le_trans _ hDom
  apply le_trans _ hBern
  have hmul := mul_le_mul_of_nonneg_left
    (show -((64 / Real.pi) * ((4 : ℝ) ^ (2 * m))⁻¹) ≤ J - 1 by linarith only [hJ])
    (Nat.cast_nonneg d)
  nlinarith only [hmul]

/-- Exact printed window parameters, actual mass-one kernel and the central
margin used in the fixed-body spread. Here δL/64≥1 ensures the printed even
sinc power is at least two. The loss is explicit in d, δ, and L. -/
theorem forwardPrintedWindow_geometry {d : ℕ} {L : ℝ} (hL : 0 < L) (δ : ℝ)
    (hδ : 1 ≤ δ * L / 64) :
    let β := 32 / L
    let m := ⌊δ * L / 64⌋₊
    let a := β / (2 * Real.pi)
    let n := 2 * m - 1
    let c := printSincNormalizer β m
    0 < a ∧ 0 ≤ c ∧ Even (n + 1) ∧ Integrable (forwardKernelReal (d := d) a n c) ∧
      (∫ y : ForwardSpace d, forwardKernelReal a n c y) = 1 ∧
      2 * Real.pi * ((n + 1 : ℝ) * a) ≤ δ ∧
      ∀ x : ForwardSpace d, (∀ i, |x.ofLp i| ≤ L / 8) →
        1 - (64 / Real.pi) * (d : ℝ) * Real.exp (-Real.log 4 * (δ * L / 64)) ≤
          ‖forwardSincWindow L a n c x‖ := by
  dsimp only
  let m := ⌊δ * L / 64⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using hδ)
  obtain ⟨ha, hc, he, hInt, hOne, hCore⟩ := forwardPrintedWindow_core (d := d) hL hm
  refine ⟨ha, hc, he, hInt, hOne, ?_, ?_⟩
  · have hml : (m : ℝ) ≤ δ * L / 64 := Nat.floor_le (by linarith only [hδ])
    have hh : 2 * m - 1 + 1 = 2 * m := Nat.sub_add_cancel (by omega)
    have hh' : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hh
    change 2 * Real.pi * ((((2 * m - 1 : ℕ) : ℝ) + 1) * ((32 / L) / (2 * Real.pi))) ≤ δ
    rw [hh']
    calc
      _ = (64 * (m : ℝ)) / L := by field_simp [hL.ne', Real.pi_ne_zero]; ring
      _ ≤ δ := by apply (div_le_iff₀ hL).2; linarith only [hml]
  · intro x hx
    have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hTop : δ * L / 64 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hEx : ((4 : ℝ) ^ (2 * m))⁻¹ ≤ Real.exp (-Real.log 4 * (δ * L / 64)) := by
      have hpow : Real.exp (((2 * m : ℕ) : ℝ) * Real.log 4) = (4 : ℝ) ^ (2 * m) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : 0 < (4 : ℝ))]
      rw [← hpow, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have hlog : 0 ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
      push_cast
      have hle := mul_le_mul_of_nonneg_right (show δ * L / 64 ≤ 2 * (m : ℝ) by linarith only
        [hmR, hTop]) hlog
      nlinarith only [hle]
    have hmarg := mul_le_mul_of_nonneg_left hEx (show 0 ≤ (64 / Real.pi) * (d : ℝ) by positivity)
    exact (sub_le_sub_left hmarg _).trans (hCore x hx)

end C181Broader
