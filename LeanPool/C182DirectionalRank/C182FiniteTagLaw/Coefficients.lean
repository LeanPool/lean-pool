/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182FiniteTagModel
public import LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
public import LeanPool.C182DirectionalRank.U22V.CountVoidInversion
import all LeanPool.C182DirectionalRank.C182FiniteTag.NativeAperture
import LeanPool.C182DirectionalRank.C182TriadOp.HilbertSchmidt
import LeanPool.C182DirectionalRank.U22V.FourierCoefficientDuality
import LeanPool.C182DirectionalRank.U22V.FourierSpinKernel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-! Exact determinant-coefficient and Hilbert–Schmidt trace budget on the
same arbitrary finite-tag aperture. No constructed arbitrary-tag occupancy
law or operator Fredholm theorem is asserted. -/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ComplexConjugate InnerProductSpace
namespace C182FiniteTag
open C182TriadOp
open U22V (sampleDet apertureBandKernel countMoment)
variable {d m k : ℕ}

/-- Integrated physical diagonal of this actual band compression. -/
def physicalTraceBudget (S : Finset (Fin m)) (Ω : Fin m → Set (Site d))
    (A : Set (Site d)) (R : ℝ) : ℝ :=
  (R/(2*Real.pi))^d * volume.real A * (probeMeasure S Ω).real univ

private theorem point_spin_energy {S : Finset (Fin m)} (u : Tags m k)
    (unit : ∀ i, ‖u i‖ = 1) (R : ℝ) (hR : 0 < R) (p : ProbePoint d S)
    (A : Set (Site d)) :
    (∫ y : ApertureSite d k, ‖spinAmplitude u R p y‖^2 ∂spinMeasure (k:=k) A) =
      (R/(2*Real.pi))^d * volume.real A := by
  let c := (R/(2*Real.pi))^d
  have c0 : 0 ≤ c := pow_nonneg (div_nonneg hR.le (by positivity)) _
  have ep (y : ApertureSite d k) : ‖spinAmplitude u R p y‖^2 = c * ‖u p.1.val y.1‖^2 := by
    simp only [spinAmplitude,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow]
    change Real.sqrt c ^ 2 * _ = c * _
    rw [Real.sq_sqrt c0]
  simp_rw [ep]
  change (∫ y, c * ‖u p.1.val y.1‖^2
     ∂(Measure.count : Measure (Fin k)).prod (volume.restrict A)) = _
  calc
    _ = (∫ j : Fin k, c * ‖u p.1.val j‖^2 ∂Measure.count) *
          ∫ _ : Site d, (1 : ℝ) ∂volume.restrict A := by
        simpa only [mul_one] using integral_prod_mul (L:=ℝ)
          (μ:=(Measure.count : Measure (Fin k))) (ν:=volume.restrict A)
          (fun j => c * ‖u p.1.val j‖^2) (fun _ => (1 : ℝ))
    _ = _ := by
      rw [integral_count,← Finset.mul_sum,← PiLp.norm_sq_eq_of_L2,unit,
        one_pow,mul_one,integral_const,smul_eq_mul,mul_one]
      simp only [c,Measure.real,Measure.restrict_apply_univ]

/-- The physical trace budget controls the squared energy on every finite
orthonormal section of the very same continuum map, not a sampled matrix. -/
theorem actual_finite_HS_trace_bound (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) {I : Type*} (e : I → H2 (probeMeasure S Ω))
    (he : Orthonormal ℂ e) (s : Finset I) :
    (∑ j ∈ s, ‖apertureX u unit S Ω A hΩ hA R (e j)‖^2) ≤
      physicalTraceBudget S Ω A R := by
  let μ := probeMeasure S Ω
  let ν := spinMeasure (k:=k) A
  let K : Kernel (ProbePoint d S) (ApertureSite d k) := taggedKernel u unit S R
  let : IsFiniteMeasure μ := finite_probeMeasure_of_bounded S Ω hΩ
  let : IsFiniteMeasure ν := finite_spinMeasure (k:=k) hA
  have ii : Integrable (fun xy : ProbePoint d S × ApertureSite d k =>
      ‖K.amp xy.1 xy.2‖^2) (μ.prod ν) := by
    apply Integrable.of_bound (K.continuous.norm.pow 2).aestronglyMeasurable (K.cap^2)
    exact Eventually.of_forall fun xy => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_le _ _) 2
  have h := K.finite_HS_energy (μ:=μ) (ν:=ν) e he s
  change _ ≤ ∫ y, ∫ p, ‖K.amp p y‖^2 ∂μ ∂ν at h
  rw [← integral_integral_swap ii] at h
  have simpInt (p : ProbePoint d S) :
      (∫ y, ‖K.amp p y‖^2 ∂ν) = (R/(2*Real.pi))^d * volume.real A :=
    point_spin_energy u unit R hR p A
  simp_rw [simpInt,integral_const,smul_eq_mul] at h
  simpa only [physicalTraceBudget,apertureX,K,μ,ν,mul_comm (μ.real univ)] using h

/-- Exact coefficient on the independently specified dual experiment:
all spin readings over the same aperture of the scaled occupied pockets. -/
def observationCoefficient (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (R : ℝ) (n : ℕ) : ℝ :=
  (∫ y : Fin n → ApertureSite d k,
    (sampleDet ((taggedKernel u unit S R).observationKernel (probeMeasure S Ω)) y).re
      ∂Measure.pi (fun _ : Fin n => spinMeasure (k:=k) A)) / n.factorial

private theorem exact_mode_inner (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (A : Set (Site d)) (R : ℝ) (hR : 0 < R)
    (x y : ProbePoint d S) :
    (taggedKernel u unit S R).modeKernel (spinMeasure (k:=k) A) x y =
      ⟪u x.1.val,u y.1.val⟫_ℂ * occupiedBandKernel A R x.2 y.2 := by
  rw [spinAmplitude_modeGram A u unit R hR.le,apertureBandKernel_eq_occupied A hR]

private theorem coeff_dual (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) (n : ℕ) :
    observationCoefficient u unit S Ω A R n = modeCoefficient u S Ω A R n := by
  let μ := probeMeasure S Ω
  let ν := spinMeasure (k:=k) A
  let K : Kernel (ProbePoint d S) (ApertureSite d k) := taggedKernel u unit S R
  let : IsFiniteMeasure μ := finite_probeMeasure_of_bounded S Ω hΩ
  let : IsFiniteMeasure ν := finite_spinMeasure (k:=k) hA
  obtain ⟨hL,hH,eqn⟩ := U22V.integrated_sampleDet_duality μ ν K.amp K.continuous.measurable
      K.norm_le n
  change Integrable (sampleDet (K.modeKernel ν) (n:=n)) _ at hL
  change Integrable (sampleDet (K.observationKernel μ) (n:=n)) _ at hH
  change (∫ x, sampleDet (K.modeKernel ν) (n:=n) x ∂Measure.pi (fun _ : Fin n => μ)) =
    ∫ y, sampleDet (K.observationKernel μ) (n:=n) y ∂Measure.pi (fun _ : Fin n => ν) at eqn
  unfold observationCoefficient modeCoefficient
  congr 1
  calc
    _ = (∫ y, sampleDet (K.observationKernel μ) (n:=n) y
        ∂Measure.pi (fun _ : Fin n => ν)).re := integral_re hH
    _ = (∫ p, sampleDet (K.modeKernel ν) (n:=n) p
        ∂Measure.pi (fun _ : Fin n => μ)).re := congrArg Complex.re eqn.symm
    _ = ∫ p, (sampleDet (K.modeKernel ν) (n:=n) p).re
        ∂Measure.pi (fun _ : Fin n => μ) := (integral_re hL).symm
    _ = _ := by
      have ag (x y : ProbePoint d S) := exact_mode_inner u unit S A R hR x y
      change (∫ p, (sampleDet ((taggedKernel u unit S R).modeKernel (spinMeasure (k:=k) A)) p).re
        ∂Measure.pi (fun _ : Fin n => probeMeasure S Ω)) = _
      simp only [sampleDet,ag]

private theorem coeff_finite_bound (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) (n : ℕ) :
    0 ≤ modeCoefficient u S Ω A R n ∧
    modeCoefficient u S Ω A R n ≤ (physicalTraceBudget S Ω A R)^n / n.factorial := by
  let μ := probeMeasure S Ω
  let μn := Measure.pi (fun _ : Fin n => μ)
  let c := (R/(2*Real.pi))^d
  let b := c * volume.real A
  let f := fun p : Fin n → ProbePoint d S =>
    sampleDet (fun x y : ProbePoint d S =>
      ⟪u x.1.val,u y.1.val⟫_ℂ * occupiedBandKernel A R x.2 y.2) p
  let : IsFiniteMeasure μ := finite_probeMeasure_of_bounded S Ω hΩ
  let : IsFiniteMeasure ((volume : Measure (Site d)).restrict A) := isFiniteMeasure_restrict.mpr hA
  have hc : 0 ≤ c := pow_nonneg (div_nonneg hR.le (by positivity)) _
  have hdet (p : Fin n → ProbePoint d S) : 0 ≤ f p ∧ ‖f p‖ ≤ b^n := by
    have h := U22V.spinBandMatrix_det_bounds ((volume : Measure (Site d)).restrict A)
      R c hc (fun i => (p i).2) (fun i => u (p i).1.val) (fun i => unit (p i).1.val)
    have ag (x y : Site d) := apertureBandKernel_eq_occupied A hR x y
    have eq : (U22V.spinBandMatrix ((volume : Measure (Site d)).restrict A) R c
      (fun i => (p i).2) (fun i => u (p i).1.val)).det = f p := by
      unfold f sampleDet
      congr 1
      ext i j
      simp only [U22V.spinBandMatrix,Matrix.of_apply]
      rw [← ag]
      rfl
    rw [eq] at h
    simpa only [b,Measure.real,Measure.restrict_apply_univ] using h
  have mass : μn.real univ = μ.real univ ^ n := by
    simp [μn,Measure.real,Measure.pi_univ,ENNReal.toReal_pow]
  change 0 ≤ (∫ p, (f p).re ∂μn) / n.factorial ∧
    (∫ p, (f p).re ∂μn) / n.factorial ≤ (b * μ.real univ)^n / n.factorial
  constructor
  · exact div_nonneg (integral_nonneg fun p => (Complex.nonneg_iff.mp (hdet
      p).1).1) (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hh := norm_integral_le_of_norm_le_const (μ:=μn) (f:=fun p => (f p).re) (C:=b^n)
      (Eventually.of_forall fun p => (Complex.abs_re_le_norm (f p)).trans (hdet p).2)
    rw [mass,← mul_pow] at hh
    exact (le_abs_self _).trans hh

/-- The two literal continuum kernels have the same determinant coefficients
at every order and the shared physical integrated-diagonal majorant. -/
theorem actual_determinant_coefficient_duality (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) (n : ℕ) :
    observationCoefficient u unit S Ω A R n = modeCoefficient u S Ω A R n ∧
    0 ≤ modeCoefficient u S Ω A R n ∧
    modeCoefficient u S Ω A R n ≤ (physicalTraceBudget S Ω A R)^n / n.factorial :=
  ⟨coeff_dual u unit S Ω A hΩ hA R hR n, coeff_finite_bound u unit S Ω A hΩ hA R hR n⟩

/-- Count-zero binding if the supplied *actual* count measure has the physical
factorial moments. This inverts moments; it does not construct the
arbitrary finite-tag quasi-free count measure or its Wick-law hypothesis. -/
theorem actual_mode_void_series_of_factorial_law (u : Tags m k) (unit : ∀ i, ‖u i‖ = 1)
    (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) (A : Set (Site d))
    (hΩ : ∀ i, Bornology.IsBounded (Ω i)) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 < R) (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hi : ∀ n, Integrable (fun j : ℕ => (j.choose n : ℝ)) ρ)
    (hm : ∀ n, countMoment ρ n = modeCoefficient u S Ω A R n) :
    HasSum (fun n => (-1:ℝ)^n * modeCoefficient u S Ω A R n) (ρ.real {0}) := by
  have h := fun n => coeff_finite_bound u unit S Ω A hΩ hA R hR n
  have hs := Summable.of_nonneg_of_le (fun n => (h n).1)
    (fun n => (h n).2) (Real.summable_pow_div_factorial (physicalTraceBudget S Ω A R))
  have hme : countMoment ρ = modeCoefficient u S Ω A R := funext hm
  have hsum : Summable (countMoment ρ) := hme.symm ▸ hs
  simpa only [hme] using U22V.countVoid_hasSum ρ hi hsum

end C182FiniteTag
