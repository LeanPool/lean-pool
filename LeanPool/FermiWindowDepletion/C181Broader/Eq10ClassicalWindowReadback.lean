/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalPlaneTraceHaar
public import LeanPool.C182DirectionalRank.C182TriadOp.HilbertSchmidt
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.FunProp

/-! Eq. (10), coefficient side: the actual inverse Fourier integral of the physical
frequency density, on the original Euclidean aperture, not a supplied synthesis map.
No Plancherel, count process, or spectral conclusion is assumed or asserted. -/
public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace C181Broader

/-- Exact positive-sign, cycle-frequency synthesis kernel at the manuscript normalization. -/
@[expose] def eq10PhysicalSynthesis (d : ℕ) :
    C182TriadOp.Kernel (PhysicalSpace d) (PhysicalSpace d) where
  amp p x := Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I)
  continuous := by
    change Continuous (fun q : PhysicalSpace d × PhysicalSpace d =>
      Complex.exp (↑(2 * Real.pi * inner ℝ q.1 q.2) * Complex.I))
    fun_prop
  cap := 1
  cap_nonneg := zero_le_one
  norm_le p x := (Complex.norm_exp_ofReal_mul_I _).le

/-- An L² density on the literal finite cycle band is L¹ on the full plane. -/
theorem eq10Supported_integrable {d : ℕ} {F : Set (PhysicalSpace d)}
    (hF : MeasurableSet F) [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    (f : PhysicalL2 d) (hz : ∀ᵐ p ∂volume, p ∉ eq10CycleBand F → f p = 0) :
    Integrable (⇑f) volume := by
  let Q := eq10CycleBand F
  have hcut : Q.indicator (⇑f) =ᵐ[volume] (f : PhysicalSpace d → ℂ) := by
    filter_upwards [hz] with p hp
    by_cases hs : p ∈ Q
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs, hp hs]
  exact ((integrable_indicator_iff (eq10CycleBand_measurable_native hF)).2
    (((Lp.memLp f).restrict Q).integrable (by norm_num))).congr hcut

/-- On the actual window, the archived HS operator applied to the frequency restriction
agrees a.e. with the *ordinary full-plane inverse Fourier transform* of the global
supported coefficient. The closed-world kernel, sign and factor are specified above. -/
theorem eq10Supported_inverse_readback {d : ℕ} {F : Set (PhysicalSpace d)}
    (hF : MeasurableSet F) (H : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict H)] (f : PhysicalL2 d)
    (hz : ∀ᵐ p ∂volume, p ∉ eq10CycleBand F → f p = 0) :
    ⇑((eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F)) (volume.restrict H)
      (LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 (eq10CycleBand F) f)) =ᵐ[volume.restrict H]
      (𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) := by
  let Q := eq10CycleBand F
  let K := eq10PhysicalSynthesis d
  let w := LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Q f
  have pf : ⇑w =ᵐ[volume.restrict Q] f := LpToLpRestrictCLM_coeFn ℂ Q f
  apply (K.operator_rep (ν := volume.restrict H) w).trans
  apply Eventually.of_forall
  intro x
  symm
  rw [Real.fourierInv_eq', C182TriadOp.Kernel.form]
  change (∫ p, K.amp p x * f p) = ∫ p in Q, K.amp p x * w p
  calc
    _ = ∫ p, Q.indicator (fun t => K.amp t x * f t) p := by
      apply integral_congr_ae
      filter_upwards [hz] with p hp
      by_cases h : p ∈ Q
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hp h, mul_zero]
    _ = ∫ p in Q, K.amp p x * f p := integral_indicator (eq10CycleBand_measurable_native hF)
    _ = _ := integral_congr_ae (pf.mono (fun p hp => congrArg (K.amp p x * ·) hp.symm))

private theorem support_orthonormal_restrict {d : ℕ} {Q : Set (PhysicalSpace d)}
    (hQ : MeasurableSet Q) {I : Type*} (f : I → PhysicalL2 d) (hf : Orthonormal ℂ f)
    (hz : ∀ i, ∀ᵐ p ∂volume, p ∉ Q → f i p = 0) :
    Orthonormal ℂ (fun i => LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Q (f i)) := by
  classical
  let w (i : I) := LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Q (f i)
  have pw (i : I) : ⇑(w i) =ᵐ[volume.restrict Q] f i := LpToLpRestrictCLM_coeFn ℂ Q (f i)
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [← orthonormal_iff_ite.mp hf i j]
  change ⟪w i, w j⟫_ℂ = ⟪f i, f j⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ p in Q, ⟪f i p, f j p⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [pw i, pw j] with p hi hj
      rw [hi, hj]
    _ = ∫ p, Q.indicator (fun x => ⟪f i x, f j x⟫_ℂ) p := (integral_indicator hQ).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hz i] with p hi
      by_cases hp : p ∈ Q
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp, hi hp, inner_zero_left]

private theorem read_sq {d : ℕ} {μ : Measure (PhysicalSpace d)}
    (v : Lp ℂ 2 μ) {f : PhysicalSpace d → ℂ} (hf : ⇑v =ᵐ[μ] f) :
    ‖v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- Physical trace budget for actual synthesized wave fields on the actual dilated
aperture. The only family premises are global frequency orthonormality and support
on the manuscript angular body's literal cycle preimage. -/
theorem eq10Supported_inverse_traceBudget_dilated {d : ℕ} {A F : Set (PhysicalSpace d)}
    {R : ℝ} (hR : 0 ≤ R) (hF : MeasurableSet F)
    (fF : volume (eq10CycleBand F) ≠ ⊤) (fA : volume (R • A) ≠ ⊤)
    {I : Type*} (f : I → PhysicalL2 d) (hf : Orthonormal ℂ f)
    (hz : ∀ i, ∀ᵐ p ∂volume, p ∉ eq10CycleBand F → f i p = 0) (s : Finset I) :
    (∑ i ∈ s, ∫ x in R • A, ‖(𝓕⁻ (⇑(f i)) : PhysicalSpace d → ℂ) x‖ ^ 2) ≤
      (volume.real A * volume.real F / (2 * Real.pi)^d) * R^d := by
  let Q := eq10CycleBand F
  let H := R • A
  let K := eq10PhysicalSynthesis d
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr fF
  let : IsFiniteMeasure (volume.restrict H) := isFiniteMeasure_restrict.mpr fA
  let w (i : I) := LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Q (f i)
  have hw : Orthonormal ℂ w := support_orthonormal_restrict (eq10CycleBand_measurable_native hF)
    f hf hz
  have hB := K.finite_HS_energy (μ := volume.restrict Q) (ν := volume.restrict H) w hw s
  calc
    _ = ∑ i ∈ s, ‖K.operator (volume.restrict Q) (volume.restrict H) (w i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (read_sq _ (eq10Supported_inverse_readback hF H (f i) (hz i))).symm
    _ ≤ _ := hB
    _ = _ := by
      have one (p x : PhysicalSpace d) : ‖K.amp p x‖ ^ 2 = 1 := by
        change ‖Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I)‖ ^ 2 = 1
        rw [Complex.norm_exp_ofReal_mul_I, one_pow]
      simp_rw [one]
      simp only [integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        Measure.restrict_apply_univ, mul_one]
      change volume.real H * volume.real Q = _
      exact eq10CycleBand_dilatedHaarProduct A F hR

end C181Broader
