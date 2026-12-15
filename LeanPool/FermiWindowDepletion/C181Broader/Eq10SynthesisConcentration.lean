/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10GlobalInversePlancherel
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ClassicalWindowReadback
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Concentration of the exact archived positive-sign Fourier-window kernel, on the
actual angular cycle band and continuum aperture. Strengthens the HS trace bound by
identifying the missing norm of each supported coefficient as its exact exterior field
energy. Does not assume an aperture norm cap or a nominal prior band equivalence. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform InnerProductSpace Pointwise
namespace C181Broader

private theorem density_sq {d : ℕ} {μ : Measure (PhysicalSpace d)} (v : Lp ℂ 2 μ)
    {g : PhysicalSpace d → ℂ} (h : ⇑v =ᵐ[μ] g) : ‖v‖^2 = ∫ x, ‖g x‖^2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- An arbitrary L² coefficient on the finite frequency set is automatically normalized
by zero extension. Every unit of mass not seen by the window lies in its actual exterior. -/
theorem eq10Synthesis_exact_exterior_defect {d : ℕ} {F H : Set (PhysicalSpace d)}
    (hF : MeasurableSet F) (hH : MeasurableSet H)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict H)]
    (w : Lp ℂ 2 (volume.restrict (eq10CycleBand F))) :
    ‖w‖^2 - ‖(eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict H) w‖^2 =
    ∫ x in Hᶜ, ‖(𝓕⁻ ((eq10CycleBand F).indicator (⇑w)) : PhysicalSpace d → ℂ) x‖^2 := by
  let Q := eq10CycleBand F
  have hQ : MeasurableSet Q := eq10CycleBand_measurable_native hF
  let q := Q.indicator (⇑w)
  have qm : MemLp q 2 volume := (memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr (Lp.memLp
    w)
  let f := qm.toLp q
  have fq : ⇑f =ᵐ[volume] q := qm.coeFn_toLp
  have fz : ∀ᵐ x ∂volume, x ∉ Q → f x = 0 := by
    filter_upwards [fq] with x hx
    exact fun hn => hx.trans (indicator_of_notMem hn _)
  have fr : LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Q f = w := by
    apply Lp.ext
    apply (LpToLpRestrictCLM_coeFn ℂ Q f).trans
    filter_upwards [ae_restrict_of_ae fq, ae_restrict_mem hQ] with x hx hs
    exact hx.trans (indicator_of_mem hs _)
  have nf : ‖f‖ = ‖w‖ := by
    change ‖qm.toLp q‖ = ‖w‖
    rw [Lp.norm_toLp, Lp.norm_def w]
    exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet)
  let g := (𝓕⁻ q : PhysicalSpace d → ℂ)
  have gh (x : PhysicalSpace d) : (𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) x = g x := by
    change (𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) x = (𝓕⁻ q : PhysicalSpace d → ℂ) x
    rw [Real.fourierInv_eq', Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards [fq] with p hp
    rw [hp]
  have gm := eq10Classical_inverse_global_mass f (eq10Supported_integrable hF f fz)
  have gi : Integrable (fun x => ‖g x‖^2) := by
    have h := (memLp_two_iff_integrable_sq_norm gm.1.aestronglyMeasurable).mp gm.1
    exact h.congr (Eventually.of_forall (fun x => congrArg (fun z : ℂ => ‖z‖^2) (gh x)))
  have full : (∫ x, ‖g x‖^2) = ‖w‖^2 := by
    rw [← nf, ← gm.2]
    exact integral_congr_ae (Eventually.of_forall (fun x => congrArg (fun z : ℂ => ‖z‖^2) (gh
      x).symm))
  have read := eq10Supported_inverse_readback hF H f fz
  rw [fr] at read
  have seen := density_sq _ (read.trans (Eventually.of_forall gh))
  have both := integral_add_compl hH gi
  change ‖w‖^2 - _ = ∫ x in Hᶜ, ‖g x‖^2
  rw [seen, ← full, ← both]
  ring

/-- The normalization cap for the true aperture-kernel contraction, not a submitted
input hypothesis to a Fredholm/spectral statement. -/
theorem eq10Synthesis_opNorm_le_one {d : ℕ} {F H : Set (PhysicalSpace d)}
    (hF : MeasurableSet F) (hH : MeasurableSet H)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict H)] :
    ‖(eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F)) (volume.restrict H)‖
      ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply sub_nonneg.mp
  rw [eq10Synthesis_exact_exterior_defect hF hH w]
  exact integral_nonneg fun _ => sq_nonneg _

end C181Broader
