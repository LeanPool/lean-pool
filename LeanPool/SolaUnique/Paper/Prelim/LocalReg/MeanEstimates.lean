/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import Mathlib.MeasureTheory.Integral.Average
import LeanPool.SolaUnique.Library.Common.Potential.Supersolution
import LeanPool.SolaUnique.Library.Common.Potential.WeakGradientProduct
import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.EuclideanBalls

/-! # Local weak-solution sign and average estimates -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace PLaplace.Paper

/-- A weak solution is both a subsolution and a supersolution with a common gradient. -/
theorem solution_signs {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → ℝ} {hb : IsCenteredField Q p hp hpn b}
    (hΛ : 0 ≤ Λ) (hS : Positive.StructureOn Q p ν Λ b)
    (hw : IsLocalWeakSolution Q p hp hpn b hb h .eq) :
    ∃ G, Positive.IsSubsolution Q p b h G ∧ Positive.IsSupersolution Q p b h G := by
  obtain ⟨G, hG, heq⟩ := hw
  have hflux : MemLpLoc Q 1 le_rfl (fun x => b x (G x)) := by
    intro V hVc hVQ
    have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure hVc.measure_lt_top.ne)
    have hmem := (memLp_flux_on_compact hS hΛ hG.2.1 hVc hVQ).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    apply hmem.integrable
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p / (p - 1) by
      rw [le_div_iff₀ (by linarith)]
      linarith)
  exact ⟨G, ⟨by linarith, hG, fun φ hφ hc hs _ =>
    ⟨integrable_flux hflux hφ hc hs, (heq φ hφ hc hs).le⟩⟩,
    ⟨by linarith, hG, fun φ hφ hc hs _ =>
    ⟨integrable_flux hflux hφ hc hs, (heq φ hφ hc hs).ge⟩⟩⟩

/-- Control the average of a positive part on a subball by a larger nonnegative average. -/
theorem posPart_average_le {n : ℕ} {x z : Fin n → ℝ} {r s D : ℝ}
    {v f : (Fin n → ℝ) → ℝ}
    (hs : 0 < s) (hsub : (euclidBall z s : Set (Fin n → ℝ)) ⊆ euclidBall x r)
    (hvol : volume.real (euclidBall x r : Set (Fin n → ℝ)) =
      D * volume.real (euclidBall z s : Set (Fin n → ℝ)))
    (hv : IntegrableOn (fun y => max (v y) 0) (euclidBall z s : Set (Fin n → ℝ)))
    (hf : IntegrableOn f (euclidBall x r : Set (Fin n → ℝ)))
    (hf0 : ∀ y, 0 ≤ f y) (hle : ∀ y, max (v y) 0 ≤ f y) :
    (⨍ y in (euclidBall z s : Set (Fin n → ℝ)), max (v y) 0) ≤
      D * ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), f y := by
  have hsV : 0 < volume.real (euclidBall z s : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos (volume_euclidBall_ne_zero z hs)
      (volume_euclidBall_ne_top z s)
  have hrV : 0 < volume.real (euclidBall x r : Set (Fin n → ℝ)) :=
    hsV.trans_le (measureReal_mono hsub (volume_euclidBall_ne_top x r))
  have hi := (integral_mono hv (hf.mono_set hsub) hle).trans
    (setIntegral_mono_set hf (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hsub))
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hscale : D * (volume.real (euclidBall x r : Set (Fin n → ℝ)))⁻¹ =
      (volume.real (euclidBall z s : Set (Fin n → ℝ)))⁻¹ := by
    field_simp
    exact hvol.symm
  rw [← mul_assoc, hscale]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.2 hsV.le)

end PLaplace.Paper

end
