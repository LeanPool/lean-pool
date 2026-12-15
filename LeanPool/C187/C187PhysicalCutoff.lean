/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalTails

/-! Double cutoff approximation on the physical form domain. -/

@[expose] public section

open MeasureTheory Set FourierTransform
open scoped ENNReal FourierTransform

namespace C187.PassB

variable {N M : ℕ}

/-- Complex square-integrable states on the labeled configuration space. -/
noncomputable abbrev WindowConfigurationL2 (N M : ℕ) :=
  Lp ℂ 2 (volume : Measure (Configuration N M))

/-- Sharp measurable position or frequency window on the same physical L² space. -/
noncomputable def configurationCutoff {s : Set (Configuration N M)} (hs : MeasurableSet s)
    (u : WindowConfigurationL2 N M) : WindowConfigurationL2 N M :=
  ((Lp.memLp u).indicator hs.nullMeasurableSet).toLp (s.indicator u)

theorem configurationCutoff_ae {s : Set (Configuration N M)} (hs : MeasurableSet s)
    (u : WindowConfigurationL2 N M) :
    configurationCutoff hs u =ᵐ[volume] s.indicator u :=
  MemLp.coeFn_toLp _

private theorem norm_configurationCutoff_le {s : Set (Configuration N M)}
    (hs : MeasurableSet s) (u : WindowConfigurationL2 N M) :
    ‖configurationCutoff hs u‖ ≤ ‖u‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg u), ofReal_norm, ofReal_norm,
    Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (configurationCutoff_ae hs u)]
  exact eLpNorm_indicator_le _ hs.nullMeasurableSet

private theorem configurationCutoff_sub {s : Set (Configuration N M)} (hs : MeasurableSet s)
    (u v : WindowConfigurationL2 N M) :
    configurationCutoff hs u - configurationCutoff hs v = configurationCutoff hs (u - v) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (configurationCutoff hs u) (configurationCutoff hs v),
    configurationCutoff_ae hs u, configurationCutoff_ae hs v,
    configurationCutoff_ae hs (u - v), Lp.coeFn_sub u v] with x hd hu hv huv hsub
  by_cases hxs : x ∈ s <;> simp_all [Pi.sub_apply]

private theorem sub_configurationCutoff {s : Set (Configuration N M)} (hs : MeasurableSet s)
    (u : WindowConfigurationL2 N M) :
    u - configurationCutoff hs u = configurationCutoff hs.compl u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub u (configurationCutoff hs u), configurationCutoff_ae hs u,
    configurationCutoff_ae hs.compl u] with x hd hu hv
  by_cases hxs : x ∈ s <;> simp_all [Pi.sub_apply]

private theorem norm_sq_configurationCutoff {s : Set (Configuration N M)} (hs : MeasurableSet s)
    (u : WindowConfigurationL2 N M) :
    ENNReal.ofReal (‖configurationCutoff hs u‖ ^ 2) = ∫⁻ x in s, ‖u x‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def,
    eLpNorm_congr_ae (configurationCutoff_ae hs u),
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict s) (p := 2)
    (by norm_num) (Lp.aestronglyMeasurable u).restrict
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ← Nat.cast_ofNat (R := ℝ),
    ENNReal.rpow_natCast] using h

private theorem norm_configurationCutoff_le_sqrt {s : Set (Configuration N M)}
    (hs : MeasurableSet s)
    (u : WindowConfigurationL2 N M) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ x in s, ‖u x‖ₑ ^ 2) ≤ ENNReal.ofReal B) :
    ‖configurationCutoff hs u‖ ≤ Real.sqrt B := by
  rw [← norm_sq_configurationCutoff hs u, ENNReal.ofReal_le_ofReal_iff hB] at h
  exact Real.le_sqrt_of_sq_le h

theorem measurableSet_configurationWindow (R : ℝ) :
    MeasurableSet {x : Configuration N M | ‖x‖ ≤ R} :=
  measurableSet_le continuous_norm.measurable continuous_const.measurable

/-- Apply the frequency cutoff first and restrict the inverse Fourier transform in position. -/
noncomputable def configurationDoubleCutoff (R S : ℝ) (u : WindowConfigurationL2 N M) :
    WindowConfigurationL2 N M :=
  configurationCutoff (measurableSet_configurationWindow R)
    (𝓕⁻ (configurationCutoff (measurableSet_configurationWindow S) (𝓕 u)))

/-- Both sharp windows approximate the physical embedding with a uniform error bound
on each energy sublevel. -/
theorem physical_doubleCutoff_error {ωx ωy : ℝ} {z : OscillatorGraphSpace N M}
    (hz : z ∈ oscillatorGraph ωx ωy) (hx : 0 < ωx) (hy : 0 < ωy)
    {R S B : ℝ} (hR : 0 < R) (hS : 0 < S) (hB : 0 ≤ B)
    (henergy : oscillatorGraphEnergy z ≤ B) :
    let u := complexifyL2 (Lp.memLp z.1)
    ‖u - configurationDoubleCutoff R S u‖ ≤
      Real.sqrt (2 / ((min ωx ωy) ^ 2 * R ^ 2) * B) +
        Real.sqrt ((2 * Real.pi ^ 2 * S ^ 2)⁻¹ * B) := by
  let u := complexifyL2 (Lp.memLp z.1)
  change ‖u - configurationDoubleCutoff R S u‖ ≤ _
  let hP := measurableSet_configurationWindow (N := N) (M := M) R
  let hQ := measurableSet_configurationWindow (N := N) (M := M) S
  let v := 𝓕⁻ (configurationCutoff hQ (𝓕 u))
  have hgrad : 0 ≤ (1 / 2) * ∑ i, ‖z.2.1 i‖ ^ 2 := by positivity
  have htrap : 0 ≤ ‖z.2.2‖ ^ 2 := sq_nonneg _
  have hmass : 0 ≤ ‖z.1‖ ^ 2 := sq_nonneg _
  unfold oscillatorGraphEnergy at henergy
  have hPB : ‖u - configurationCutoff hP u‖ ≤
      Real.sqrt (2 / ((min ωx ωy) ^ 2 * R ^ 2) * B) := by
    rw [sub_configurationCutoff]
    apply norm_configurationCutoff_le_sqrt _ _ (by positivity)
    have hEq : (∫⁻ x in {x : Configuration N M | ‖x‖ ≤ R}ᶜ, ‖u x‖ₑ ^ 2) =
        ∫⁻ x in {x : Configuration N M | R < ‖x‖}, ‖z.1 x‖ₑ ^ 2 := by
      simp only [Set.compl_ofPred, not_le]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (ae_complexifyL2 (Lp.memLp z.1))] with x h
      change u x = (z.1 x : ℂ) at h
      rw [h, ← ofReal_norm, Complex.norm_real, ofReal_norm]
    rw [hEq]
    refine (physical_position_tail hz hx hy hR).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / ((min ωx ωy) ^ 2 * R ^ 2))]
    gcongr
    linarith
  have hQB : ‖𝓕 u - configurationCutoff hQ (𝓕 u)‖ ≤
      Real.sqrt ((2 * Real.pi ^ 2 * S ^ 2)⁻¹ * B) := by
    rw [sub_configurationCutoff]
    apply norm_configurationCutoff_le_sqrt _ _ (by positivity)
    simp only [Set.compl_ofPred, not_le]
    refine (physical_frequency_tail hz hS).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * Real.pi ^ 2 * S ^ 2)⁻¹)]
    gcongr
    linarith
  have hInv : ‖u - v‖ = ‖𝓕 u - configurationCutoff hQ (𝓕 u)‖ := by
    rw [← Lp.norm_fourier_eq (u - v), fourier_sub]
    simp [v]
  change ‖u - configurationCutoff hP v‖ ≤ _
  calc
    _ = ‖(u - configurationCutoff hP u) +
        (configurationCutoff hP u - configurationCutoff hP v)‖ := by
          congr 1
          abel
    _ ≤ ‖u - configurationCutoff hP u‖ +
        ‖configurationCutoff hP u - configurationCutoff hP v‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [configurationCutoff_sub]
      exact add_le_add hPB ((norm_configurationCutoff_le hP (u - v)).trans (hInv ▸ hQB))


end C187.PassB

end
