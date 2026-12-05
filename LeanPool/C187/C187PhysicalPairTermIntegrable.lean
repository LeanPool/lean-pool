/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11ConfigurationEnvelope
public import LeanPool.C187.C187Eq11FreePairIntegrability
public import LeanPool.C187.C187ProtectedPhysicalPath
public import LeanPool.C187.C187SlaterBounded

/-! # Physical pair term integrable -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace C187.PassB

noncomputable section

variable {N M : ℕ}
local notation "X" => Configuration N M
local notation "Z" => KatoConfiguration (N + M)
local notation "I" => Fin (N + M)

private theorem integrable_pairTerm_configFreeLaw {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (p q : I) (hpq : p ≠ q) {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : Z => w (z p - z q)) (configFreeLaw 0 s.toNNReal) := by
  have hp : Measurable (fun z : Z => z p) := measurable_pi_apply p
  have hq : Measurable (fun z : Z => z q) := measurable_pi_apply q
  have hm := hw.comp (hp.sub hq)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [configFreeLaw_pairHeatAverage hw (0 : Z) hs hpq]
  obtain ⟨B, hB, hbound⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hs
  exact (hbound s le_rfl _).trans_lt hB

attribute [local irreducible] configFreeLaw configFreeDensity in
theorem integrable_centerDensity_abs_pairTerm {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (p q : I) (hpq : p ≠ q) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y : X => centerConfigurationDensity s y *
      |w (labeledPositions y p - labeledPositions y q)|) := by
  let d : Z → ℝ≥0∞ := configFreeDensity s 0
  have hparam : Measurable (fun a : Z => (s, ((0 : Z), a))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hd : Measurable d := (measurable_configFreeDensity (N + M)).comp hparam
  have hdt : ∀ᵐ y ∂(volume : Measure Z), d y < ∞ :=
    ae_of_all _ (fun _ => by unfold d configFreeDensity; exact ENNReal.ofReal_lt_top)
  have hi := integrable_pairTerm_configFreeLaw hw hKato p q hpq hs
  rw [configFreeLaw_eq_density _ hs] at hi
  have hDensity := ((integrable_withDensity_iff_integrable_smul' hd hdt).mp hi).abs
  have h := (measurePreserving_labeledPositions (N := N)
      (M := M)).integrable_comp_of_integrable hDensity
  simpa only [Function.comp_def, smul_eq_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    centerConfigurationDensity, d] using h

/-- Each actual physical pair contribution is absolutely integrable at a fixed positive time. -/
theorem integrable_physicalMehler_pairTerm {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (p q : I) (hpq : p ≠ q) (x : X) :
    Integrable (fun y : X => configurationHarmonicMehler ωx ωy t x y *
      (w (labeledPositions y p - labeledPositions y q) * zeroCouplingWavefunction ωx ωy y)) := by
  obtain ⟨B, hB, hground⟩ := exists_abs_bound_zeroCouplingWavefunction (N := N) (M := M) hx hy
  obtain ⟨S, C, hS, hC, hK⟩ :=
    configurationHarmonicMehler_centerDensity_bound (N := N) (M := M) hx hy ht
  let G (y : X) := centerConfigurationDensity S y
  let W (y : X) := w (labeledPositions y p - labeledPositions y q)
  have hW : Measurable W :=
    hw.comp (((measurable_pi_apply p).comp continuous_labeledPositions.measurable).sub
      ((measurable_pi_apply q).comp continuous_labeledPositions.measurable))
  have hDomInt := (integrable_centerDensity_abs_pairTerm (N := N) (M := M)
    hw hKato p q hpq hS).const_mul (C * B * G x)
  apply hDomInt.mono'
    ((continuous_configurationHarmonicMehler_right ωx ωy t x).aestronglyMeasurable.mul
      (hW.aestronglyMeasurable.mul (continuous_zeroCouplingWavefunction N M
          ωx ωy).aestronglyMeasurable))
  refine ae_of_all _ fun y => ?_
  change ‖configurationHarmonicMehler ωx ωy t x y * (W y * zeroCouplingWavefunction ωx ωy y)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (configurationHarmonicMehler_nonneg _ _
      _ _ _)]
  calc
    _ ≤ (C * (G x * G y)) * (|W y| * B) :=
      mul_le_mul (hK x y) (mul_le_mul_of_nonneg_left (hground y) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg hC (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
    _ = _ := by change _ = (C * B * G x) * (G y * |W y|); ring

end

end C187.PassB
