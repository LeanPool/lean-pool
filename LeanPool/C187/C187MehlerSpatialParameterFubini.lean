/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerRoughResponse

/-! # Mehler spatial parameter Fubini -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

noncomputable section

/-- The fixed-time signed Gaussian jet can be integrated jointly with a finite
measure of compactly ranging centers, against the original rough Kato field. -/
theorem integrable_signedMehlerJet_compact_parameters {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (k : ℕ)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (a : A → KatoPlane) (ha : Measurable a) (B : ℝ)
    (hmem : ∀ᵐ u ∂μ, ‖a u‖ ≤ B) :
    Integrable (fun x : A × KatoPlane => signedMehlerJetPositive ωx ωy k t (a x.1) x.2 * w x.2)
      (μ.prod volume) := by
  let F (x : A × KatoPlane) := signedMehlerJetPositive ωx ωy k t (a x.1) x.2 * w x.2
  have he : Measurable (fun x : A × KatoPlane => ((t, a x.1), x.2)) :=
    (measurable_const.prodMk (ha.comp measurable_fst)).prodMk measurable_snd
  have hF : Measurable F :=
    ((measurable_signedMehlerJetPositive hx hy k).comp he).mul (hw.comp measurable_snd)
  obtain ⟨S, hS, C, hC, hEnv⟩ := mehler_mixed_derivative_compact_gaussian_envelope k hx hy ht B
  obtain ⟨B', hB', hHeat⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hS
  have hM : Measurable (fun p : KatoPlane => relativeHeat S (-p) * ENNReal.ofReal |w p|) := by
    unfold relativeHeat
    fun_prop
  have hG : (∫⁻ p, relativeHeat S (-p) * ENNReal.ofReal |w p|) ≤ B' := by
    simpa only [pairHeatAverage, zero_sub] using hHeat S le_rfl 0
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hF.eNorm.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => C*B') ?_).trans_lt ?_
  · filter_upwards [hmem] with u hu
    calc
      _ ≤ ∫⁻ p, C * (relativeHeat S (-p) * ENNReal.ofReal |w p|) := by
        refine lintegral_mono fun p => ?_
        rw [Real.eNorm_eq_ofReal_abs]
        change ENNReal.ofReal |signedMehlerJetPositive ωx ωy k t (a u) p * w p| ≤ _
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc]
        simp only [signedMehlerJetPositive, ite_eq_left ht, signedMehlerJet]
        exact mul_le_mul_left (hEnv t le_rfl (a u) p hu) _
      _ ≤ C * B' := by rw [lintegral_const_mul C hM]; exact mul_le_mul_right hG C
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hB') (measure_lt_top μ univ)

end

end C187.PassB
