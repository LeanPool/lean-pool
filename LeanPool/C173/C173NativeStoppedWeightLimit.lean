/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeStoppedLogLimit

/-! # Convergence of native stopped exponential weights -/

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology ENNReal

namespace C173

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The continuum density with the native Gibbs normalizer and first radius
stop. Its normalization and law are separate assertions. -/
def nativeStoppedWeight (path : GibbsQuarticPath P K 0 0 T) (u R τ : ℝ) (w : Ω) : ℝ :=
  (gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
    Real.exp (nativeStoppedAction path u R τ w)

/-- The real values of the exact finite-grid likelihood converge in measure
to the physical stopped density with its actual Gibbs normalizer. -/
theorem native_stopped_weight_tendstoInMeasure [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K 0 0 T) (hT : 0 < T) (u R : ℝ) (hR : 0 ≤ R)
    {τ : ℝ} (hτ : 0 < τ) {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun a w ↦
      (Call01.gridWeight (Call11.initialWeight path u) (fun j ↦ t a (j + 1) - t a j)
        (fun j ↦ Call11.stoppedHeight path u R τ (t a j) (t a j).coe_nonneg)
        (fun j ↦ Call01.rawIncrement path (t a j) (t a (j + 1))) (n a) w).toReal)
      atTop (nativeStoppedWeight path u R τ) := by
  let c := gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T
  have hn (v : ι → ℝ) : 0 ≤ gibbsNormalizer v 0 K T :=
    integral_nonneg (fun _ ↦ Real.exp_nonneg _)
  have hc : 0 ≤ c := div_nonneg (hn _) (hn _)
  have hlog := native_stopped_log_tendstoInMeasure path hT u R hR hτ ht h0 hend hδ hm hlim
  have hcast (a : ℕ) (w : Ω) :
      (Call01.gridWeight (Call11.initialWeight path u) (fun j ↦ t a (j + 1) - t a j)
        (fun j ↦ Call11.stoppedHeight path u R τ (t a j) (t a j).coe_nonneg)
        (fun j ↦ Call01.rawIncrement path (t a j) (t a (j + 1))) (n a) w).toReal =
      c * Real.exp (nativeStoppedLog path u R τ (t a) (n a) w) := by
    rw [nativeStoppedWeight_eq_exp, ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_nonneg _))]
  simp only [hcast]
  have hf (a : ℕ) :
      AEStronglyMeasurable (fun w ↦ c * Real.exp (nativeStoppedLog path u R τ (t a) (n a) w)) P :=
    (aemeasurable_const.mul (Real.continuous_exp.measurable.comp_aemeasurable
      (nativeStoppedLog_aemeasurable path u R τ (t a) (n a)))).aestronglyMeasurable
  rw [exists_seq_tendstoInMeasure_atTop_iff hf]
  intro q hq
  obtain ⟨r, hr, he⟩ := (hlog.comp hq.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨r, hr, he.mono (fun _ hw ↦
    (tendsto_const_nhds (x := c)).mul (Real.continuous_exp.continuousAt.tendsto.comp hw))⟩

end
end C173
