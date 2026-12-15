/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fixed-exponent likelihood multiplier estimates -/

@[expose] public section

namespace C173.Call26

open Filter MeasureTheory
open scoped Topology

variable {Ω I : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {l : Filter I} [l.IsCountablyGenerated]

/-- Bounded multipliers convergent in measure act strongly on one
fixed L² element. This is the only product limit used in the good-set
transfer. In the application m is the truncated reciprocal of the sum
of the nonnegative roots and c is 1/2. -/
theorem bounded_multiplier_sq_integral_tendsto
    {m : I → Ω → ℝ} {q : Ω → ℝ} {c M : ℝ}
    (hq : MemLp q 2 Q) (hm : ∀ t, AEMeasurable (m t) Q)
    (hbound : ∀ t, ∀ᵐ w ∂Q, |m t w - c| ≤ M)
    (hlim : TendstoInMeasure Q m l (fun _ ↦ c)) :
    Tendsto (fun t ↦ ∫ w, ((m t w-c)*q w)^2 ∂Q) l (𝓝 0) := by
  refine Filter.tendsto_of_subseq_tendsto (fun ns hns ↦ ?_)
  obtain ⟨ms, _, hms⟩ := (hlim.comp hns).exists_seq_tendsto_ae
  let F (n : ℕ) (w : Ω) : ℝ := ((m (ns (ms n)) w - c) * q w)^2
  have hF (n : ℕ) : AEStronglyMeasurable (F n) Q := by
    have hf : AEMeasurable (F n) Q :=
      (((hm (ns (ms n))).sub aemeasurable_const).mul hq.aemeasurable).pow_const 2
    exact hf.aestronglyMeasurable
  have hdom : Integrable (fun w ↦ M^2 * q w^2) Q :=
    hq.integrable_sq.const_mul (M^2)
  have hle (n : ℕ) : ∀ᵐ w ∂Q, ‖F n w‖ ≤ M^2 * q w^2 := by
    filter_upwards [hbound (ns (ms n))] with w hw
    have hM : 0 ≤ M := (abs_nonneg _).trans hw
    have hs : (m (ns (ms n)) w-c)^2 ≤ M^2 := by
      rw [← sq_abs (m (ns (ms n)) w-c)]
      exact (sq_le_sq₀ (abs_nonneg _) hM).2 hw
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have hpt : ∀ᵐ w ∂Q, Tendsto (fun n ↦ F n w) atTop (𝓝 0) := by
    filter_upwards [hms] with w hw
    dsimp only [Function.comp_apply] at hw
    have hh := (((hw.sub (tendsto_const_nhds (x := c))).mul
      (tendsto_const_nhds (x := q w))).pow 2)
    simpa [F] using hh
  refine ⟨ms, ?_⟩
  simpa only [integral_zero, F] using
    (tendsto_integral_of_dominated_convergence (fun w ↦ M^2 * q w^2)
      hF hdom hle (f := fun _ ↦ 0) hpt)

end C173.Call26
