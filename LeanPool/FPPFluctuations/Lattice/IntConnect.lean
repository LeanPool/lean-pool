/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing

/-!
# Free connections at the intrinsic scale

Specialize the two-sided free cap estimate of `intrinsic.tex` to the natural
fluctuation scale and its square, and express the tail in passage-time units.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

/-- The simultaneous free connection tail at the natural longitudinal and transverse scales. -/
theorem int_free_connect_at_scaleR_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_free_connect :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
            0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1
              n t ≤ K * q →
            (n : ℝ) * secondDiff μ t (w / n) = q →
            ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
                ENNReal.ofReal (C * Real.exp (-v)))
    (h_int_envelope_le_scaleR :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
          envelopeB μ (1 / 10) 1 s t ≤
            C * scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
        ∀ n : ℕ, n₀ ≤ n → ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
          let q := scaleR μ n t
          let w := q ^ 2
          let b := symmSecant μ t (w / n)
          P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
            |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
            (C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
              (passageTime ω x (x + d) : ℝ) - scLinear μ t b d ∨
              C * a ^ (1 / 10 : ℝ) * v ^ 2 * q <
                (passageTime ω (x - d) x : ℝ) - scLinear μ t b d)} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨D, _, hcompare⟩ := h_int_envelope_le_scaleR F hexp hatom P hP μ hμ
  let K := max 1 D
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨C, θ, hC, hθ, hθ', hconnect⟩ :=
    h_int_free_connect F hexp hatom P hP μ hμ K hK
  refine ⟨C, θ, hC, hθ, hθ', ?_⟩
  intro a ha ha₁
  obtain ⟨n₀, hn₀, hcap⟩ := hconnect a ha ha₁
  refine ⟨n₀, hn₀, ?_⟩
  intro t ht n hn x v hv
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn₀.trans hn
  let q := scaleR μ n t
  obtain ⟨hq, hwidth⟩ := scaleR_spec μ (zero_lt_one.trans_le hnR) t
  have hlow : q ≤ envelopeB μ (1 / 10) 1 n t := by
    simpa only [scaleRA_one] using
      scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one hnR t
  have hupper : q ≤ K * envelopeB μ (1 / 10) 1 n t :=
    hlow.trans (le_mul_of_one_le_left (hq.le.trans hlow) hK)
  have hlower : envelopeB μ (1 / 10) 1 n t ≤ K * q :=
    (hcompare t ht n hnR).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)
  have hcap' := hcap t ht n hn q (q ^ 2) hq (pow_pos hq _) le_rfl hupper hlower hwidth x v hv
  refine (measure_mono ?_).trans hcap'
  rintro ω ⟨d, hd₁, hd₂, hbad⟩
  refine ⟨d, hd₁, hd₂, ?_⟩
  simpa only [intFreeCost, add_sub_cancel_left, sub_sub_cancel, q, lt_div_iff₀ hq] using hbad

end FPPLattice
