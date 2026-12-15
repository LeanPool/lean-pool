/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApTight.Kernel
import LeanPool.FPPFluctuations.Lattice.ApTight.Local
import LeanPool.FPPFluctuations.Lattice.Dirs.StripApprox

/-! Compact strip approximation from the single-pair estimate (aperture.tex, lines 482–487). -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- Strip approximation in the entire bounded endpoint window. -/
theorem apertureRecord_stripKernel_close (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    Tendsto (fun j => let c := S.chart hQ j
      P {ω | ∃ i k : ℤ, |(c.coords μ (vtx 0 i)).2| ≤ B ∧
        |(c.coords μ (vtx (N j) k)).2| ≤ B ∧
        (((c.freeKernel μ (N j) ω i k + ε : ℝ) : EReal) < c.stripKernel μ (N j) ω i k)})
      atTop (𝓝 0) :=
  apertureRecord_stripKernel_close_of_inputs
    exists_measure_stripTime_gt_passageTime_add_le_of_bounds
    F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN B ε hB hε

end FPPLattice
