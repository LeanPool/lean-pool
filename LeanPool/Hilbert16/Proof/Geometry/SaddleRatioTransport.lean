/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles

/-! # Positive scaling of a saddle first jet preserves its forward ratio

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232–237.
DAG node: `G05_SaddleRatioTransport`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.InvariantSaddles

/-- A zero-preserving positive multiple of a saddle derivative has the same forward ratio.
Source: §2.3, lines 232–237. Keep the conjugating coordinates, multiply both positive
rates by h, and cancel h in their quotient. This is a statement about first jets;
the two vector fields need not be equal away from the equilibrium. -/
theorem HasForwardSaddleRatio.of_positive_jet
    {V W : (ℝ × ℝ) → ℝ × ℝ} {p : ℝ × ℝ} {ν h : ℝ}
    (hV : HasForwardSaddleRatio V p ν) (hW : W p = 0) (hh : 0 < h)
    (hD : fderiv ℝ W p = h • fderiv ℝ V p) : HasForwardSaddleRatio W p ν := by
  obtain ⟨_, μ, rate, P, hμ, hr, hν, hP⟩ := hV
  refine ⟨hW, h * μ, h * rate, P, mul_pos hh hμ, mul_pos hh hr, ?_, ?_⟩
  · simpa only [mul_div_mul_left _ _ hh.ne'] using hν
  · intro z
    rw [hD, smul_apply, map_smul, hP]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

end Hilbert16.InvariantSaddles
