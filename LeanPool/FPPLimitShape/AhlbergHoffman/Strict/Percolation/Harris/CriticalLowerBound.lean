/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Leder, Scott Armstrong, Ahmed Bou-Rabee
-/

/-
Adapted from
https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation
file percolation/Percolation/Literature/KestenTheorem.lean, used under the Apache License 2.0.
Only Harris's lower-bound reduction is ported here.
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.HarrisTheorem
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.PercolationProofs

/-! # Harris's lower bound for the square-lattice critical probability -/

@[expose] public section

namespace AhlbergHoffman.Strict.Percolation

open MeasureTheory LatticeModels

/-- **Harris' lower bound `p_c(ℤ²) ≥ 1/2`** (Harris, *Proc. Camb. Phil. Soc.* 56 (1960) 13;
Kesten 1980, (1.4); Bollobás–Riordan 2006, Ch. 3, Thm. 6 and the definition of `p_H`): from
`θ(1/2) = 0` (`harrisThetaHalf`) and the monotonicity of `θ`
(`AhlbergHoffman.Strict.Percolation.thetaMono`),
`θ(p) = 0` for all `p ≤ 1/2`, so every `p` with `θ(p) > 0` satisfies `p ≥ 1/2` and
`p_c = inf ({p | θ(p) > 0} ∪ {1}) ≥ 1/2`. [cite: HarrisPCPS1960, main theorem] [cite:
KestenCMP1980, (1.4)] -/
theorem half_le_criticalProb_Z2 (hH : harrisThetaHalf) (hm : thetaMono (V := Site 2)) :
    (1 / 2 : ℝ) ≤ criticalProb (zdGraph 2) 0 := by
  refine le_csInf ⟨1, Or.inr rfl⟩ ?_
  rintro q (⟨hq01, hθ⟩ | hq1)
  · by_contra hlt
    rw [not_le] at hlt
    have hle : (⟨q, hq01⟩ : unitInterval) ≤ half := by
      change q ≤ (1 / 2 : ℝ)
      exact hlt.le
    have := hm (zdGraph 2) (0 : Site 2) hle
    have hH' : theta (zdGraph 2) (0 : Site 2) half = 0 := hH
    rw [hH'] at this
    exact absurd this (not_le.2 hθ)
  · rw [Set.mem_singleton_iff] at hq1
    rw [hq1]; norm_num


/-- Harris's lower bound with both inputs proved. -/
theorem half_le_criticalProb_Z2_holds : (1 / 2 : ℝ) ≤ criticalProb (zdGraph 2) 0 :=
  half_le_criticalProb_Z2 harris_theta_half_holds theta_mono_holds

end AhlbergHoffman.Strict.Percolation
