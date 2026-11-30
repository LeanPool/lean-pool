/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.ChainVariation

/-!
# Inversion of the positive power flow

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, line 330.
Node `C09_PowerFlowInverse`. These identities use the existing scalar flow and hold
on its positive domain, including exponent index zero and zero or negative coefficients.
-/

@[expose] public section

namespace Hilbert16.ChainVariation

/-- Raising a legal flow output to its natural power recovers its radicand.
Source §3.3, line 330; positive-base root/power cancellation. -/
theorem powerFlow_pow (h : ℕ) (c u x : ℝ) (hr : 0 < radicand h c u x) :
    powerFlow h c u x ^ (h + 1) = radicand h c u x := by
  simpa [powerFlow] using
    Real.rpow_inv_natCast_pow hr.le (Nat.succ_ne_zero h)

/-- The inverse flow has positive input and radicand and returns the original input.
Source §3.3, line 330. Its radicand is x^(h+1), because the two translations cancel.
The final root/power cancellation uses x>0, not an unsupported identity at negative x. -/
theorem powerFlow_inverse (h : ℕ) (c u x : ℝ) (hx : 0 < x)
    (hr : 0 < radicand h c u x) :
    0 < powerFlow h c u x ∧
    0 < radicand h (-c) u (powerFlow h c u x) ∧
    powerFlow h (-c) u (powerFlow h c u x) = x := by
  have he : radicand h (-c) u (powerFlow h c u x) = x ^ (h + 1) := by
    rw [radicand, powerFlow_pow h c u x hr, radicand]
    ring
  refine ⟨Real.rpow_pos_of_pos hr _, he.symm ▸ pow_pos hx _, ?_⟩
  rw [powerFlow, he]
  simpa using
    Real.pow_rpow_inv_natCast hx.le (Nat.succ_ne_zero h)

end Hilbert16.ChainVariation
