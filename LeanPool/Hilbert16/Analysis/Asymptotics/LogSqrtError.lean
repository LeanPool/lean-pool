/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Convergence from a logarithmic square-root error bound

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 249–251.
DAG node: `G08_LogSqrtError`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Hilbert16

/-- An eventual error bound by a constant times `log T / sqrt T` implies convergence.

Source: §2.3, proof of `lem:melnikov`, lines 249–251; `G08_LogSqrtError`.
Mathlib's logarithm versus positive real power estimate at exponent 1/2 gives
`log T / sqrt T → 0`. Multiplication by the fixed constant preserves this limit.
Apply the norm squeeze theorem to `f T - a` and translate the resulting zero limit.
-/
theorem tendsto_of_log_sqrt_error {f : ℝ → ℝ} {a K : ℝ}
    (h : ∀ᶠ T in atTop, |f T - a| ≤ K * Real.log T / Real.sqrt T) :
    Tendsto f atTop (𝓝 a) := by
  have hlog : Tendsto (fun T : ℝ ↦ Real.log T / Real.sqrt T) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hbound : Tendsto (fun T : ℝ ↦ K * Real.log T / Real.sqrt T) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hlog.const_mul K
  have hz : Tendsto (fun T ↦ f T - a) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h) hbound
  simpa only [zero_add, sub_add_cancel] using hz.add_const a

end Hilbert16
