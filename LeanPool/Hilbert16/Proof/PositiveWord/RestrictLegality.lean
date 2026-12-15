/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord

/-! # Positive-power words: RestrictLegality

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- Restricting a legal tube preserves every prefix inequality. Source: §1.1. -/
theorem LegalOn.mono {W : PositiveWord} {K J : Set ℝ} (h : W.LegalOn K)
    (hJK : J ⊆ K) : W.LegalOn J := fun x hx ↦ h x (hJK hx)

end Hilbert16.PositiveWord
