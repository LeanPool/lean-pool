/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily

/-! # Distinct source interpolation heights

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.2,
lines 172 and 199. DAG node: `G05_HostRowHeights`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily

/-- The distinct source heights, including the bottom row. Source: §2.2, line 199.
The upper heights are strictly increasing and all exceed the bottom height. -/
theorem rowHeight_injective (s : ℕ) : Function.Injective (rowHeight s) := by
  have hp : 0 < 40 * (s : ℝ) + 20 := by positivity
  have hu (i : Fin (2 * s)) : ChebyshevData.bottomLevel < ChebyshevData.level s i := by
    unfold ChebyshevData.bottomLevel ChebyshevData.level
    have h : 0 < ((i.val : ℝ) + 1) / (40 * (s : ℝ) + 20) := by positivity
    linarith
  intro i j hij
  unfold rowHeight at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (hi.trans hj.symm)
  · exact False.elim ((ne_of_lt (hu _)) hij)
  · exact False.elim ((ne_of_gt (hu _)) hij)
  · have hval : i.val - 1 = j.val - 1 := by
      have he := add_left_cancel hij
      have he' := (div_left_inj₀ hp.ne').mp he
      exact_mod_cast add_right_cancel he'
    apply Fin.ext
    omega

end Hilbert16.HostSourceFamily
