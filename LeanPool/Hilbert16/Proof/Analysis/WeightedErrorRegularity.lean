/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regularity of an exact weighted remainder

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG: `G09E_WeightedErrorRegularity`.
This elementary observation upgrades the differentiable remainder returned by scalar
transport whenever its actual composed map is C¹. No regularity at zero is asserted.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set

/-- An exact nonzero power expansion inherits C¹ regularity from its map on positive
inputs. Source: §2.4, lines 269–274, expanded by solving for the remainder.

For t>0, c*t^nu is nonzero, so e(t)=(f(t)-a)/(c*t^nu)-1. Real powers are smooth away
from zero. The quotient is C¹, and equality on the open interval transfers regularity.
The exponent may be any real number and the interval may be empty. -/
theorem weightedError_contDiffOn {f e : ℝ → ℝ} {a c nu r : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioo 0 r)) (hc : c ≠ 0)
    (he : ∀ t ∈ Ioo 0 r, f t = a + c * t ^ nu * (1 + e t)) :
    ContDiffOn ℝ 1 e (Ioo 0 r) := by
  have hpow : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ nu) (Ioo 0 r) :=
    contDiffOn_id.rpow_const_of_ne (fun _ ht ↦ ne_of_gt ht.1)
  have hden : ∀ t ∈ Ioo 0 r, c * t ^ nu ≠ 0 :=
    fun _ ht ↦ mul_ne_zero hc (ne_of_gt (Real.rpow_pos_of_pos ht.1 nu))
  have hquot : ContDiffOn ℝ 1 (fun t ↦ (f t - a) / (c * t ^ nu) - 1) (Ioo 0 r) :=
    ((hf.sub contDiffOn_const).div (contDiffOn_const.mul hpow) hden).sub contDiffOn_const
  apply hquot.congr
  intro t ht
  rw [he t ht]
  field_simp [hc, ne_of_gt (Real.rpow_pos_of_pos ht.1 nu)]
  ring

end Hilbert16
