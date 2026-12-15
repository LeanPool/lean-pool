/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain

/-! # Regularity and image of the literal folding coordinate
Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2 lines 320–325.
-/

@[expose] public section

namespace Hilbert16.FoldingBudget
open Set

/-- The explicit coordinate has the required image and ambient C² germs for every L>0.
Source: §3.2 lines 320–325. Proof: use the open legal neighborhood of the base word
and the weight-coordinate theorem for positivity, strict monotonicity and the endpoint
image. Analyticity of the legal base and of positive powers gives C² germs directly.
No inverse word, sampling condition, or limit argument is needed here. -/
theorem coordinate_regular (d : Data) (m : ℕ) (L lower upper : ℝ)
    (hL : 0 < L) (hlower : 0 < lower) (hI : lower ≤ upper)
    (hbase : d.base.LegalOn (Icc lower upper)) :
    StrictMonoOn (coordinate d m L) (Icc lower upper) ∧
    coordinate d m L '' Icc lower upper =
      Icc (coordinate d m L lower) (coordinate d m L upper) ∧
    ∀ x ∈ Icc lower upper,
      1 < coordinate d m L x ∧ 0 < deriv (coordinate d m L) x ∧
        ContDiffAt ℝ 2 (coordinate d m L) x := by
  obtain ⟨U, hU, hIU, _, _, hB, hpos⟩ :=
    (WeightCoordinate.weight_coordinate m).2.1 d.base _ hbase
  have hf := ((WeightCoordinate.weight_coordinate m).2.2 d.base.eval U lower upper
    hU hIU hlower hI hB (fun x hx ↦ (hpos x hx).1)
      (fun x hx ↦ (hpos x hx).2)).1 L hL
  refine ⟨hf.2.1, hf.2.2.1, ?_⟩
  intro x hx
  refine ⟨(hf.1.positive x (hIU hx)).1, (hf.1.positive x (hIU hx)).2.1, ?_⟩
  have hxlegal := hbase.mono (singleton_subset_iff.mpr hx)
  have ha := (PositiveWord.word_legal_domain d.base).2.2.2.2.2.2.2.2.1 x hxlegal
  have hb : ContDiffAt ℝ 2 d.base.eval x := ha.contDiffAt
  have hp : 0 < d.base.eval x := (hpos x (hIU hx)).1
  have hrad : 0 < WeightCoordinate.radicand m L (d.base.eval x) := by
    unfold WeightCoordinate.radicand
    exact add_pos zero_lt_one (div_pos (Real.rpow_pos_of_pos hp _)
      (mul_pos (by positivity) hL))
  exact (contDiffAt_const.add ((hb.rpow_const_of_ne (ne_of_gt hp)).div_const _)).rpow_const_of_ne
    (ne_of_gt hrad)

end Hilbert16.FoldingBudget
