/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.WeightCoordinate
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain

/-! # Ambient regularity of a legal word's weight

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, lines 311–325.
The positive legal germ supplies the second derivative needed to make its weight C¹.
-/

@[expose] public section

namespace Hilbert16.WeightCoordinate

/-- The pointwise weight of a legal positive-power word is positive and C¹ at its input.

Source: §3.2, lines 311–325. The legal word has an analytic germ and positive value and
first derivative. Its derivative is therefore C¹, and the positive real power of its
value divided by that nonzero derivative is C¹ and positive. This is an ambient statement,
so it also applies to endpoints of legal intervals and to singleton legal sets. It includes
`m = 0` and the empty word, and requires no inverse word or exponent-product hypothesis.
-/
theorem weight_regular_at (m : ℕ) (W : PositiveWord) (x : ℝ)
    (hW : W.LegalOn {x}) :
    ContDiffAt ℝ 1 (weight m W.eval) x ∧ 0 < weight m W.eval x := by
  obtain ⟨V, _, hxV, _, _, _, hVp⟩ := (weight_coordinate m).2.1 W {x} hW
  obtain ⟨hp, hd⟩ := hVp x (hxV (Set.mem_singleton x))
  have ha : ContDiffAt ℝ 2 W.eval x :=
    ((PositiveWord.word_legal_domain W).2.2.2.2.2.2.2.2.1 x hW).contDiffAt
  exact ⟨((ha.of_le (by norm_num)).rpow_const_of_ne hp.ne').div
      (ha.derivWithin (by norm_num)) hd.ne',
    div_pos (Real.rpow_pos_of_pos hp _) hd⟩

end Hilbert16.WeightCoordinate
