/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord

/-! # Positive-power words: ExponentAppend

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- Exponent products multiply under concatenation. Source: §1.1.
Proof: use the list product representation and `List.prod_append`. -/
theorem exponentProduct_append (W Z : PositiveWord) :
    (W ++ Z).exponentProduct = W.exponentProduct * Z.exponentProduct := by
  have exponentProduct_eq_prod (V : PositiveWord) :
      V.exponentProduct = (V.map PowerSegment.nu).prod := by
    have h : ∀ (V : PositiveWord) (a : ℝ),
        V.foldl (fun p s ↦ p * s.nu) a = a * (V.map PowerSegment.nu).prod := by
      intro V
      induction V with
      | nil => intro a; simp
      | cons s V ih => intro a; simp [ih, mul_assoc]
    simpa [exponentProduct] using h V 1
  simp [exponentProduct_eq_prod]

end Hilbert16.PositiveWord
