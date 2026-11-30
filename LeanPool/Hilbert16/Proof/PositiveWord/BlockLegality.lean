/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.AppendLegality

/-! # Legality of consecutive positive-power blocks

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–58,
and §3.3, lines 330–355. These statements retain input positivity for empty lists.+-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- A concatenation is legal exactly when both blocks are legal on their actual inputs.
Source: §1.1, lines 53–58. For necessity, inspect prefixes of length k and |W|+k.
For sufficiency, split a prefix at the first block's length. -/
theorem legalOn_append_iff (W Z : PositiveWord) (K : Set ℝ) :
    (W ++ Z).LegalOn K ↔ W.LegalOn K ∧ Z.LegalOn (W.eval '' K) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx k hk
      simpa only [prefixEval, List.take_append_of_le_length hk] using
        h x hx k (by simp only [List.length_append]; omega)
    · rintro _ ⟨x, hx, rfl⟩ k hk
      have hp : (W ++ Z).take (W.length + k) = W ++ Z.take k := by
        simp [List.take_append]
      simpa only [prefixEval, hp, eval_append] using
        h x hx (W.length + k) (by simp only [List.length_append]; omega)
  · rintro ⟨hW, hZ⟩
    exact hW.append hZ

/-- A finite list of blocks is legal precisely when its input is positive and each block
is legal at the preceding blocks' output. Source: §3.3, lines 330–355.
Induct on the block list and use `legalOn_append_iff`; the empty list tests positivity.
This also permits individual empty blocks. -/
theorem legalOn_flatMap_singleton_iff {α : Type*} (W : α → PositiveWord)
    (c : List α) (x : ℝ) :
    LegalOn (c.flatMap W) {x} ↔ 0 < x ∧
      ∀ k : Fin c.length,
        (W (c.get k)).LegalOn {eval ((c.take k.val).flatMap W) x} := by
  induction c generalizing x with
  | nil => simp [LegalOn, prefixEval, eval]
  | cons a c ih =>
    simp only [List.flatMap_cons, legalOn_append_iff, Set.image_singleton, ih]
    constructor
    · rintro ⟨ha, hpos, hc⟩
      refine ⟨ha x rfl 0 (Nat.zero_le _), ?_⟩
      intro k
      refine Fin.cases ?_ (fun i ↦ ?_) k
      · simpa [eval] using ha
      · simpa [List.take_succ_cons, eval_append] using hc i
    · rintro ⟨hpos, hc⟩
      have ha : (W a).LegalOn {x} := by
        simpa [eval] using hc ⟨0, by simp⟩
      refine ⟨ha, ?_, ?_⟩
      · simpa [prefixEval] using ha x rfl (W a).length (le_refl _)
      · intro i
        simpa [List.take_succ_cons, eval_append] using hc i.succ

end Hilbert16.PositiveWord
