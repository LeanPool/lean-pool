/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic

/-! # Sorted Positive Weights -/

@[expose] public section
namespace OAI

section

namespace Erdos3

theorem exists_sorted_positive_weights {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i) :
    ∃ (e : Equiv.Perm (Fin d)) (a : ℕ), a ≤ d ∧ Monotone (w ∘ e) ∧
      ∀ i, i.val < a ↔ w (e i) = 1 := by
  classical
  let e := Tuple.sort w
  let a := (Finset.univ.filter (fun i => w (e i) ≤ 1)).card
  have hm : Monotone (w ∘ e) := Tuple.monotone_sort w
  refine ⟨e, a, ?_, hm, ?_⟩
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin d)
  · intro i
    have hi : i.val < a ↔ w (e i) ≤ 1 :=
      Tuple.lt_card_le_iff_apply_le_of_monotone hm
    exact hi.trans ⟨fun h => Nat.le_antisymm h (hw (e i)), fun h => h.le⟩

end Erdos3

end

end OAI
