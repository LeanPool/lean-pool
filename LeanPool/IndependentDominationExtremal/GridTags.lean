/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Grid

/-!
# Eight cyclic labels

The finite checks below only concern the eight labels. We connect the
computable indicator of a residue condition to the predicate cardinality
before using it in the graph, whose multiplicity remains arbitrary.
-/

namespace MaxInd.Grid

public theorem tag_nodup : tags.Nodup := by
  decide

public theorem hidden_symm (i j : K) : hidden i j ↔ hidden j i := by
  unfold hidden
  rw [Nat.add_comm i.val j.val]

private theorem tagCases (i : K) :
    i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
    i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by
  have hi : i.val < 8 := i.isLt
  omega

private def hiddenCount (a : Nat) : Nat :=
  (tags.map (fun j => if (a + j.val) % 8 < 3 then 1 else 0)).sum

private theorem hiddenCount_three (i : K) : hiddenCount i.val = 3 := by
  rcases tagCases i with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

public theorem hidden_card (i : K) : sz tags (hidden i) = 3 := by
  calc
    sz tags (hidden i) = hiddenCount i.val := by
      change tot tags (fun j => gate (hidden i j) 1) =
        tot tags (fun j => if (i.val + j.val) % 8 < 3 then 1 else 0)
      apply tot_congr
      intro j
      by_cases h : (i.val + j.val) % 8 < 3 <;> simp [gate, hidden, h]
    _ = 3 := hiddenCount_three i

public theorem hidden_card_rev (a : K) : sz tags (fun i => hidden i a) = 3 :=
  (sz_congr tags (P := fun i => hidden i a) (Q := hidden a)
    (fun i => hidden_symm i a)).trans (hidden_card a)

public theorem seen_card (i : K) : sz tags (fun j => ¬ hidden i j) = 5 := by
  have h := sz_compl tags (hidden i)
  have hl : tags.length = 8 := by decide
  rw [hidden_card i, hl] at h
  omega

public theorem seen_card_rev (a : K) : sz tags (fun i => ¬ hidden i a) = 5 := by
  have h := sz_compl tags (fun i => hidden i a)
  have hl : tags.length = 8 := by decide
  rw [hidden_card_rev a, hl] at h
  omega

public theorem back_seen (i : K) : ¬ hidden i (back i 4) := by
  change ¬ (i.val + ((8 + 4 - i.val) % 8)) % 8 < 3
  rcases tagCases i with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

end MaxInd.Grid
