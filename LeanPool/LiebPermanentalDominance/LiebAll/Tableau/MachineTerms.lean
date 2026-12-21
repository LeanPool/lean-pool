/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Machine

/-! # Enclosures of the joining and cutting terms -/

public section

namespace Lieb.Tableau
namespace Machine

variable {n H t d : ℕ} {p : Nat.Partition n} {z : ℂ} {v : Table}
variable {cs : List (List (Fin n))} {i a : Fin n} {xs : List (Fin n)}

private theorem joins_contains (r : ℕ) (v : Table) (q : List (List (Fin n))) (d : ℕ)
    (f : Fin q.length → ℂ)
    (hf : ∀ j : Fin q.length,
      (v (r + q[j].length - 1) (lengths (q.eraseIdx j)) d).1.Contains (f j)) :
    (joins v r (lengths q) d).Contains (∑ j, (q[j].length : ℂ) * f j) := by
  unfold joins lengths
  rw [List.length_map]
  apply Box.contains_sum
  intro j
  simp only [List.getElem?_map, List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some,
    List.eraseIdx_map]
  exact (hf j).times _

theorem Sound.joins (hv : Sound p z H t v) (h : ((i :: xs) ++ cs.flatten).Nodup)
    (hb : Blocks cs) (hd : xs.length + cs.flatten.length + d < H)
    (ht : xs.length + cs.flatten.length < t) :
    (joins v (xs.length+1) (lengths cs) d).Contains (∑ j : Fin cs.length, (cs[j].length : ℂ) *
      markedY p z i (starPoly d) (xs ++ cs[j]) (cs.eraseIdx j)) := by
  apply joins_contains
  intro j
  have he := (List.getElem_cons_eraseIdx_perm j.isLt).flatten
  have hn := (he.append_left (i :: xs)).symm.nodup h
  rw [List.flatten_cons, ← List.append_assoc, List.cons_append] at hn
  have hj := length_eraseIdx_flatten cs j
  have heq : xs.length + 1 + cs[j].length - 1 = (xs ++ cs[j]).length := by
    rw [List.length_append]
    omega
  rw [heq]
  exact (hv i (xs ++ cs[j]) _ d hn (hb.erase _) (by rwa [List.length_append, add_assoc xs.length,
    hj])
    (by rwa [List.length_append, add_assoc xs.length, hj])).1

theorem Sound.remark (hv : Sound p z H t v) (h : cs.flatten.Nodup) (hb : Blocks cs)
    (hd : cs.flatten.length + d < H) (ht : cs.flatten.length ≤ t) :
    (Machine.joins v 0 (lengths cs) d).Contains (∑ j : Fin cs.length, (cs[j].length : ℂ) *
      markedY p z (cs[j].head (hb.ne j)) (starPoly d) cs[j].tail (cs.eraseIdx j)) := by
  apply joins_contains
  intro j
  have hn := (List.getElem_cons_eraseIdx_perm j.isLt).flatten.symm.nodup h
  change (cs[j] :: cs.eraseIdx j).flatten.Nodup at hn
  rw [List.flatten_cons, ← List.cons_head_tail (hb.ne j)] at hn
  have hl := hb cs[j] (List.getElem_mem (l := cs) (n := j.val) j.isLt)
  have hj := length_eraseIdx_flatten cs j
  rw [zero_add, ← List.length_tail]
  exact (hv _ _ _ d hn (hb.erase _) (by rw [List.length_tail]; omega)
    (by rw [List.length_tail]; omega)).1

theorem Sound.cuts (hv : Sound p z H t v) (h : ((i :: (xs ++ [a])) ++ cs.flatten).Nodup)
    (hb : Blocks cs) (hd : xs.length + 1 + cs.flatten.length + d < H)
    (ht : xs.length + 1 + cs.flatten.length < t) :
    (cuts v xs.length (lengths cs) d).Contains (∑ j : Fin xs.length,
      markedY p z i (starPoly d) (xs.take j) ((xs.drop j ++ [a]) :: cs)) := by
  apply Box.contains_sum
  intro j
  have hn : ((i :: xs.take j) ++ ((xs.drop j ++ [a]) :: cs).flatten).Nodup := by
    rw [List.flatten_cons, List.cons_append, ← List.append_assoc, ← List.append_assoc,
      List.take_append_drop]
    exact h
  have hb' : Blocks ((xs.drop j ++ [a]) :: cs) := by
    intro b he
    rcases List.mem_cons.mp he with rfl | he
    · rw [List.length_append, List.length_drop, List.length_singleton]
      omega
    · exact hb _ he
  have heq : (xs.take j).length + ((xs.drop j ++ [a]) :: cs).flatten.length =
      xs.length + 1 + cs.flatten.length := by
    simp only [List.length_take, min_eq_left j.isLt.le, List.flatten_cons, List.length_append,
      List.length_drop, List.length_singleton]
    omega
  have hv' := (hv i _ _ d hn hb' (by rwa [heq]) (by rwa [heq])).1
  simpa only [List.length_take, min_eq_left j.isLt.le, lengths, List.map_cons,
    List.length_append, List.length_drop, List.length_singleton] using hv'

end Machine

end Lieb.Tableau
