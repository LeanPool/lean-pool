/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.NodePath
public import LeanPool.FactorComparisons.Split

/-!
# Encoding the tables along a path

Encode the successive level tables for a positive-length query. Each table is a Boolean list in
lexicographic order of (x,y,z).
-/

@[expose] public section

namespace MarkerExact
open FactorBound

/-- Evaluate the table predicate as a Boolean. -/
def tableBit (v : Node) (q x y z : ℕ) : Bool :=
  @decide (table v q x y z) (by
    unfold table predicate free
    split <;> split <;> infer_instance)

theorem tableBit_iff (v : Node) (q x y z : ℕ) :
    tableBit v q x y z = true ↔ table v q x y z := by
  simp only [tableBit, decide_eq_true_eq]

/-- The q cubed probe triples in lexicographic order. -/
def probes (q : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range q).flatMap fun x =>
    (List.range q).flatMap fun y =>
      (List.range q).map fun z => (x, y, z)

private theorem mem_probes (q x y z : ℕ) :
    (x, y, z) ∈ probes q ↔ x < q ∧ y < q ∧ z < q := by
  simp only [probes, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, e⟩
    cases e
    exact ⟨ha, hb, hc⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨x, hx, y, hy, z, hz, rfl⟩

/-- Flatten a node's table in probe order. -/
def tableWord (v : Node) (q : ℕ) : List Bool :=
  (probes q).map fun p => tableBit v q p.1 p.2.1 p.2.2

theorem tableWord_iff (u v : Node) (q : ℕ) :
    tableWord u q = tableWord v q ↔ tableEq u v q := by
  have same (x y z : ℕ) : tableBit u q x y z = tableBit v q x y z ↔
      (table u q x y z ↔ table v q x y z) := by
    rw [Bool.eq_iff_iff, tableBit_iff, tableBit_iff]
  unfold tableWord
  rw [List.map_inj_left]
  constructor
  · intro h x hx y hy z hz
    exact (same x y z).mp (h (x, y, z) ((mem_probes q x y z).mpr ⟨hx, hy, hz⟩))
  · rintro h ⟨x, y, z⟩ mem
    obtain ⟨hx, hy, hz⟩ := (mem_probes q x y z).mp mem
    exact (same x y z).mpr (h x hx y hy z hz)

/-- Successive suffix scales clipped at four. -/
def widths (k s : ℕ) : List ℕ :=
  (List.range s).map fun j => min (k^(s-(j+1))) 4

/-- Read the label at each prescribed width along a path. -/
def spell (qs : List ℕ) (ws : List Node) : List (List Bool) :=
  List.zipWith (fun q v => tableWord v q) qs ws

/-- Signature of a query for the positive-length count. -/
def positiveWord (k s : ℕ) (q : Query) : List (List Bool) :=
  spell (widths k s) (trace k s (q.pos false) (q.pos true) q.len)

theorem widths_length (k s : ℕ) : (widths k s).length = s := by
  simp [widths]

theorem widths_one (k : ℕ) : widths k 1 = [1] := by
  simp [widths, List.range_succ]

theorem widths_eq {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) :
    widths k s = List.replicate (s - 2) 4 ++ [min k 4, 1] := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = t+2 := ⟨s-2, by omega⟩
  have front : ((List.range t).map fun j => min (k^(t+2-(j+1))) 4) =
      List.replicate t 4 := by
    calc
      _ = (List.range t).map (fun _ => (4 : ℕ)) := by
        apply List.map_congr_left
        intro j hj
        have lt := List.mem_range.mp hj
        have le : 2 ≤ t+2-(j+1) := by omega
        exact Nat.min_eq_right ((Nat.pow_le_pow_left hk 2).trans
          (Nat.pow_le_pow_right (by omega) le))
      _ = _ := by rw [List.map_const', List.length_range]
  unfold widths
  rw [List.range_succ, List.range_succ, List.map_append, List.map_append, front]
  simp

theorem positiveWord_map (k s : ℕ) (q : Query) :
    positiveWord k s q = (List.range s).map fun j =>
      tableWord (atLevel k (j + 1) q) (min (k ^ (s - (j + 1))) 4) := by
  simp only [positiveWord, spell, widths, trace, List.zipWith_map, List.zipWith_self, atLevel]

theorem positiveWord_iff {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    {q r : Query} (hq : 0 < q.len) (hr : 0 < r.len) :
    residual k s q = residual k s r ↔ positiveWord k s q = positiveWord k s r := by
  rw [positive_iff hk hs hq hr, positiveWord_map, positiveWord_map, List.map_inj_left]
  simp only [List.mem_range, tableWord_iff]
  constructor
  · intro h j hj
    exact h (j+1) (by omega) hj
  · intro h l lo hi
    cases l with
    | zero => omega
    | succ j => exact h j hi

end MarkerExact
