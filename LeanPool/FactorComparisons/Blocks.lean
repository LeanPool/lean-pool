/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Certified
public import LeanPool.FactorComparisons.TraceWords

/-!
# Checking partitions of reachable marker nodes

Certifying a determinization step without trusting a generator. The successor union must be
exact. Each block must have one output label, and its label must differ from those of all other
blocks.
-/

@[expose] public section

namespace MarkerExact.Bitmap

/-- A list of possible graph nodes after reading the same table labels. -/
abbrev Block := List Node

/-- Look up the successor bitmap for one node. -/
def seek (v : Node) : Graph → Option Nat
  | [] => none
  | (u, n) :: g => if index v = index u then some n else seek v g

theorem seek_spec {k : Nat} {g : Graph} (ok : Correct k g) (v : Node)
    {n : Nat} (h : seek v g = some n) : outgoing k v = n := by
  induction g with
  | nil => cases h
  | cons c g ih =>
    obtain ⟨u, m⟩ := c
    rw [seek] at h
    split at h
    · rename_i e
      have eq := index_inj.mp e
      cases eq
      cases h
      exact ok _ (List.mem_cons_self ..)
    exact ih (fun c hc => ok c (List.mem_cons_of_mem _ hc)) h

/-- Union the successor sets, returning none if an entry is missing. -/
def reach (g : Graph) : Block → Option Nat
  | [] => some 0
  | v :: vs => match seek v g, reach g vs with
    | some m, some n => some (m ||| n)
    | _, _ => none

theorem reach_spec {k : Nat} {g : Graph} (ok : Correct k g) (xs : Block)
    {n : Nat} (h : reach g xs = some n) (v : Node) :
    (∃ x ∈ xs, edge k x v) ↔ n.testBit (index v) = true := by
  induction xs generalizing n with
  | nil =>
    rw [reach] at h
    cases h
    simp
  | cons x xs ih =>
    rw [reach] at h
    cases m : seek x g <;> cases l : reach g xs <;> rw [m, l] at h <;> cases h
    have t := ih l
    rw [Nat.testBit_or, Bool.or_eq_true, ← t, ← seek_spec ok x m, test_outgoing]
    simp

/-- The output table of the first node, with a default for the empty block. -/
def label (q : ℕ) (B : Block) : List Bool :=
  tableWord (B.headD initial) q

/-- Pair each candidate successor block with its proposed label. -/
def labeled (q : ℕ) (bs : List Block) := bs.map fun B => (label q B, B)

/-- Require exact successor coverage, homogeneous blocks and distinct labels. -/
def valid (g : Graph) (q : ℕ) (U : Block) (bs : List Block) : Prop :=
  reach g U = some (pack bs.flatten) ∧ (bs.map (label q)).Nodup ∧
  bs.all (fun b => b.all fun v => decide (tableWord v q = label q b)) = true

instance (g : Graph) (q : ℕ) (U : Block) (bs : List Block) :
    Decidable (valid g q U bs) := by unfold valid; infer_instance

theorem cover {k q : ℕ} {g : Graph} (ok : Correct k g) {U : Block} {bs : List Block}
    (good : valid g q U bs) (v : Node) :
    (∃ u ∈ U, edge k u v) ↔ ∃ c ∈ labeled q bs, v ∈ c.2 := by
  rw [reach_spec ok U good.1 v, test_pack, List.mem_flatten]
  simp [labeled]

theorem unique {q : ℕ} {g : Graph} {U : Block} {bs : List Block}
    (good : valid g q U bs) : ((labeled q bs).map Prod.fst).Nodup := by
  simpa only [labeled, List.map_map, Function.comp_def] using good.2.1

theorem uniform {q : ℕ} {g : Graph} {U : Block} {bs : List Block}
    (good : valid g q U bs) :
    ∀ c ∈ labeled q bs, ∀ v ∈ c.2, tableWord v q = c.1 := by
  intro c hc v hv
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp good.2.2 b hb) v hv)

end MarkerExact.Bitmap
