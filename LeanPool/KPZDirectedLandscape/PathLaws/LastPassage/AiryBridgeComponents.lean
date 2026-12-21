/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGraph
public import Mathlib.Logic.Relation

/-! Connected components of the finite graph in DOV Definition D:bridge-graph. -/

@[expose] public section

namespace PathLaws.LastPassage.AiryBridgeComponents

open PathLaws.LastPassage.AiryBridgeGraph

/-- Ordered natural ranks are connected by adjacent edges exactly when every cut
between them is crossed by an edge. Verified in OPEN-MATH-OS-PRODUCTION
`airy-bridge-chain-components` (checked draft). -/
theorem adjacent_rank_reachable_iff_cuts (e : ℕ → Prop) {i j : ℕ} (hij : i ≤ j) :
    Relation.ReflTransGen (fun a b : ℕ =>
      (b = a + 1 ∧ e a) ∨ (a = b + 1 ∧ e b)) i j ↔
      ∀ k : ℕ, i ≤ k → k < j → e k := by
  constructor
  · intro h k hik hkj
    induction h with
    | refl => omega
    | @tail b c hab hbc ih =>
      -- If the prefix already passes this cut, use its induction hypothesis.
      by_cases hkb : k < b
      · exact ih (by omega) hkb
      -- Otherwise the final adjacent edge must cross the cut upward.
      · rcases hbc with ⟨rfl, he⟩ | ⟨rfl, he⟩
        · have hkb' : k = b := by omega
          simpa [hkb'] using he
        · omega
  · intro h
    -- Build the chain by appending the available upward edge at each cut.
    induction j, hij using Nat.le_induction with
    | base => exact Relation.ReflTransGen.refl
    | succ j hij ih =>
      exact (ih (fun k hik hkj => h k hik (Nat.lt_succ_of_lt hkj))).tail
        (Or.inl ⟨rfl, h j hij (Nat.lt_succ_self j)⟩)

/-- A finite walk in the graph of DOV Definition D:bridge-graph. -/
def Walk {n ℓ : ℕ} (δ : ℝ) (x : Fin n → Fin (ℓ + 1) → ℝ)
    (u v : Vertex n ℓ) : Prop :=
  Relation.ReflTransGen (fun a b : Vertex n ℓ => adjacency δ x a b = true) u v

/-- Every walk in DOV Definition D:bridge-graph remains in its initial cell. -/
theorem walk_same_cell {n ℓ : ℕ} (δ : ℝ) (x : Fin n → Fin (ℓ + 1) → ℝ)
    {u v : Vertex n ℓ} (h : Walk δ x u v) : u.2 = v.2 := by
  -- Reflexive walks preserve the cell; each appended edge preserves it too.
  induction h with
  | refl => rfl
  | @tail b c hab hbc ih =>
      exact ih.trans (adjacency_same_cell δ x b c hbc)

/-- In a fixed cell, two ordered ranks are connected exactly when every
adjacent-rank cut between them carries an edge (DOV Definition D:bridge-graph;
abstract chain argument from the independently checked OPEN-MATH-OS-PRODUCTION
`airy-bridge-chain-components` draft). -/
theorem walk_iff_all_cuts {n ℓ : ℕ} (δ : ℝ)
    (x : Fin n → Fin (ℓ + 1) → ℝ) (c : Fin ℓ) {i j : Fin n} (hij : i ≤ j) :
    Walk δ x (i, c) (j, c) ↔
      ∀ (k : ℕ) (_hik : i.val ≤ k) (hkj : k < j.val),
        adjacency δ x (⟨k, by omega⟩, c) (⟨k + 1, by omega⟩, c) = true := by
  -- The total cut predicate records the two endpoint gaps when both ranks exist.
  let e : ℕ → Prop := fun k => ∃ hk : k + 1 < n,
    (|x ⟨k, by omega⟩ ⟨c.val, by omega⟩ -
        x ⟨k + 1, hk⟩ ⟨c.val, by omega⟩| ≤ δ ∨
      |x ⟨k, by omega⟩ ⟨c.val + 1, by omega⟩ -
        x ⟨k + 1, hk⟩ ⟨c.val + 1, by omega⟩| ≤ δ)
  have hedges (a b : Fin n) :
      adjacency δ x (a, c) (b, c) = true ↔
        ((b.val = a.val + 1 ∧ e a.val) ∨ (a.val = b.val + 1 ∧ e b.val)) := by
    -- Unpack the two oriented clauses of the graph definition.
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    simp only [adjacency, decide_eq_true_eq, true_and]
    constructor
    · rintro (⟨hab, hgap⟩ | ⟨hba, hgap⟩)
      · left
        subst b
        exact ⟨rfl, ⟨hb, hgap⟩⟩
      · right
        subst a
        exact ⟨rfl, ⟨ha, hgap⟩⟩
    · rintro (⟨hab, hk, hgap⟩ | ⟨hba, hk, hgap⟩)
      · left
        subst b
        exact ⟨rfl, hgap⟩
      · right
        subst a
        exact ⟨rfl, hgap⟩
  constructor
  · intro hw k hik hkj
    -- Project the walk while retaining its starting cell at every vertex.
    have hproject : ∀ v : Vertex n ℓ, Walk δ x (i, c) v →
        v.2 = c ∧ Relation.ReflTransGen
          (fun a b : ℕ => (b = a + 1 ∧ e a) ∨ (a = b + 1 ∧ e b)) i.val v.1.val := by
      intro v hv
      induction hv with
      | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
      | @tail b d hab hbd ih =>
        have hd : d.2 = c := (adjacency_same_cell δ x b d hbd).symm.trans ih.1
        have hedge : adjacency δ x (b.1, c) (d.1, c) = true := by
          cases b with
          | mk br bc =>
            cases d with
            | mk dr dc =>
              simp only at ih hd ⊢
              simpa only [ih.1, hd] using hbd
        exact ⟨hd, ih.2.tail ((hedges b.1 d.1).1 hedge)⟩
    have he := (adjacent_rank_reachable_iff_cuts e (show i.val ≤ j.val from hij)).1
      (hproject (j, c) hw).2 k hik hkj
    exact (hedges _ _).2 (Or.inl ⟨rfl, he⟩)
  · intro hcuts
    -- Append ascending edges, introducing finite ranks only after proving their bounds.
    have hsteps : ∀ (r : ℕ) (hr : r ≤ j.val - i.val),
        Walk δ x (i, c) (⟨i.val + r, by omega⟩, c) := by
      intro r hr
      induction r with
      | zero =>
        have hzero : (⟨i.val + 0, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_zero _)
        rw [hzero]
        exact Relation.ReflTransGen.refl
      | succ r ih =>
        have hprev := ih (by omega)
        have hstep := hcuts (i.val + r) (by omega) (by omega)
        exact hprev.tail (by convert hstep using 1)
    simpa [Nat.add_sub_of_le (show i.val ≤ j.val from hij)] using
      hsteps (j.val - i.val) (le_refl _)

/-- A connected component within one cell is an interval of row ranks, by the
chain criterion for DOV Definition D:bridge-graph. -/
theorem component_interval {n ℓ : ℕ} (δ : ℝ)
    (x : Fin n → Fin (ℓ + 1) → ℝ) (c : Fin ℓ) {i j k : Fin n}
    (hij : i ≤ j) (hjk : j ≤ k)
    (hconn : Walk δ x (i, c) (k, c)) : Walk δ x (i, c) (j, c) := by
  -- Restrict the all-cuts characterization to the shorter rank interval.
  apply (walk_iff_all_cuts δ x c hij).2
  intro r hir hrj
  exact (walk_iff_all_cuts δ x c (le_trans hij hjk)).1 hconn r hir (lt_of_lt_of_le hrj
    (Fin.le_iff_val_le_val.mpr hjk))

end PathLaws.LastPassage.AiryBridgeComponents
