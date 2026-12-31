/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for the standalone crossing inequalities project.
-/
module

public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Planarizations with marked strands

Cutting a drawn edge at all its intersections gives a chain of segments. The two orientations
of a segment are exchanged by `rev`. At each interior cut the permutation `strand` pairs the
two outgoing darts on the same edge. In particular a contact need not be transverse.

The label `tail d` is the original vertex found by following the strand backwards from `d`.
The rank decreases along this walk. The depth bounds the number of four-valent contacts
encountered on the way. This bound can have slack after smoothing. The weak Euler
inequality is stable under splitting a contact into two bivalent points.

## References

* E. Ackerman, *On topological graphs with at most four crossings per edge*,
  [§2, the plane map $M(G)$](https://arxiv.org/abs/1509.01932).
-/

public section

open Equiv TauCeti

namespace PaperLib.SimpleGraph

/-- A dart description of a planarized simple drawing.
The rotation can have bivalent subdivision points as well as four-valent contacts.
The latter have four distinct endpoint labels by the incident-edge condition. -/
structure Planarization (V D : Type*) where
  /-- Reversal of a segment. -/
  rev : Perm D
  /-- Rotation about the initial vertex. -/
  rot : Perm D
  /-- Continuation at a cut, fixing darts at original vertices. -/
  strand : Perm D
  /-- Original endpoint behind a dart. -/
  tail : D → V
  /-- A decreasing measure along a strand towards its initial endpoint. -/
  rank : D → ℕ
  /-- Upper bound on the number of contacts behind a dart, including its initial point. -/
  depth : D → ℕ
  rev_rev : Function.Involutive rev
  strand_strand : Function.Involutive strand
  tail_ne : ∀ d, tail d ≠ tail (rev d)
  original_rot : ∀ d, strand d = d → strand (rot d) = rot d
  tail_rot : ∀ d, strand d = d → tail (rot d) = tail d
  simple : ∀ d e, strand d = d → strand e = e → tail d = tail e →
    tail (rev d) = tail (rev e) → d = e
  tail_strand : ∀ d, strand d ≠ d → tail (strand d) = tail (rev d)
  rank_lt : ∀ d, strand d ≠ d → rank (rev (strand d)) < rank d
  depth_le : ∀ d, strand d ≠ d → depth (rev (strand d)) ≤ depth d
  depth_lt : ∀ d, strand d ≠ d → rot (rot d) ≠ d → depth (rev (strand d)) < depth d
  rot_four : ∀ d, strand d ≠ d → rot (rot (rot (rot d))) = d
  strand_cycle : ∀ d, rot.SameCycle d (strand d)
  distinct_tails : ∀ ⦃d e⦄, strand d ≠ d → rot.SameCycle d e → d ≠ e → tail d ≠ tail e

namespace Planarization

variable {V D : Type*} (P : Planarization V D)

/-- The dart starts at an original vertex. -/
abbrev Original (d : D) : Prop := P.strand d = d

/-- The dart starts at a four-valent contact. -/
abbrev Crossing (d : D) : Prop := P.strand d ≠ d ∧ P.rot (P.rot d) ≠ d

/-- The next dart along the face on one side of the directed segment. -/
abbrev face : Perm D := P.rot * P.rev

/-- The Euler inequality with a budget of `n` original vertices. Separating this bound
from the rotation data lets us count just the vertices incident to an edge. Each edge has
two original darts and each crossing has four crossing darts. -/
abbrev HasEulerBound (n : ℕ) : Prop :=
  2 * Nat.card {d // P.Original d} + Nat.card {d // P.Crossing d} + 8 ≤
    4 * (n + orbitCount P.face)

/-- The original edge containing a segment. -/
abbrev edge (d : D) : Sym2 V := s(P.tail d, P.tail (P.rev d))

/-- Reversing a segment preserves its original edge. -/
@[simp] theorem edge_rev (d : D) : P.edge (P.rev d) = P.edge d := by
  rw [edge, edge, P.rev_rev, Sym2.eq_swap]

/-- Two original edges meet at a common four-valent contact. -/
abbrev Crosses (e f : Sym2 V) : Prop :=
  ∃ d b, P.Crossing d ∧ P.rot.SameCycle d b ∧ P.edge d = e ∧ P.edge b = f ∧ e ≠ f

/-- At a cut the paired dart lies among the next three turns. -/
theorem strand_rot (d : D) (h : ¬ P.Original d) :
    P.strand d = P.rot d ∨ P.strand d = P.rot (P.rot d) ∨
      P.strand d = P.rot (P.rot (P.rot d)) := by
  have hp : Function.IsPeriodicPt P.rot 4 d := P.rot_four d h
  obtain ⟨n, -, hn⟩ := (P.strand_cycle d).exists_pos_pow_eq_of_mem_periodicPts ⟨4, by decide, hp⟩
  rw [Perm.coe_pow, ← hp.iterate_mod_apply n] at hn
  obtain he | he | he | he : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  · rw [he] at hn; exact (h hn.symm).elim
  · rw [he] at hn; exact .inl hn.symm
  · rw [he] at hn; exact .inr (.inl hn.symm)
  · rw [he] at hn; exact .inr (.inr hn.symm)

/-- Only an original vertex can have degree one. -/
theorem rot_ne (d : D) (h : ¬ P.Original d) : P.rot d ≠ d :=
  fun he ↦ h ((P.strand_cycle d).eq_of_left he).symm

/-- Consecutive darts at a cut have distinct endpoint labels. -/
theorem tail_ne_rot (d : D) (h : ¬ P.Original d) : P.tail d ≠ P.tail (P.rot d) :=
  P.distinct_tails h Perm.SameCycle.rfl.apply_right (P.rot_ne d h).symm

/-- After suppressing bivalent cuts, every dart starts at an original vertex or a crossing. -/
theorem card_darts [Finite D] (h : ∀ d, ¬ P.Original d → P.Crossing d) :
    Nat.card D = Nat.card {d // P.Original d} + Nat.card {d // P.Crossing d} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl P.Original), Nat.card_sum]
  exact congrArg (_ + ·) (Nat.card_congr
    (Equiv.subtypeEquivRight fun d ↦ ⟨h d, fun hd ↦ hd.1⟩))

end Planarization

end PaperLib.SimpleGraph
