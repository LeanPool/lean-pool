/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.Trajectory

/-!
# Fixed-width layered branching programs

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, TCS 286 (2002), 97–116, §2 and Lemma 12.

The optional contract is for arbitrary nonuniform families indexed by
the actual binary input length. There are only adjacent-layer edges.
Unused node slots are allowed; terminal outcomes can be carried to the
last layer by constant relay nodes. This avoids an illicit width-preserving
unrolling of a nonleveled DAG or the use of a nonexistent input variable
on the empty assignment.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- A node in a nonterminal layer: a Boolean query, nondeterministic
split, or constant relay (Lemma 12). A query requires a real input
variable; with n=0 there cannot be any query. A relay represents
padded terminal outcomes or a test with identical successors. -/
inductive HolzerBranchNode (n b : ℕ) where
  | query (index : Fin n) (zero one : Fin b)
  | split (left right : Fin b)
  | relay (target : Fin b)

/-- A layered program of depth d and width at most b. Each layer has b
available slots, padded if needed; the start slot forces b>0. Edges
from layer t always go to t+1. At depth d exactly the final slots
accept (Lemma 12). -/
structure HolzerLayeredProgram (n : ℕ) where
  /-- Number of slots in each branching program layer. -/
  width : ℕ
  /-- Number of transitions through the layers. -/
  depth : ℕ
  /-- Active slot before the first layer is read. -/
  start : Fin width
  /-- Accepting slots after the final layer. -/
  final : Finset (Fin width)
  /-- Query and branch destinations at each layer and slot. -/
  nodes : Fin depth → Fin width → HolzerBranchNode n width

/-- A step follows the input bit at a query, either edge at a split,
or the unique constant edge of a relay (Lemma 12). -/
def HolzerBranchStep {n b : ℕ} (x : Fin n → Bool)
    (v : HolzerBranchNode n b) (s : Fin b) : Prop :=
  match v with
  | .query i l r => s = (if x i then r else l)
  | .split l r => s = l ∨ s = r
  | .relay a => s = a

/-- Deterministic programs have no split nodes. Unreachable padding
slots can always be chosen deterministic too (Lemma 12). -/
def HolzerBPDeterministic {n : ℕ} (B : HolzerLayeredProgram n) : Prop :=
  ∀ t s, match B.nodes t s with
    | .split _ _ => False
    | _ => True

/-- Reachability at a specified layer; each transition consumes one
layer rather than one input symbol (Lemma 12). -/
def HolzerBPReach {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) : ℕ → Fin B.width → Prop
  | 0, s => s = B.start
  | t + 1, s =>
    ∃ (h : t < B.depth) (r : Fin B.width),
      HolzerBPReach B x t r ∧ HolzerBranchStep x (B.nodes ⟨t, h⟩ r) s

/-- Existential acceptance at the final layer (Lemma 12). -/
def HolzerBPAccepts {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) : Prop :=
  ∃ s, HolzerBPReach B x B.depth s ∧ s ∈ B.final

/-- A finite binary word supplies exactly its actual input variables,
without padding or introducing a dummy variable (Lemma 12). -/
def HolzerBPInput (w : List Bool) : Fin w.length → Bool :=
  fun i => w[i.val]'(i.isLt)

/-- Constant relay sanity check (Lemma 12). -/
theorem HolzerBranchStep_relay {n b : ℕ} (x : Fin n → Bool)
    (r s : Fin b) :
    HolzerBranchStep x (.relay r) s ↔ s = r :=
  Iff.rfl

/-- A zero-depth branching program reads no variable (Lemma 12). -/
theorem HolzerBPAccepts_zero {n : ℕ} (B : HolzerLayeredProgram n)
    (x : Fin n → Bool) (h : B.depth = 0) :
    HolzerBPAccepts B x ↔ B.start ∈ B.final := by
  unfold HolzerBPAccepts
  rw [h]
  constructor
  · intro ha
    obtain ⟨s, hs, hf⟩ := ha
    change s = B.start at hs
    subst s
    exact hf
  · intro hf
    exact ⟨B.start, rfl, hf⟩

/-- Binary languages recognized by nonuniform, adjacent-layer
programs of width O((n+2)^k) and polynomial depth. Constants and
exponents are common to the family, not chosen afresh at each n
(Lemma 12). -/
def HolzerBPClass (k : ℕ) (det : Bool) : HolzerBinaryClass :=
  {L | 0 < k ∧
    ∃ (B : (n : ℕ) → HolzerLayeredProgram n) (C D e : ℕ),
      0 < C ∧ 0 < D ∧
      (∀ n, (B n).width ≤ C * (n + 2) ^ k ∧
        (B n).depth ≤ D * (n + 1) ^ e ∧
        (det = true → HolzerBPDeterministic (B n))) ∧
      ∀ w, w ∈ L ↔ HolzerBPAccepts (B w.length) (HolzerBPInput w)}

/-- Lemma 12 (repaired): deterministic and nondeterministic two-way
Nu classes equal the corresponding adjacent-layer branching-program
classes at the same positive head-count/width exponent.

Audit M1: the printed statement does not repeat the leveled hypothesis,
but the proof uses consecutive levels. In a DAG with paths s-u-v and
s-u'-u''-v, shortest-distance layers need not be adjacent along every
edge. No general fixed-width normalization is claimed.
Audit E7/E8/M5: width is bounded by C*(n+2)^k, not literally n^k at
n=0; all Nu slots must execute. Resetting a head across a tape can take
n+1 unit steps, so the printed O(depth*width) elementary time estimate
is not justified. Only polynomial depth/time is frozen. -/
def HolzerLemmaTwelveStatement : Prop :=
  ∀ k : ℕ, 0 < k → ∀ det : Bool,
    HolzerNuClass Bool k det false = HolzerBPClass k det


end Agafonov.Holzer
