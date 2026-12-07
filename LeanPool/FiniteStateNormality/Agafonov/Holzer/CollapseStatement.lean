/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.BranchingProgram
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.Trajectory

/-!
# Nonuniform data-independent head collapse

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, TCS 286 (2002), 97–116, Theorem 10 and Corollary 11.

The contracts use binary inputs and two-way movement. The paper-phase
§3.4 and cold audit §2.3 establish the scope for all three trajectory
conventions: defined-time (P), full/padded (F), and synchronized (U).
Nonuniform schedule selection works already under P, and the replay
simulator satisfies U. No such normalization is asserted for uniform
machines, and no one-way head collapse is included.

The name nonuniform-NC¹ is left to the external characterization.
The forward constant-width simulation is a direction of Corollary 11,
not an additional standalone statement in the paper-phase plan.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- Holzer, §2 and Corollary 11: binary languages recognized by
nonuniform adjacent-layer branching programs of constant width and
polynomial depth. As in `HolzerBPClass`, the family and its bounds
are quantified outside the input length, and a true determinism flag
requires deterministic programs. Unlike the positive-exponent width
bound of Lemma 12, the width bound here is independent of input length.
The family includes length zero. -/
def HolzerConstantWidthBPClass (det : Bool) : HolzerBinaryClass :=
  {L |
    ∃ (B : (n : ℕ) → HolzerLayeredProgram n) (C D e : ℕ),
      0 < C ∧ 0 < D ∧
      (∀ n, (B n).width ≤ C ∧
        (B n).depth ≤ D * (n + 1) ^ e ∧
        (det = true → HolzerBPDeterministic (B n))) ∧
      ∀ w, w ∈ L ↔ HolzerBPAccepts (B w.length) (HolzerBPInput w)}

/-- Holzer, Theorem 10, machine-class content: for each positive head
count the binary two-way nonuniform data-independent class equals
its one-head counterpart. This covers the deterministic and
nondeterministic classes, separately for each of P, F and U
(paper-phase §3.4; cold audit §2.3). -/
def HolzerTheoremTenStatement : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (det : Bool) (mode : HolzerTrajectory),
    HolzerNuDiClass Bool k det false mode =
      HolzerNuDiClass Bool 1 det false mode

/-- Holzer, Corollary 11: membership in some positive-head binary
two-way nonuniform data-independent class is equivalent to recognition
by a constant-width polynomial-depth leveled branching-program family.
The equivalence holds for every positive head count, with matching
determinism flags, and for each of P, F and U
(paper-phase §3.4; cold audit §2.3). -/
def HolzerCorollaryElevenStatement : Prop :=
  ∀ (det : Bool) (mode : HolzerTrajectory) (L : Set (List Bool)),
    ((∃ k : ℕ, 0 < k ∧ L ∈ HolzerNuDiClass Bool k det false mode) ↔
      L ∈ HolzerConstantWidthBPClass det) ∧
    (∀ k : ℕ, 0 < k →
      (L ∈ HolzerNuDiClass Bool k det false mode ↔
        L ∈ HolzerConstantWidthBPClass det))

end Agafonov.Holzer
