/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.PassageDifferenceOnTail
import Lean.Elab.Tactic.Omega

/-!
# Displacements in finite tail passage differences

A finite passage difference compares two passages with the same terminal vertex. We express it
in displacement coordinates for the Busemann bounds in Theorem 3.4 of arXiv:1510.00860v2.
-/

public section

open LPPDifferentiability

namespace LPP.Busemann

/-- A horizontal tail difference compares passages to the same terminal vertex.
Moving the start one step east reduces the horizontal displacement by one. -/
theorem passageDifferenceOnTail_eq_horizontal
    (ω : Environment) (x : Lattice) (v : ℕ → ℕ × ℕ) (N : ℕ)
    (hreach : ∀ n : ℕ, N ≤ n →
      x ≤ latticeEndpoint (v n) ∧
        x + finiteEdgeStep 0 ≤ latticeEndpoint (v n))
    (n : {n : ℕ // N ≤ n}) :
    let d : ℕ × ℕ :=
      ((((v n.val).1 : ℤ) - x.1).toNat, (((v n.val).2 : ℤ) - x.2).toNat)
    passageDifferenceOnTail ω x 0 v N hreach n =
      lastPassage ω x d - lastPassage ω (x + (1, 0)) (d.1 - 1, d.2) := by
  have hsubOne (a : ℤ) : (a - 1).toNat = a.toNat - 1 := by omega
  have hstep : finiteEdgeStep 0 = (1, 0) := by simp [finiteEdgeStep]
  have hdisplacement :
      ((((v n.val).1 : ℤ) - (x.1 + 1)).toNat) =
        ((((v n.val).1 : ℤ) - x.1).toNat - 1) := by
    have hsub : ((v n.val).1 : ℤ) - (x.1 + 1) =
        (((v n.val).1 : ℤ) - x.1) - 1 := by omega
    rw [hsub, hsubOne]
  simp only [passageDifferenceOnTail, orderedPassage, latticeEndpoint, hstep,
    Prod.fst_add, Prod.snd_add, Int.add_zero]
  rw [hdisplacement]

/-- A vertical tail difference compares passages to the same terminal vertex.
Moving the start one step north reduces the vertical displacement by one. -/
theorem passageDifferenceOnTail_eq_vertical
    (ω : Environment) (x : Lattice) (v : ℕ → ℕ × ℕ) (N : ℕ)
    (hreach : ∀ n : ℕ, N ≤ n →
      x ≤ latticeEndpoint (v n) ∧
        x + finiteEdgeStep 1 ≤ latticeEndpoint (v n))
    (n : {n : ℕ // N ≤ n}) :
    let d : ℕ × ℕ :=
      ((((v n.val).1 : ℤ) - x.1).toNat, (((v n.val).2 : ℤ) - x.2).toNat)
    passageDifferenceOnTail ω x 1 v N hreach n =
      lastPassage ω x d - lastPassage ω (x + (0, 1)) (d.1, d.2 - 1) := by
  have hsubOne (a : ℤ) : (a - 1).toNat = a.toNat - 1 := by omega
  have hstep : finiteEdgeStep 1 = (0, 1) := by simp [finiteEdgeStep]
  have hdisplacement :
      ((((v n.val).2 : ℤ) - (x.2 + 1)).toNat) =
        ((((v n.val).2 : ℤ) - x.2).toNat - 1) := by
    have hsub : ((v n.val).2 : ℤ) - (x.2 + 1) =
        (((v n.val).2 : ℤ) - x.2) - 1 := by omega
    rw [hsub, hsubOne]
  simp only [passageDifferenceOnTail, orderedPassage, latticeEndpoint, hstep,
    Prod.fst_add, Prod.snd_add, Int.add_zero]
  rw [hdisplacement]

end LPP.Busemann
