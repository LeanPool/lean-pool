/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Strip

/-! # Finite horizontal and vertical lattice crossings

Only endpoint separation is used; either walk may intersect itself.
-/

public section

open AhlbergHoffman.Planar SimpleGraph

namespace AhlbergHoffman.Strict.R415.P1

/-- A vertical crossing meets a horizontal crossing; detours used in the proof
lie strictly below and above the horizontal crossing. -/
theorem exists_mem_support_of_rectangle {p p' q q' : ℤ × ℤ}
    (P : squareLattice.Walk p p') (Q : squareLattice.Walk q q') (N M : ℤ)
    (hP : ∀ x ∈ P.support, N ≤ x.1 ∧ x.1 ≤ M)
    (hQ : ∀ x ∈ Q.support, N ≤ x.1 ∧ x.1 ≤ M)
    (hq : q.1 = N) (hq' : q'.1 = M)
    (hheight : ∀ x ∈ Q.support, p.2 < x.2 ∧ x.2 < p'.2) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  have hp := hP p P.start_mem_support
  have hp' := hP p' P.end_mem_support
  let A := hWalk p.2 N p.1
  let B := hWalk p'.2 p'.1 M
  let T := A.append (P.append B)
  have hA : ∀ x ∈ A.support, N ≤ x.1 ∧ x.1 ≤ M := by
    intro x hx
    have h := mem_support_hWalk hx
    omega
  have hB : ∀ x ∈ B.support, N ≤ x.1 ∧ x.1 ≤ M := by
    intro x hx
    have h := mem_support_hWalk hx
    omega
  have hT : ∀ x ∈ T.support, N ≤ x.1 ∧ x.1 ≤ M :=
    forall_support_append A (P.append B) hA (forall_support_append P B hP hB)
  obtain ⟨x, hxT, hxQ⟩ := exists_mem_support_of_strip T Q hT hQ rfl hq rfl hq'
    (hheight q Q.start_mem_support).1 (hheight q' Q.end_mem_support).2
  have hx : x ∈ A.support ∨ x ∈ P.support ∨ x ∈ B.support := by
    simpa only [T, Walk.mem_support_append_iff] using hxT
  rcases hx with hx | hx | hx
  · have hy := (mem_support_hWalk hx).1
    exact False.elim ((hheight x hxQ).1.ne hy.symm)
  · exact ⟨x, hx, hxQ⟩
  · have hy := (mem_support_hWalk hx).1
    exact False.elim ((hheight x hxQ).2.ne hy)

end AhlbergHoffman.Strict.R415.P1
