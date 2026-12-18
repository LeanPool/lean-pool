/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Planar
public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.BoundaryFlow

/-! Face weights are measured in turns, as in `scalarRotation`. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open OAI.KervaireFlow

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V)

/-- The quotient of the darts by the cycles of the face permutation. -/
abbrev Faces := Quotient (orbit C.ribbon.face)

/-- The face containing the indicated dart. -/
abbrev faceOf (d : D) : C.Faces := Quotient.mk _ d

theorem faceOf_step (d : D) : C.faceOf (C.ribbon.σ (C.ribbon.θ d)) = C.faceOf d :=
  (Quotient.sound (s := orbit C.ribbon.face) (Relation.EqvGen.rel d _ rfl)).symm

variable [Fintype D]

omit [Fintype D] in
/-- The quotient by the face permutation is connected by dual band steps. -/
theorem dualConnected [Finite D] (hc : C.ribbon.Connected) :
    ∀ x y, Relation.ReflTransGen (Adj C.faceOf C.ribbon.θ) x y := by
  let := Fintype.ofFinite D
  apply dual_connected C.faceOf (fun z => ⟨z.out, z.out_eq⟩)
    C.ribbon.σ C.ribbon.θ C.ribbon.involutive C.faceOf_step
  intro d e
  apply OAI.KervaireRibbon.reachable_of_component
  rw [C.ribbon.connected_iff.mp hc]
  trivial

open scoped Classical in
/-- Any zero-sum prescription is obtained from opposite weights on each band. -/
theorem exists_faceFlow (hc : C.ribbon.Connected) (root : C.Faces)
    (η : C.Faces → ℝ) (hη : ∑ z, η z = 0) :
    ∃ γ : D → ℝ, (∀ d, γ (C.ribbon.θ d) = -γ d) ∧
      ∀ z, (∑ d, if C.faceOf d = z then γ d else 0) = η z := by
  obtain ⟨γ, hγ, hd⟩ :=
    exists_flow C.faceOf C.ribbon.θ C.ribbon.involutive (C.dualConnected hc) root η hη
  refine ⟨γ, hγ, fun z => ?_⟩
  rw [← hd z]
  apply Finset.sum_congr rfl
  intro d _
  by_cases he : C.faceOf d = z <;> simp [he]

open scoped Classical in
/-- The distinguished face receives the opposite of the total assigned to
the other faces. This includes the case of just one face. -/
def faceTurns (root : C.Faces) (ε : ℝ) (z : C.Faces) : ℝ :=
  (if z = root then (Fintype.card C.Faces : ℝ) * ε else 0) - ε

open scoped Classical in
theorem faceTurns_root (root : C.Faces) (ε : ℝ) :
    C.faceTurns root ε root = ((Fintype.card C.Faces : ℝ) - 1) * ε := by
  simp [faceTurns, sub_mul]

open scoped Classical in
theorem faceTurns_other (root : C.Faces) (ε : ℝ) {z : C.Faces} (hz : z ≠ root) :
    C.faceTurns root ε z = -ε := by
  simp [faceTurns, hz]

open scoped Classical in
theorem sum_faceTurns (root : C.Faces) (ε : ℝ) :
    ∑ z, C.faceTurns root ε z = 0 := by
  simp [faceTurns, Finset.sum_sub_distrib]

open scoped Classical in
theorem exists_boundaryFlow (hc : C.ribbon.Connected) (root : C.Faces) (ε : ℝ) :
    ∃ γ : D → ℝ, (∀ d, γ (C.ribbon.θ d) = -γ d) ∧
      ∀ z, (∑ d, if C.faceOf d = z then γ d else 0) = C.faceTurns root ε z :=
  C.exists_faceFlow hc root _ (C.sum_faceTurns root ε)

end IdentitySystem.Diagrams.ClosedDiagram
