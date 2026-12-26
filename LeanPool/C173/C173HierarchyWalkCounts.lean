/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.GraphJetWalks
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! Exact matrix basis readback for the private-interior walk count in
C173 §5.2: each positive power counts all ordinary walks, with coincidences. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace C173.Hierarchy

open Call04

private theorem readSize_eq_card (A : Type) [Fintype A] :
    readSize (SizeSet A) = Fintype.card A := by
  classical
  let e := Fintype.equivFin A
  have h : ∃ n, SizeSet A n := ⟨Fintype.card A, e, e.symm, e.left_inv, e.right_inv⟩
  unfold readSize
  rw [dite_eq_left h]
  obtain ⟨f,g,hl,hr⟩ := Classical.choose_spec h
  let eq : A ≃ Fin (Classical.choose h) := ⟨f,g,hl,hr⟩
  simpa using (Fintype.card_congr eq).symm

/-- The compatible private interiors of a specified (k+1)-step arm. -/
def interiors {U : Type} (G : SimpleGraph U) (k : ℕ) (u v : U) :=
  { z : Fin k → U // WalkOK G.Adj k u v z }

private def interiorsZeroEquiv {U : Type} (G : SimpleGraph U) (u v : U) :
    interiors G 0 u v ≃ Subtype (fun _ : Unit ↦ G.Adj u v) where
  toFun z := ⟨(),z.property.1 rfl⟩
  invFun z := ⟨Fin.elim0, fun _ ↦ z.property, by omega,
    fun i h ↦ by omega, fun i _ h ↦ by omega⟩
  left_inv z := Subtype.ext (funext fun i ↦ Fin.elim0 i)
  right_inv z := Subtype.ext (Subsingleton.elim _ _)

private def interiorsSuccEquiv {U : Type} (G : SimpleGraph U) (k : ℕ) (u v : U) :
    interiors G (k+1) u v ≃ Σ z : {x : U // G.Adj u x}, interiors G k z v where
  toFun z := by
    refine ⟨⟨z.val 0,z.property.2.1 (Nat.zero_lt_succ k)⟩, ⟨Fin.tail z.val, ?_⟩⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      subst k
      exact z.property.2.2.2 0 (by simp) (by simp)
    · intro h
      exact z.property.2.2.1 0 (by omega)
    · intro i hi
      exact z.property.2.2.1 (i+1) (by omega)
    · intro i hi h
      exact z.property.2.2.2 (i+1) (by omega) (by omega)
  invFun z := by
    refine ⟨Fin.cons z.1.val z.2.val, ?_⟩
    refine ⟨by omega,?_,?_,?_⟩
    · intro _
      exact z.1.property
    · intro i h
      cases i with
      | zero => exact z.2.property.2.1 (by omega)
      | succ i => exact z.2.property.2.2.1 i (by omega)
    · intro i hi h
      cases i with
      | zero => exact z.2.property.1 (by omega)
      | succ i => exact z.2.property.2.2.2 i (by omega) (by omega)
  left_inv z := by
    apply Subtype.ext
    exact Fin.cons_self_tail z.val
  right_inv z := by
    obtain ⟨z,h⟩ := z
    congr 1

noncomputable instance interiorsFintype {U : Type} [Fintype U] (G : SimpleGraph U)
    (k : ℕ) (u v : U) : Fintype (interiors G k u v) := by
  classical
  unfold interiors
  infer_instance

/-- Number of literal compatible private interiors for one positive arm. -/
def armCard {U : Type} [Fintype U] (G : SimpleGraph U) (k : ℕ) (u v : U) : ℕ :=
  Fintype.card (interiors G k u v)

/-- Exact one-edge and recursive positive walk count for a literal arm. -/
theorem armCard_zero {U : Type} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj] (u v : U) :
    armCard G 0 u v = if G.Adj u v then 1 else 0 := by
  rw [armCard, Fintype.card_congr (interiorsZeroEquiv G u v)]
  split <;> rename_i h
  · have he : Subtype (fun _ : Unit ↦ G.Adj u v) ≃ Unit :=
      ⟨Subtype.val, (fun x ↦ ⟨x,h⟩), (fun _ ↦ rfl), (fun _ ↦ rfl)⟩
    simpa using Fintype.card_congr he
  · have he : IsEmpty (Subtype (fun _ : Unit ↦ G.Adj u v)) := ⟨fun z ↦ h z.property⟩
    exact @Fintype.card_of_isEmpty _ _ he

/-- Adding the first interior chooses the next site, with no injectivity or
distinct-label restriction. -/
theorem armCard_succ {U : Type} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (k : ℕ) (u v : U) :
    armCard G (k+1) u v = ∑ z : U, if G.Adj u z then armCard G k z v else 0 := by
  rw [armCard, Fintype.card_congr (interiorsSuccEquiv G k u v), Fintype.card_sigma]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun z : U ↦ G.Adj u z))
    (by simp) (fun z ↦ armCard G k z v)).symm

/-- The literal finite-interior count is exactly the positive power of the
adjacency matrix, even when the two endpoints coincide. -/
theorem armCard_eq_adjMatrix_pow {U : Type} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (k : ℕ) (u v : U) :
    armCard G k u v = (G.adjMatrix ℕ ^ (k+1)) u v := by
  induction k generalizing u v with
  | zero =>
    rw [armCard_zero]
    simp [SimpleGraph.adjMatrix]
  | succ k ih =>
    rw [armCard_succ, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [← ih z v]
    by_cases h : G.Adj u z <;> simp [SimpleGraph.adjMatrix, h]

private def walkAssignmentEquiv {U : Type} {c p : ℕ}
    (D : Diagram c p) (G : SimpleGraph U) :
    WalkAssignment D G.Adj ≃
      Σ site : Fin c → U, (e : Fin p) → interiors G (D.k e) (site (D.src e)) (site (D.dst e)) where
  toFun a := ⟨a.orig, fun e ↦ ⟨a.inside e,a.ok e⟩⟩
  invFun a := ⟨a.1, fun e ↦ (a.2 e).val, fun e ↦ (a.2 e).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The retained diagram hom-count has the actual matrix-power site sum:
one image choice for each center and independent private interiors on all arms. -/
theorem walkCount_eq_site_arm_sum {U : Type} [Fintype U] {c p : ℕ}
    (D : Diagram c p) (G : SimpleGraph U) :
    walkCount D G.Adj = ∑ site : Fin c → U,
      ∏ e : Fin p, armCard G (D.k e) (site (D.src e)) (site (D.dst e)) := by
  classical
  let e := walkAssignmentEquiv D G
  let m : Matching _ _ := ⟨e,e.symm,e.left_inv,e.right_inv⟩
  unfold walkCount
  rw [m.size, readSize_eq_card, Fintype.card_sigma]
  simp only [Fintype.card_pi, armCard]

end C173.Hierarchy
