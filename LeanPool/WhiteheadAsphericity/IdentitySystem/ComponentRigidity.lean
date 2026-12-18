/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Marked
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Planar

/-! Extract a closed diagram from any component covered by row disks.
All indices retain their original row-dependent lengths. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  {r : Ribbon G m D}

/-- Every invariant predicate on darts is constant along each row disk. -/
theorem DiskAtlas.invariant (A : DiskAtlas rows V r) (P : D → Prop)
    (hs : ∀ d, P (r.σ d) ↔ P d) (v : V) (i : (rows (A.row v)).Pos) :
    P (A.disk ⟨v, i⟩) ↔ P (A.disk ⟨v, 0⟩) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih =>
    refine Iff.trans ?_ ih
    by_cases h : A.orient v = 1
    · have hstep := hs (A.disk ⟨v, k.castSucc⟩)
      rw [A.next, ite_eq_left h] at hstep
      simpa only [Row.next, Fin.lastCases_castSucc] using hstep
    · have hstep := hs (A.disk ⟨v, k.succ⟩)
      rw [A.next, ite_eq_right h] at hstep
      simpa only [Row.prev, Fin.cases_succ] using hstep.symm

/-- Restrict the ribbon and all of its labels to a subset preserved by both permutations. -/
def Ribbon.restrict (r : Ribbon G m D) (P : D → Prop)
    (hs : ∀ d, P (r.σ d) ↔ P d) (ht : ∀ d, P (r.θ d) ↔ P d) :
    Ribbon G m (Subtype P) where
  σ := r.σ.subtypePerm hs
  θ := r.θ.subtypePerm ht
  color d := r.color d.val
  sign d := r.sign d.val
  coeff d := r.coeff d.val
  involutive d := Subtype.ext (r.involutive d.val)
  sameColor d := r.sameColor d.val
  opposite d := r.opposite d.val

/-- Restriction to a union of whole vertices preserves the literal atlas.
The first position is the membership test for the vertex subtype. -/
theorem DiskAtlas.restrictRigidity [Finite V] (A : DiskAtlas rows V r)
    (h : OneCorner rows) (P : D → Prop) [Finite (Subtype P)]
    (hs : ∀ d, P (r.σ d) ↔ P d) (ht : ∀ d, P (r.θ d) ↔ P d)
    (hc : (r.restrict P hs ht).Connected) (hp : (r.restrict P hs ht).Planar)
    (u : D → G) (p : D) (hm : P p)
    (hcover : ∀ d, P d → ∃ z, A.disk z = d)
    (hu : ∀ d, P d → d ≠ p → r.coeff d = u (r.θ d) * (u (r.σ d))⁻¹) :
    r.coeff p = u (r.θ p) * (u (r.σ p))⁻¹ := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (Subtype P)
  classical
  let W := {v : V // P (A.disk ⟨v, 0⟩)}
  let f : (Σ v : W, (rows (A.row v.val)).Pos) → Subtype P := fun z =>
    ⟨A.disk ⟨z.1.val, z.2⟩, (A.invariant P hs _ _).mpr z.1.property⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨v, hv⟩, i⟩ ⟨⟨w, hw⟩, j⟩ he
    have heq : (⟨v, i⟩ : Σ v : V, (rows (A.row v)).Pos) = ⟨w, j⟩ :=
      A.disk.injective (congrArg Subtype.val he)
    cases heq
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨d, hd⟩
    obtain ⟨⟨v, i⟩, hi⟩ := hcover d hd
    have hv := (A.invariant P hs v i).mp (hi.symm ▸ hd)
    exact ⟨⟨⟨v, hv⟩, i⟩, Subtype.ext hi⟩
  let A' : DiskAtlas rows W (r.restrict P hs ht) :=
    { row := fun v => A.row v.val
      orient := fun v => A.orient v.val
      polarity := fun v => A.polarity v.val
      disk := ⟨f, hinj⟩
      next := fun v i => Subtype.ext (A.next v.val i)
      color := fun v i => A.color v.val i
      sign := fun v i => A.sign v.val i
      corner := fun v i => A.corner v.val i }
  let C : ClosedDiagram rows (Subtype P) W := ⟨r.restrict P hs ht, A', hsurj⟩
  exact h _ _ C hc hp (fun d => u d.val) ⟨p, hm⟩
    (fun d hd => hu d.val d.property (fun e => hd (Subtype.ext e)))

open Equiv.Perm OAI.KervaireRibbon

/-- Restrict to the orbit of the potentially defective corner. The two
fiber lemmas supply transitivity and Euler equality on the restriction. -/
theorem DiskAtlas.componentRigidity [Finite D] [Finite V]
    (A : DiskAtlas rows V r) (h : OneCorner rows) (hp : r.Planar)
    (u : D → G) (p : D)
    (hcover : ∀ d, components r.σ r.θ p d → ∃ z, A.disk z = d)
    (hu : ∀ d, components r.σ r.θ p d → d ≠ p →
      r.coeff d = u (r.θ d) * (u (r.σ d))⁻¹) :
    r.coeff p = u (r.θ p) * (u (r.σ p))⁻¹ := by
  classical
  let := Fintype.ofFinite D
  let := Fintype.ofFinite V
  classical
  let S := components r.σ r.θ
  let c : Quotient S := Quotient.mk S p
  let P (d : D) := Quotient.mk S d = c
  have hs (d : D) : P (r.σ d) ↔ P d := by
    have he : Quotient.mk S (r.σ d) = Quotient.mk S d :=
      Quotient.sound ((le_sup_left : SameCycle.setoid r.σ ≤ S) SameCycle.rfl.apply_left)
    unfold P
    rw [he]
  have ht (d : D) : P (r.θ d) ↔ P d := by
    have he : Quotient.mk S (r.θ d) = Quotient.mk S d :=
      Quotient.sound ((le_sup_right : SameCycle.setoid r.θ ≤ S) SameCycle.rfl.apply_left)
    unfold P
    rw [he]
  have hmem {d : D} (hd : P d) : S p d := S.symm' (Quotient.exact hd)
  refine A.restrictRigidity h P hs ht ?_ ?_ u p rfl
    (fun d hd => hcover d (hmem hd)) (fun d hd => hu d (hmem hd))
  · exact (r.restrict P hs ht).connected_iff.mpr (fiber_connected r.σ r.θ c)
  · exact (r.restrict P hs ht).planar_iff.mpr
      (planar_fiber r.σ r.θ (r.planar_iff.mp hp) c)

end IdentitySystem.Diagrams
