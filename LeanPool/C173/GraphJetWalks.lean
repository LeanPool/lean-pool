/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.GraphJetCancel

@[expose] public section

/-! Binding of raw edge maps to independent adjacency-walk choices, and
of zero-length walk constraints to the quotient of the original centers. -/
namespace C173.Call04

/-- Explicit bijection, using only the stock Lean library. -/
structure Matching (A B : Type) where
  /-- The forward map of the explicit bijection. -/
  toFun : A → B
  /-- The inverse map of the explicit bijection. -/
  invFun : B → A
  left : ∀ a, invFun (toFun a) = a
  right : ∀ b, toFun (invFun b) = b

theorem Matching.size {A B} (m : Matching A B) : readSize (SizeSet A) = readSize (SizeSet B) := by
  apply congrArg readSize
  funext n
  apply propext
  constructor
  · rintro ⟨f,g,l,r⟩
    exact ⟨fun b => f (m.invFun b), fun i => m.toFun (g i),
      fun b => by simp [l,m.right], fun i => by simp [m.left,r]⟩
  · rintro ⟨f,g,l,r⟩
    exact ⟨fun a => f (m.toFun a), fun i => m.invFun (g i),
      fun a => by simp [l,m.left], fun i => by simp [m.right,r]⟩

/-- Delta factors constrain the original site map exactly on the listed
identity pairs. Quot by the generated relation, not an injective site-map
condition and not an identification of private vertices. -/
def quotientMatching {C U : Type} (idPair : C → C → Prop) :
    Matching (Quot idPair → U) {f : C → U // ∀ i j, idPair i j → f i = f j} where
  toFun q := ⟨fun i => q (Quot.mk _ i), fun _ _ h => congrArg q (Quot.sound h)⟩
  invFun f := Quot.lift f.val (fun i j h => f.property i j h)
  left q := by funext a; induction a using Quot.ind; rfl
  right f := by apply Subtype.ext; rfl

/-- Feasibility for **one** specified choice of interior sequence of the
length-(k+1) walk, with endpoints u and v. A length-two return walk has one
private site and two tests, not a forbidden direct loop. -/
def WalkOK {U : Type} (r : U → U → Prop) (k : Nat) (u v : U) (z : Fin k → U) : Prop :=
  (k = 0 → r u v) ∧
  (∀ h : 0 < k, r u (z ⟨0,h⟩)) ∧
  (∀ i (h : i+1 < k), r (z ⟨i,by omega⟩) (z ⟨i+1,h⟩)) ∧
  (∀ i (_ : i+1 = k) (h : i < k), r (z ⟨i,h⟩) v)

/-- Data counted by summing original-site choices and multiplying the numbers
of independent walks for the specified site assignment. -/
structure WalkAssignment {c p U} (D : Diagram c p) (r : U → U → Prop) where
  /-- The assigned site of each original center. -/
  orig : Fin c → U
  /-- The assigned private interior sites of each walk arm. -/
  inside : (e : Fin p) → Fin (D.k e) → U
  ok : ∀ e, WalkOK r (D.k e) (orig (D.src e)) (orig (D.dst e)) (inside e)

/-- A raw homomorphism is determined by its values on the centers and on the
private vertices of each walk; conversely these compatible data glue uniquely. -/
def walkMatching {c p U} (D : Diagram c p) (r : U → U → Prop) :
    Matching {f : Vtx D → U // ∀ x y, Edge D x y → r (f x) (f y)} (WalkAssignment D r) where
  toFun f := {
    orig := fun x => f.val (.inl x)
    inside := fun e i => f.val (.inr ⟨e,i.val,i.isLt⟩)
    ok := fun e => ⟨fun h => f.property _ _ (.direct e h), fun h => f.property _ _ (.first e h),
      fun i h => f.property _ _ (.inside e i h), fun i h _ => f.property _ _ (.last e i h)⟩ }
  invFun a := ⟨fun x => match x with
    | .inl u => a.orig u
    | .inr ⟨e,i,h⟩ => a.inside e ⟨i,h⟩,
    fun _ _ h => by
      cases h with
      | direct e h => exact (a.ok e).1 h
      | first e h => exact (a.ok e).2.1 h
      | inside e i h => exact (a.ok e).2.2.1 i h
      | last e i h => exact (a.ok e).2.2.2 i h (by omega)⟩
  left f := by apply Subtype.ext; funext x; cases x <;> rfl
  right a := by cases a; rfl

/-- Literal assignment count in the polynomial/Wick summand. -/
noncomputable def walkCount {c p U} (D : Diagram c p) (r : U → U → Prop) : Nat :=
  readSize (SizeSet (WalkAssignment D r))

/-- Walk-sum term including any collapsed centers or coincident endpoints.
The theorem needs neither the graphs' spectra to agree nor their connectedness
(those enter only through the upstream common scalar weights). -/
theorem walk_contraction_cancel {c p U V w} (D : Diagram c p) (G : U → U → Prop)
    (H : V → V → Prop) (hG : Simple G) (hH : Simple H) (ha : Agree G H w)
    (hw : 2 ≤ w) (hc : c ≤ w+1) : walkCount D G = walkCount D H :=
  (walkMatching D G).size.symm.trans
    ((raw_contraction_cancel D G H hG hH ha hw hc).trans (walkMatching D H).size)

end C173.Call04
