/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.HX.Matrix
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Iso
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Arity
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HPerm

/-!
# Internal binary sums

The left and right parts of an element of an internal sum, and functions defined by cases on them.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.UnionObj

open NSA

variable {I J : Obj.{0}}

/-- The proposition that the element `z` of the union object lies on the left. -/
@[internal] def onLeft (z : UnionObj I J) : Prop := ★(z.isLeft = true)

/-- The element of `I` extracted from a left element `z`. -/
@[internal] def getLeft (z : UnionObj I J) (h : onLeft z) : I := ★(z.getLeft h)
/-- The right component of a sum element that is not on the left. -/
def rightOf {α β : Type} (z : α ⊕ β) (h : z.isLeft ≠ true) : β :=
  z.getRight (by cases z <;> simp_all)

/-- The element of `J` extracted from an element `z` not on the left. -/
@[internal] def getRight (z : UnionObj I J) (h : ¬ onLeft z) : J :=
  ★(rightOf z h)

open Classical in
/-- Case split for legal functions. -/
def fork {α : Type*} (l : I → α) (r : J → α) (z : UnionObj I J) : α :=
  if h : onLeft z then l (getLeft z h) else r (getRight z h)

@[simp] theorem fork_left {α : Type*} (l : I → α) (r : J → α) (i : I) :
    fork l r (left i) = l i := by
  have h : onLeft (left (J := J) i) := by standardize; rfl
  rw [fork, dite_eq_left h, show getLeft _ h = i by standardize with h; rfl]

@[simp] theorem fork_right {α : Type*} (l : I → α) (r : J → α) (j : J) :
    fork l r (right j) = r j := by
  have h : ¬onLeft (right (I := I) j) := by standardize; simp
  rw [fork, dite_eq_right h, show getRight _ h = j by standardize with h; rfl]

@[legal] theorem plot_fork {T : Probe} {I J : T → Obj.{0}} {α : T → Type*} {S : Space}
    [∀ t, Law (α t) S]
    {l : ∀ t, I t → α t} {r : ∀ t, J t → α t}
    (hI : Plot I) (hJ : Plot J) (hl : Plot l) (hr : Plot r) :
    Plot (fun t => fork (l t) (r t)) := by unfold fork; legal

end OAI.NumberTheory.RankCircuits.Harp.UnionObj

namespace OAI.NumberTheory.RankCircuits.HX

open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

open Harp
namespace Obj

/-- Move a power through a sum-index. See also `powProd`, `prodPow`, `powSigma`,
`powSwap`, `repow`, `powUnit`. -/
def powSum (X : C.Obj) (I J : NSA.Obj.{0}) [G.Small I] [G.Small J] :
    X.pow (UnionObj I J) ≃ₕ X.pow I ×ₕ X.pow J where
  hom := Hom.pair (Hom.pi fun i => Hom.eval _ (UnionObj.left i))
      (Hom.pi fun j => Hom.eval _ (UnionObj.right j))
  bijective := Hom.bijective_of_inverse (Hom.pi (UnionObj.fork
      (fun i => (Hom.eval _ i).comp (Hom.fst _ _))
      (fun j => (Hom.eval _ j).comp (Hom.snd _ _)))) (by
      intro x
      ext z
      rw [Hom.eval_pi]
      rcases UnionObj.cases z with (⟨i,rfl⟩ | ⟨j,rfl⟩) <;> simp (disch := licit)) (by
      intro x
      apply El.ext <;> ext <;> simp (disch := licit))

@[legal] theorem legal_powSum : Legal (@powSum G kx C) := by unfold powSum; legal

section
variable [G.Small I] [G.Small J] {X : C.Obj}

@[simp] theorem powSum_left (x : (X.pow (UnionObj I J)).El s) (i : I) :
    ((X.powSum I J) x).fst.eval i = x.eval (UnionObj.left i) := by
  simp (disch := licit) [powSum]

@[simp] theorem powSum_right (x : (X.pow (UnionObj I J)).El s) (j : J) :
    ((X.powSum I J) x).snd.eval j = x.eval (UnionObj.right j) := by
  simp (disch := licit) [powSum]

@[simp] theorem powSum_symm_left (x : (X.pow I ×ₕ X.pow J).El s) (i : I) :
    ((X.powSum I J).symm x).eval (UnionObj.left i) = x.fst.eval i := by
  rw [← powSum_left, Iso.apply_symm_apply]

@[simp] theorem powSum_symm_right (x : (X.pow I ×ₕ X.pow J).El s) (j : J) :
    ((X.powSum I J).symm x).eval (UnionObj.right j) = x.snd.eval j := by
  rw [← powSum_right, Iso.apply_symm_apply]

end

/-- The isomorphism identifying the power over `I ×ᵢ J` with the iterated power `(X.pow J).pow I`.
-/
def powProd (X : C.Obj) (I J : NSA.Obj.{0}) [G.Small I] [G.Small J] :
    X.pow (I ×ᵢ J) ≃ₕ (X.pow J).pow I where
  hom := Hom.pi fun i => Hom.pi fun j => Hom.eval _ (ipair i j)
  bijective := Hom.bijective_of_inverse
    (Hom.pi fun z =>
        (Hom.eval (fun _ : J => X) (isnd z)).comp (Hom.eval (fun _ : I => X.pow J) (ifst z)))
    (by intro; ext; simp (disch := licit)) (by intro; ext; simp (disch := licit))

@[legal] theorem legal_powProd : Legal (@powProd G kx C) := by unfold powProd; legal

section
variable [G.Small I] [G.Small J] {X : C.Obj}

@[simp] theorem powProd_eval (x : (X.pow (I ×ᵢ J)).El s) (i : I) (j : J) :
    (((X.powProd I J) x).eval i).eval j = x.eval (ipair i j) := by
  simp (disch := licit) [powProd]

@[simp] theorem powProd_symm_eval (x : ((X.pow J).pow I).El s) (z : I ×ᵢ J) :
    ((X.powProd I J).symm x).eval z = (x.eval (ifst z)).eval (isnd z) := by
  nth_rw 1 [← ipair_eta z]
  rw [← powProd_eval, Iso.apply_symm_apply]

end

/-- The isomorphism from the power of `X` over a sigma object to the product of the powers. -/
def powSigma (X : C.Obj) {I : NSA.Obj.{0}} [G.Small I] (J : I ⟶ᵢ fixed (Type))
    [∀ i, G.Small (J i)] :
    X.pow (ISigma J) ≃ₕ (Πₕ i, X.pow (J i)) where
  hom := Hom.pi fun i => Hom.pi fun j => Hom.eval _ (ISigma.mk i j)
  bijective := Hom.bijective_of_inverse
    (Hom.pi fun z : ISigma J => (Hom.eval (fun _ => X) (ISigma.snd z)).comp
      (Hom.eval (fun i : I => X.pow (J i)) (ISigma.fst z)))
    (by intro; ext; simp (disch := licit))
    (by
      intro x; ext i j
      rw [Hom.eval_pi, Hom.eval_pi, Hom.eval_apply, Hom.eval_pi, Hom.comp_apply,
        Hom.eval_apply, Hom.eval_apply]
      exact ISigma.apply_mk (fun i j => (x.eval i).eval j) i j)

@[legal] theorem legal_powSigma : Legal (@powSigma G kx C) := by unfold powSigma; legal

section
variable [G.Small I] {J : I ⟶ᵢ fixed (Type)} [∀ i, G.Small (J i)] {X : C.Obj}

@[simp] theorem powSigma_eval (x : (X.pow (ISigma J)).El s) (i : I) (j : J i) :
    (((X.powSigma J) x).eval i).eval j = x.eval (ISigma.mk i j) := by
  simp (disch := licit) [powSigma]

@[simp] theorem powSigma_symm_eval_mk (x : (Πₕ i, X.pow (J i)).El s) (i : I) (j : J i) :
    ((X.powSigma J).symm x).eval (ISigma.mk i j) = (x.eval i).eval j := by
  rw [← powSigma_eval, Iso.apply_symm_apply]

theorem powSigma_symm_eval (x : (Πₕ i, X.pow (J i)).El s) (z : ISigma J) :
    ((X.powSigma J).symm x).eval z = (x.eval (ISigma.fst z)).eval (ISigma.snd z) := by
  nth_rw 1 [← ISigma.eta z]
  rw [powSigma_symm_eval_mk]

end

/-- The isomorphism from the power of a product `X ×ₕ Y` to the product of the powers. -/
def prodPow (X Y : C.Obj) (I : NSA.Obj.{0}) [G.Small I] :
    (X ×ₕ Y).pow I ≃ₕ X.pow I ×ₕ Y.pow I where
  hom := ((Hom.fst X Y).pow I).pair ((Hom.snd X Y).pow I)
  bijective := Hom.bijective_of_inverse
    (Hom.pi fun i => (Hom.eval (fun _ => X) i).prod (Hom.eval (fun _ => Y) i))
    (by intro; apply El.pi_ext; simp (disch := licit))
    (by intro; apply El.ext <;> apply El.pi_ext <;> simp (disch := licit))

@[legal] theorem legal_prodPow : Legal (@prodPow G kx C) := by unfold prodPow; legal

section
variable [G.Small I] {X Y : C.Obj}

@[simp] theorem prodPow_fst (z : ((X ×ₕ Y).pow I).El s) (i : I) :
    ((prodPow X Y I) z).fst.eval i = (z.eval i).fst := by simp [prodPow]

@[simp] theorem prodPow_snd (z : ((X ×ₕ Y).pow I).El s) (i : I) :
    ((prodPow X Y I) z).snd.eval i = (z.eval i).snd := by simp [prodPow]

@[simp] theorem prodPow_symm_eval (z : (X.pow I ×ₕ Y.pow I).El s) (i : I) :
    ((prodPow X Y I).symm z).eval i = (z.fst.eval i).pair (z.snd.eval i) := by
  apply El.ext
  · rw [← prodPow_fst, Iso.apply_symm_apply, El.fst_pair]
  · rw [← prodPow_snd, Iso.apply_symm_apply, El.snd_pair]

end

/-- The isomorphism between powers of `X` induced by an equivalence `e` of index objects. -/
def repow (X : C.Obj) {I J : NSA.Obj.{0}} [G.Small I] [G.Small J] (e : HEquiv I J) :
    X.pow I ≃ₕ X.pow J where
  hom := Hom.pi fun j => Hom.eval _ (hsymm e j)
  bijective := Hom.bijective_of_inverse (Hom.pi fun i => Hom.eval _ (e i))
    (by intro; ext; simp (disch := licit))
    (by intro; ext; simp (disch := licit))

@[legal] theorem legal_repow : Legal (@repow G kx C) := by unfold repow; legal

section
variable [G.Small I] [G.Small J] {X : C.Obj}

@[simp] theorem repow_eval (x : (X.pow I).El s) (e : HEquiv I J) (j : J) :
    ((X.repow e) x).eval j = x.eval (hsymm e j) := by simp (disch := licit) [repow]

@[simp] theorem repow_symm (e : HEquiv I J) : (X.repow e).symm = X.repow (hsymm e) := by
  apply Iso.ext; intro x
  apply (X.repow e).injective
  rw [Iso.apply_symm_apply]
  ext; simp

@[simp] theorem repow_trans [G.Small K] (e : HEquiv I J) (f : HEquiv J K) :
    (X.repow e).trans (X.repow f) = X.repow (hetrans e f) := by
  ext x k
  have : hsymm (hetrans e f) k = hsymm e (hsymm f k) := by standardize; rfl
  simp [this]

end

/-- The equivalence swapping the factors of `I ×ᵢ J`. -/
@[internal] def turn (I J : NSA.Obj.{0}) : HEquiv (I ×ᵢ J) (J ×ᵢ I) :=
  ★(Equiv.prodComm I J)

/-- The isomorphism exchanging the order of the iterated powers of `X` by `I` and `J`. -/
def powSwap (X : C.Obj) (I J : NSA.Obj.{0}) [G.Small I] [G.Small J] :
    (X.pow I).pow J ≃ₕ (X.pow J).pow I :=
  (X.powProd J I).symm.trans <| (X.repow (turn J I)).trans <| X.powProd I J

@[legal] theorem legal_powSwap : Legal (@powSwap G kx C) := by unfold powSwap; legal

section
variable [G.Small I] [G.Small J] {X : C.Obj}

@[simp] theorem powSwap_eval (x : ((X.pow I).pow J).El s) (i : I) (j : J) :
    (((X.powSwap I J) x).eval i).eval j = (x.eval j).eval i := by
  have : hsymm (turn J I) (ipair i j) = ipair j i := by standardize; rfl
  simp [powSwap, this]

@[simp] theorem powSwap_symm : (X.powSwap I J).symm = X.powSwap J I := by
  apply Iso.ext; intro x
  apply (X.powSwap I J).injective
  rw [Iso.apply_symm_apply]
  ext; simp

end

/-- The isomorphism between the power of `X` over the unit object and `X`. -/
def powUnit (X : C.Obj) : X.pow (fixed Unit) ≃ₕ X where
  hom := Hom.eval _ (std ())
  bijective := Hom.bijective_of_inverse (Hom.diag _ _) (by
    intro x; ext i
    have : i = std () := by standardize; rfl
    subst i; simp) (by intro; simp)

@[legal] theorem legal_powUnit : Legal (@powUnit G kx C) := by unfold powUnit; legal

@[simp] theorem powUnit_apply {X : C.Obj} (x : (X.pow (fixed Unit)).El s) :
    X.powUnit x = x.eval (std ()) := rfl

@[simp] theorem powUnit_symm_eval {X : C.Obj} (x : X.El s) (i : fixed Unit) :
    (X.powUnit.symm x).eval i = x := by
  have : i = std () := by standardize; rfl
  rw [this, ← powUnit_apply, Iso.apply_symm_apply]

end Obj
end OAI.NumberTheory.RankCircuits.HX
