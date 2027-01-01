/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Normal
public meta import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Normal
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Trop.Tactic

/-!
Valuated linear dependence certificates.

If t = ∑ qᵢxᵢ with qᵢ standard rationals, then t is nonnegative when each
qᵢxᵢ is nonnegative or |xᵢ| ≪ |t|. Similarly for the conclusions "vanishes"
or "nonpositive".
-/

namespace OAI.NumberTheory.RankCircuits.Tropic.X

@[expose] public section

namespace D

open Growth Cash.Proof

attribute [local instance] NF.setup

variable (k : Kit) (signed : Bool) (t : k.K)

/-- `x` is either `Good` of the given sign or negligible compared with `t`. -/
def Cone (minus : Bool) (x : k.K) :=
  Good k signed minus x ∨ x ≺ t

theorem zc : Cone k signed t false 0 :=
  .inl (by cases signed <;> simp [Good])

theorem plus (a b c : k.K)
    (ha : Cone k signed t false a)
    (hb : Cone k signed t false b) (h : AddOK a b c) : Cone k signed t false c := by
  unfold AddOK at h
  cases signed <;> simp only [Cone,Good,Bool.cond_false,Bool.cond_true] at * <;> trop

theorem good (m : Bool) (x a : k.K) (e : x = a) (h : Good k signed m x) :
    Cone k signed t m a := .inl (e ▸ h)
theorem small (m : Bool) (x a : k.K) (e : x = a) (h : ¬ Cmp k 2 t x) :
    Cone k signed t m a := .inr (e ▸ h)

theorem lack (m : Bool) (x a : k.K) (e : x = a) (h : ¬ Promo k m t x) :
    Cone k true t m a := by
  subst a
  by_cases g : Good k true m x
  · exact .inl g
  · exact .inr (fun l => h ⟨l,g⟩)

theorem negate (x y : k.K) (hx : Cone k signed t true x) (h : AddOK x y z) :
    Cone k signed t false y := by
  unfold AddOK z at h
  cases signed <;> simp only [Cone,Good,Bool.cond_false,Bool.cond_true] at * <;> trop

private theorem nCast (n : Nat) : (n:k.K) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; trop
  | succ n ih => rw [Nat.cast_succ]; trop

private theorem coef (i j : Nat) :
    0 ≤ (i:k.K)/((j:k.K)+1) ∧ (i:k.K)/((j:k.K)+1) ≼ 1 := by
  trop [Nat.cast_nonneg (α:=k.K) i, Nat.cast_nonneg (α:=k.K) j, nCast k i]

theorem scale (m : Bool) (i j : Nat) (x y : k.K)
    (hx : Cone k signed t m x)
    (h : MulOK (leaf (cond m ⟨0, i, j⟩ ⟨i, 0, j⟩) eps) x y) :
    Cone k signed t false y := by
  cases signed <;> cases m <;> simp only [MulOK, leaf, val, cond_eq_ite, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_zero, sub_zero, eps, mul_one, Cone, Good, zero_sub, neg_div,
      neg_mul] at * <;>
    trop [coef k i j]

theorem donePos (x : k.K)
    (hx : Cone k signed t false x)
    (eq : t = x) :
    Good k signed false t := by
  subst x
  cases signed <;> simp only [Cone, Good, cond_eq_ite, Bool.false_eq_true, ↓reduceIte] at * <;> trop

theorem doneNeg (x a : k.K)
    (hx : Cone k signed t false x)
    (eq : t = a) (h : AddOK x a z) :
    Good k signed true t := by
  subst a
  unfold AddOK z at h
  cases signed <;> simp only [Cone, Good, cond_eq_ite, Bool.false_eq_true, ↓reduceIte] at * <;> trop

end D
end

public meta section

open Lean
open Cash (Vec Build vl)

namespace Dep

/-- How a term of a dependence is justified: good sign, small, or lacking the sign. -/
inductive Via where
  /-- Good of specified sign (in unsigned mode: zero). -/
  | good
  /-- Strictly smaller than target. -/
  | small
  /-- Either good or small; negative promo literal. Signed mode only. -/
  | lack
deriving Inhabited

/-- A term of a linear dependence: a form, its rational coefficient and its justification. -/
structure Term where
  /-- The linear form appearing in the term. -/
  x : Form
  /-- The rational coefficient of the form. -/
  c : Rat
  /-- The justification of the term's sign or smallness. -/
  via : Via
deriving Inhabited

/--
Signed: derive weak sign; otherwise derive zero.
Required identity ∑ cᵢ polyᵢ = ±target, coefficients nonzero.
-/
structure Claim where
  /-- The flag indicating whether the claim concerns signs. -/
  signed : Bool
  /-- The target linear form of the dependence. -/
  t : Form
  /-- The flag indicating that the linear combination equals the negated target. -/
  minus : Bool
  /-- The array of terms combined to give the target. -/
  body : Array Term
deriving Inhabited

/-- The literal concluding that the target of the claim is good with the stated sign. -/
def Claim.lit (d : Claim) : Lit :=
  d.t.v.good d.signed d.minus

/-- The premise literals of the claim, one for each term according to its justification. -/
def Claim.prem (d : Claim) : Input.M (Array Lit) :=
  d.body.mapM fun u =>
    let x := u.x.v
    let m : Bool := u.c < 0
    match u.via with
    | .good => pure (x.good d.signed m)
    | .small => do return (← Input.cmp (← get).unitScale d.t.v x).flip
    | .lack => do return (← Input.promo m d.t.v x).flip

/-- Bounded recursion implementing `fold`; the first argument limits the depth. -/
private def foldAux (recursionLimit : Nat) (plus : Expr) (terms : Array (Vec × Expr))
    (lo hi : Nat) : Build (Vec × Expr) :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    if lo + 1 < hi then
      let mid := (lo+hi)/2
      let (x,a) ← foldAux bound plus terms lo mid
      let (y,b) ← foldAux bound plus terms mid hi
      let p ← Cash.add x y
      return (p.v,mkApp6 plus (← vl x) (← vl y) (← vl p.v) a b p.pf)
    return terms[lo]!

private def fold (plus : Expr) (terms : Array (Vec × Expr)) (lo hi : Nat) : Build (Vec × Expr) :=
  foldAux 1000000000 plus terms lo hi
/-- Constructs the proof of the claim from the hypotheses for its premises. -/
def Claim.proof (d : Claim) (f : FieldCtx) (hyps : Array Expr) : Build Expr := do
  let fn n := mkApp2 (f.fn n) (atomBool d.signed) d.t.v.e
  let terms ← d.body.mapIdxM fun i u => do
    let x := u.x.poly
    let via := match u.via with
    | .good => fn ``D.good
    | .small => fn ``D.small
    | .lack => mkApp (f.fn ``D.lack) d.t.v.e
    let m := atomBool (u.c < 0)
    let h := mkApp5 via m u.x.v.e (← vl x) (← u.x.eq) hyps[i]!
    if u.c == 1 then return (x,h)
    if u.c == -1 then
      let y := -x
      return (y,mkApp4 (fn ``D.negate) (← vl x) (← vl y) h (← Cash.addOk x y))
    let p ← Cash.mul (.const u.c) x
    return (p.v,mkAppN (fn ``D.scale) #[m,mkRawNatLit u.c.num.natAbs,mkRawNatLit (u.c.den-1),
      ← vl x, ← vl p.v, h,p.pf])
  let (p,h) ← if terms.isEmpty then pure (0,fn ``D.zc)
              else fold (fn ``D.plus) terms 0 terms.size
  if d.minus then
    return mkApp5 (fn ``D.doneNeg) (← vl p) (← vl d.t.poly) h (← d.t.eq)
      (← Cash.addOk p d.t.poly)
  return mkApp3 (fn ``D.donePos) (← vl p) h (← d.t.eq)

/-- Construct certified clause, possibly introducing literals. -/
def Claim.clause (d : Claim) (pc : ProofCache) : Input.M Cdcl.Clause := do
  let prem ← d.prem
  let types := prem.map (← get).sat.prop
  let f := (← get).f
  return ⟨prem.push d.lit.flip, true, .theory do
    let hyps := Array.ofFn fun i : Fin prem.size => mkBVar (prem.size-1-i)
    return lam types (← pc.eval (d.proof f hyps))⟩

end Dep
end
end OAI.NumberTheory.RankCircuits.Tropic.X
