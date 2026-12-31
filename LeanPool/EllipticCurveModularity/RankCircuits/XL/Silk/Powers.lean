/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Silk.Objects

/-!
# Silk prover: powers
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

noncomputable section
variable {F : Type*} [Field F]

/-- The `n`-th power of the span `A`. -/
abbrev spanPow (A : Span F) (n : ℕ) := A ^ n
/-- The predecessor power `A ^ n.pred` of the span `A`. -/
abbrev ghost (A : Span F) (n : ℕ) := A ^ n.pred
/-- The proposition `0 < n`. -/
abbrev positive (n : ℕ) := 0 < n

variable (A B : Span F) (n : ℕ)

lemma positiveLit (n : ℕ) : positive (n+1) := Nat.zero_lt_succ _

lemma powerDiag : ∀ B, M A B B → M (A^n) B B := by
  intro X h
  unfold M at *
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_right h _) ih

lemma ghostDiag : ∀ B, M A B B → M (ghost A n) B B :=
  powerDiag A n.pred

lemma powZeroBack (h : A ^ n ≤ 0) : A ≤ 0 :=
  le_of_eq (eq_zero_of_pow_eq_zero (le_antisymm h bot_le))

lemma powOne (h : 1 ≤ A) : 1 ≤ A ^ n := one_le_pow₀ h

lemma powMono (h : A ≤ B) : A^n ≤ B^n := pow_le_pow_left₀ bot_le h n

lemma powAdd (n m : ℕ) : A^(n+m) = A^n*A^m := pow_add A n m

lemma powZeroEx : A^(0:ℕ) = 1 := pow_zero A

lemma powOneEx : A^(1:ℕ) = A := pow_one A

lemma splitLE (h : positive n) : A ^ n ≤ ghost A n * A :=
  (by rw [ghost, ← pow_succ, show n.pred + 1 = n from Nat.succ_pred_eq_of_pos h])

lemma splitGE (h : positive n) : ghost A n * A ≤ A ^ n :=
  (by rw [ghost, ← pow_succ, show n.pred + 1 = n from Nat.succ_pred_eq_of_pos h])

end

meta section
open Lean

/-- The wire for the proposition `0 < n`. -/
def pos (n : Expr) : Asm Wire :=
  prop (mkApp (mkConst ``positive) n)

/-- Partial splitting of a normalized exponent. -/
def summands? (n : Expr) : Option (Expr × Expr) :=
  if n.isAppOfArity ``Nat.add 2 then some (n.appFn!.appArg!, n.appArg!)
  else if let .lit (.natVal k) := n then
    if k >= 2 && k <= 32 then
      let b := if k <= 6 then 1 else k/2
      some (mkRawNatLit (k-b), mkRawNatLit b)
    else none
  else none

/-- Introduces `b` as a power of `a` with exponent `n`, adding its basic rules and a
predecessor-power proxy node. -/
def freePower (a b : Node) (n : Expr) : Asm Unit := do
  let p := #[a.val,n]
  modifyQueue fun q => { q with powers := q.powers.push (a,n,b) }
  diagRule b a (← app ``powerDiag p)
  let z ← s0
  infer #[← le b z] (← le a z) (← app ``powZeroBack p)
  let o ← s1
  infer #[← le o a] (← le o b) (← app ``powOne p)
  -- Add proxy predecessor power, with its diagonal rule.
  let g ← node (← app ``ghost p)
  diagRule g a (← app ``ghostDiag p)
  let x ← sMul g a
  let hn ← pos n
  if let .lit (.natVal k) := n then
    if k > 0 then
      «assert» hn (mkApp (mkConst ``positiveLit) (mkRawNatLit (k-1)))
  infer #[hn] (← le b x) (← app ``splitLE p)
  infer #[hn] (← le x b) (← app ``splitGE p)

/-- Bounded recursion implementing `sPow`; the first argument limits the depth. -/
def sPowAux (recursionLimit : Nat) (a : Node) (n : Expr) : Asm Node :=
  match recursionLimit with
  | 0 => default
  | bound + 1 => do
    node (← app ``spanPow #[a.val,n]) fun b => do
      if let some (u,v) := summands? n then
        asProd b (← sPowAux bound a u) (← sPowAux bound a v) (← app ``powAdd #[a.val,u,v])
      else if n == mkRawNatLit 0 then
        equate b (← s1) (← app ``powZeroEx #[a.val])
      else if n == mkRawNatLit 1 then
        equate b a (← app ``powOneEx #[a.val])
      else freePower a b n

/-- The graph node representing the `n`-th power of the node `a`. -/
def sPow (a : Node) (n : Expr) : Asm Node :=
  sPowAux 1000000000 a n
/-- Adds monotonicity rules between all queued powers that have the same exponent. -/
def finishPowers : Asm Unit := do
  let ps := (← get).layout.queue.powers
  for (a,n,b) in ps do
    for (x,m,y) in ps do
      if b.i != y.i && n == m then
        infer #[← le a x] (← le b y) (← app ``powMono #[a.val,x.val,n])

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
