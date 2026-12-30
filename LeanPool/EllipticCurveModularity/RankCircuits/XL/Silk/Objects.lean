/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Silk.Asm

/-!
# Silk prover: nodes, orders and semiring operations
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

noncomputable section
variable {F : Type*} [Field F]

/-- The zero span. -/
abbrev spanZero (F : Type*) [Field F] := (0 : Span F)
/-- The unit span. -/
abbrev spanOne (F : Type*) [Field F] := (1 : Span F)

variable (A B C : Span F)
/-- The sum of two spans. -/
abbrev spanAdd := A + B
/-- The product of two spans. -/
abbrev spanMul := A * B
/-- The intersection of two spans. -/
abbrev spanInf := A ⊓ B
/-- The colon quotient of two spans. -/
abbrev spanDiv := A / B
/-- The top span. -/
abbrev spanTop (F : Type*) [Field F] := (⊤ : Span F)
/-- Inclusion of spans, as a proposition. -/
abbrev spanLe := A ≤ B
/-- Membership of an element in a span, as a proposition. -/
abbrev spanMem (x : F) (A : Span F) := x ∈ A

lemma forward (h : M A 1 B) : A ≤ B := by unfold M at h; rwa [mul_one] at h
lemma backward (h : A ≤ B) : M A 1 B := by unfold M; rwa [mul_one]

lemma memForward (x : F) (A : Span F) (h : M ⌜x⌝ 1 A) : x ∈ A :=
  atom_le.mp (forward _ _ h)

lemma memBackward (x : F) (A : Span F) (h : x ∈ A) : M ⌜x⌝ 1 A :=
  backward _ _ (atom_le.mpr h)

lemma eqL : A = B → A ≤ B := le_of_eq
lemma eqR : A = B → B ≤ A := ge_of_eq

lemma ident : A ≤ A := le_rfl
lemma addLeft : A ≤ A + B := le_sup_left
lemma addRight : B ≤ A + B := le_sup_right
lemma infLeft : A ⊓ B ≤ A := inf_le_left
lemma infRight : A ⊓ B ≤ B := inf_le_right
lemma divMul : M (A / B) B A := Span.le_div.mp le_rfl
lemma bound : A ≤ ⊤ := le_top
end

meta section
open Lean

/-- Registers the zero and unit spans as the first two nodes. -/
def start : Asm Unit := do
  discard <| node (← app ``spanZero #[])
  discard <| node (← app ``spanOne #[])

/-- The node with index `i`. -/
def getNode (i : Nat) : Asm Node := return ⟨i,(← get).layout.nodes[i]!⟩
/-- The node of the zero span. -/
def s0 : Asm Node := getNode 0
/-- The node of the unit span. -/
def s1 : Asm Node := getNode 1

/-- Adds a join rule on three nodes with its proof. -/
def addRule (k d e : Node) (pr : Expr) : Asm Unit :=
  modifyRules fun s => { s with join := s.join.push ⟨k.i,d.i,e.i,pr⟩ }

/-- Adds a product rule on three nodes with its proof. -/
def mulRule (k d e : Node) (pr : Expr) : Asm Unit :=
  modifyRules fun s => { s with prod := s.prod.push ⟨k.i,d.i,e.i,pr⟩ }

/-- Adds a diagonal rule on two nodes with its proof. -/
def diagRule (k d : Node) (pr : Expr) : Asm Unit :=
  modifyRules fun s => { s with diag := s.diag.push ⟨k.i,d.i,0,pr⟩ }

/-- The wire for the inclusion of one span node in another. -/
def le (a b : Node) : Asm Wire := do
  let p := #[a.val,b.val]
  return (← triple a (← s1) b).cast (← app ``spanLe p)
    (mkApp (← app ``forward p)) (mkApp (← app ``backward p))

/-- The wire for membership of an element in a span node. -/
def mem (x : El) (a : Node) : Asm Wire := do
  let p := #[x.val,a.val]
  return (← triple x.atom (← s1) a).cast (← app ``spanMem p)
    (mkApp (← app ``memForward p)) (mkApp (← app ``memBackward p))

/-- Asserts the inclusion `a ≤ b` with the given proof. -/
def edge (a b : Node) (pr : Expr) : Asm Unit := do
  Weave.assert (← le a b) pr

/-- Asserts both inclusions between two nodes from a proof of their equality. -/
def equate (a b : Node) (pr : Expr) : Asm Unit := do
  let p := #[a.val,b.val,pr]
  edge a b (← app ``eqL p)
  edge b a (← app ``eqR p)

/-- Declare k = d * e. -/
def asProd (k d e : Node) (pr : Expr) : Asm Unit := do
  let p := #[k.val,← app ``spanMul #[d.val,e.val],pr]
  mulRule k d e (← app ``eqL p)
  Weave.assert (← triple d e k) (← app ``eqR p)

/-- The node for the sum of two spans, with its inclusion facts and join rule. -/
def sAdd (a b : Node) : Asm Node := do
  let p := #[a.val,b.val]
  node (← app ``spanAdd p) fun k => do
    edge a k (← app ``addLeft p)
    edge b k (← app ``addRight p)
    addRule k a b (← app ``ident #[k.val])

/-- The node for the product of two spans, with its product rule. -/
def sMul (a b : Node) : Asm Node := do
  node (← app ``spanMul #[a.val,b.val]) fun k => do
    let h ← app ``ident #[k.val]
    mulRule k a b h
    Weave.assert (← triple a b k) h

/-- The node for the intersection of two spans, with its inclusion facts and meet rule. -/
def sInf (a b : Node) : Asm Node := do
  let p := #[a.val,b.val]
  node (← app ``spanInf p) fun k => do
    edge k a (← app ``infLeft p)
    edge k b (← app ``infRight p)
    let h ← app ``ident #[k.val]
    modifyRules fun s => { s with meet := s.meet.push ⟨k.i,a.i,b.i,h⟩ }

/-- The node for the colon quotient of two spans, with its division rule. -/
def sDiv (a b : Node) : Asm Node := do
  let p := #[a.val,b.val]
  node (← app ``spanDiv p) fun k => do
    Weave.assert (← triple k b a) (← app ``divMul p)
    let h ← app ``ident #[k.val]
    modifyRules fun s => { s with div := s.div.push ⟨k.i,b.i,a.i,h⟩ }

/-- The node for the top span, recorded in the work queue. -/
def sTop : Asm Node := do
  node (← app ``spanTop #[]) fun k => modifyQueue fun s => { s with top := k }

/-- If a top span was used, asserts that every node lies below it and that it is closed under
products. -/
def finishTop : Asm Unit := do
  if let some t := (← get).layout.queue.top then
    let tt ← app ``spanMul #[t.val,t.val]
    Weave.assert (← triple t t t) (← app ``bound #[tt])
    for i in [1:(← get).layout.nodes.size] do
      let a ← getNode i
      edge a t (← app ``bound #[a.val])

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
