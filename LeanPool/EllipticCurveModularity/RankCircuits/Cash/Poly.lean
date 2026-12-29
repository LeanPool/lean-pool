/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

/-!
Sparse vectors and sparse polynomials (for the `cash` tactic).

Keys for monomials use Kronecker encoding, with a linear hash and degree in the low bits.
Enables cheap multiplication in solver, also multiplying by a
monomial just permutes the trie.

Invariants below assume total degree stays within 2^31; clients using user-supplied
exponents should leave lots of headroom. Of course not trusted; even for the
normalization proofs we use ordinary multiplication, no arithmetic with these keys.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash

namespace Key

/-- The monomial key of the `i`-th atom, combining an exponent slot, a degree unit and a hash. -/
def atom (i : Nat) : Nat :=
  let u := mixHash 317 (mixHash (hash i) (313 * hash i))
  (1 <<< (128 + 32*i)) + (1 <<< 96) + u.toNat

/-- The total degree stored in a monomial key. -/
def degree (k : Nat) : Nat := (k >>> 96) &&& 4294967295

/-- Exponent part (starting at pos. 128). -/
def exps (k : Nat) : Nat := k >>> 128

/-- lowbit value. -/
def low (n : Nat) := n - (n &&& (n-1))

/-- Leading variable. -/
def var (k : Nat) : Nat := (low (exps k)).log2 >>> 5

/-- The exponent of the `i`-th atom in the monomial key `k`. -/
def count (k i : Nat) : Nat :=
  (k >>> (128 + 32*i)) &&& 4294967295

/-- Split a monomial key into one of its atoms, that atom's exponent and the remaining key. -/
def split (k : Nat) : Nat × Nat × Nat :=
  let i := var k
  let n := count k i
  (i, n, k - (atom i)*n)

end Key

/--
A sparse vector indexed by Nat (usually, polynomial on monomial keys).
Patricia trie on low bits.
-/
inductive Vec where
  | zero
  | one (k : Nat) (value : Rat)
  /-- Both children nonzero. `k` first index, `d` split bit value, `h` cached hash. -/
  | fork (size : Nat) (k d : Nat) (h : UInt64) (x y : Vec)
deriving Inhabited, Repr

namespace Vec

/-- Whether the sparse polynomial is zero. -/
@[inline] def isZero : Vec → Bool
  | .zero => true
  | _ => false

/-- A representative monomial key of the polynomial trie, or `0` if empty. -/
@[inline] def key : Vec → Nat
  | .zero => 0
  | .one k _ | .fork _ k .. => k

/-- The number of terms of the sparse polynomial. -/
@[inline] def size : Vec → Nat
  | .zero => 0
  | .one .. => 1
  | .fork n .. => n

/-- The hash of the sparse polynomial. -/
@[inline] def hashed : Vec → UInt64
  | .zero => 0
  | .one k r => mixHash (hash k) (hash r)
  | .fork _ _ _ h .. => h

instance : Hashable Vec := ⟨hashed⟩

/-- Structural equality test for sparse polynomials, using stored hashes for early rejection. -/
def sameVec (x y : Vec) : Bool :=
  match x, y with
  | .one k r, .one j s => k == j && r == s
  | .zero, .zero => true
  | .fork _ _ _ h a b, .fork _ _ _ h' c d => h == h' && sameVec a c && sameVec b d
  | _, _ => false

instance : BEq Vec := ⟨sameVec⟩

/-- The branching bit of a fork node, or `0` for other nodes. -/
@[inline] def split : Vec → Nat
  | .fork _ _ d .. => d
  | _ => 0

/-- The coefficient of the leftmost term, or `0` for the zero polynomial. -/
def first : Vec → Rat
  | .zero => 0
  | .one _ r => r
  | .fork _ _ _ _ x _ => first x

/-- The one-term polynomial with key `k` and coefficient `r`, or zero if `r = 0`. -/
@[inline] def singleton (k : Nat) (r : Rat) :=
  if r == 0 then Vec.zero else Vec.one k r

/-- Whether key `k` has the branching bit `d` set. -/
@[inline] def right (d k : Nat) := k &&& d != 0

/-- The fork node on bit `d` with two given nonempty subtries. -/
@[inline] def node! (d : Nat) (x y : Vec) : Vec :=
  .fork (x.size+y.size) x.key d (mixHash x.hashed y.hashed) x y

/-- The fork node on bit `d`, collapsing to the other subtrie when one side is zero. -/
@[inline] def node (d : Nat) (x y : Vec) : Vec :=
  if x.isZero then y else if y.isZero then x else node! d x y

/-- One step of adding two nonzero vectors; `d` = split bit. -/
inductive Step where
  | join (d : Nat) (swap : Bool)
  | same (k : Nat) (r s : Rat)
  | left (d : Nat) (x y : Vec) (side : Bool)
  | right (d : Nat) (x y : Vec) (side : Bool)
  | both (d : Nat) (x y z w : Vec)

/-- Determine how to recurse when merging the two polynomial tries `p` and `q`. -/
@[inline] def step (p q : Vec) : Step := Id.run do
  let u := p.split
  let v := q.split
  let d := Key.low (p.key ^^^ q.key)
  if d != 0 && (u == 0 || d < u) && (v == 0 || d < v) then
    return .join d (right d p.key)
  match p with
  | .fork _ _ u _ x y =>
    if let .fork _ _ v _ z w := q then
      if v == u then return .both u x y z w
      if v < u then return .right v z w (right v p.key)
    return .left u x y (right u q.key)
  | _ =>
    if let .fork _ _ v _ z w := q then return .right v z w (right v p.key)
    return .same p.key p.first q.first

/-- Bounded recursion implementing `add'`; the first argument limits the depth. -/
def add'Aux (recursionLimit : Nat) (p q : Vec) : Vec :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    match step p q with
    | .join d false => node! d p q
    | .join d true => node! d q p
    | .same k r s => singleton k (r + s)
    | .left d x y false => node d (add'Aux bound x q) y
    | .left d x y true => node d x (add'Aux bound y q)
    | .right d x y false => node d (add'Aux bound p x) y
    | .right d x y true => node d x (add'Aux bound p y)
    | .both d x y z w => node d (add'Aux bound x z) (add'Aux bound y w)

/-- The sum of two sparse polynomials, by merging their tries. -/
def add' (p q : Vec) : Vec :=
  add'Aux 1000000000 p q
/-- The sum of two sparse polynomials, with shortcuts for zero. -/
@[inline] def add (p q : Vec) : Vec :=
  if p.isZero then q else if q.isZero then p else add' p q

/-- Multiply every coefficient of the polynomial by `c`. -/
def scale' (c : Rat) (p : Vec) : Vec :=
  match p with
  | .zero => .zero
  | .one k r => .one k (c*r)
  | .fork _ _ d _ x y => node! d (scale' c x) (scale' c y)

/-- The scalar multiple `c * p`, with shortcuts for `c = 1` and `c = 0`. -/
@[inline] def scale (c : Rat) (p : Vec) : Vec :=
  if c == 1 then p else if c == 0 then .zero else scale' c p

instance : Zero Vec := ⟨.zero⟩
instance : Add Vec := ⟨add⟩
instance : Neg Vec := ⟨scale' (-1)⟩

/-- The product of the polynomial `p` with the single term of key `k` and coefficient `c`. -/
def shift' (k : Nat) (c : Rat) (p : Vec) : Vec :=
  match p with
  | .zero => .zero
  | .one j r => .one (k+j) (c*r)
  | .fork _ i d _ x y =>
    let x := shift' k c x
    let y := shift' k c y
    if right d (k+i) then node! d y x else node! d x y

/-- Whether a simultaneous recursion on `p` and `q` should split `p` first. -/
@[inline] def splitLeft (p q : Vec) : Bool :=
  p.split != 0 && (q.split == 0 || p.split ≤ q.split)

/-- Bounded recursion implementing `mul'`; the first argument limits the depth. -/
def mul'Aux (recursionLimit : Nat) (p q : Vec) : Vec :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>   Id.run do
    if let .one k r := p then return shift' k r q
    if let .one k r := q then return shift' k r p
    if splitLeft p q then
      if let .fork _ _ _ _ x y := p then return add' (mul'Aux bound x q) (mul'Aux bound y q)
    if let .fork _ _ _ _ x y := q then return add' (mul'Aux bound p x) (mul'Aux bound p y)
    return zero

/-- The product of two sparse polynomials. -/
def mul' (p q : Vec) : Vec :=
  mul'Aux 1000000000 p q
/-- The product of two sparse polynomials, with shortcuts for zero. -/
@[inline] def mul (p q : Vec) : Vec :=
  if p.isZero || q.isZero then zero else mul' p q

instance : Mul Vec := ⟨mul⟩

/-- The constant polynomial `r`. -/
@[inline] def const (r : Rat) := singleton 0 r
/-- The monomial with key `k` and coefficient one. -/
@[inline] def var (k : Nat) := one k 1
instance : One Vec := ⟨var 0⟩

/-- The rational value of `p` if it is a constant polynomial. -/
@[inline] def asConst? : Vec → Option Rat
 | .zero => some 0
 | .one 0 r => some r
 | _ => none

/-- Monic representative mod scaling, and multiplier. -/
def monic (v : Vec) : Vec × Rat :=
  let c := v.first
  (scale c.inv v, if c == 0 then 1 else c)

/-- Left fold over the terms of the polynomial, passing each key and coefficient. -/
def fold {α : Type} (f : α → Nat → Rat → α) (a : α) : Vec → α
  | .zero => a
  | .one k r => f a k r
  | .fork _ _ _ _ x y => fold f (fold f a x) y

end Vec
