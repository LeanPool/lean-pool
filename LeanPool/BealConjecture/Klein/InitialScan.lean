/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Klein.Frame
public import LeanPool.BealConjecture.Klein.Params

/-!
# Checker for the local goal, (3,4,7) lattice

We use configurations at n = 4,5,9. For each possible initial label
mod n, compute the initial model mod n (using a particular Bezout
choice). Then verify local constraints on evaluations and pairs
of evaluations at vectors in 3-space mod n.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Initial

/-- The index for the Klein finite exclusion, given by `(residue n q * n + residue n h) * k +
  residue k t`. -/
def index (n k : ℕ) (q h t : ℤ) : ℕ :=
  (residue n q * n + residue n h) * k + residue k t

/-- The bits for the Klein finite exclusion, given by `xs.foldr (fun d rest => (1 <<< index n k
  d.q d.h d.t) ||| rest) 0`. -/
def bits (n k : ℕ) (xs : List (InvData ℤ)) : ℕ :=
  xs.foldr (fun d rest => (1 <<< index n k d.q d.h d.t) ||| rest) 0

/-- The config data for the Klein finite exclusion, with `n`, `p`, `k` among its fields. -/
structure Config where
  /-- The `n` index of `Config`, of type `ℕ`. -/
  n : ℕ
  /-- The p of `Config`, of type `ℕ`. -/
  p : ℕ
  /-- The `k` index of `Config`, of type `ℕ`. -/
  k : ℕ
  /-- The restriction mask of `Config`, of type `ℕ`. -/
  mask : ℕ
  /-- The left component of `Config`, of type `ℕ`. -/
  left : ℕ
  /-- The right component of `Config`, of type `ℕ`. -/
  right : ℕ

/-
  k is the modulus for t values, allowing for a division by 3.
  'left', 'right' are masks for exception data to be shown incompatible
  (for a pair independent mod p). At 5 we rule out q = 3 given another
  exception; at 9, a pair both with q ≠ 3. At 4 we skip this test (by
  using empty masks).
-/

/-- The c 4 of type `Config` used in the Klein finite exclusion. -/
def c4 : Config := ⟨4, 2, 4, mask4, 0, 0⟩
/-- The c 5 of type `Config` used in the Klein finite exclusion. -/
def c5 : Config :=
  ⟨5, 5, 5, mask5,
   bits 5 5 (exceptions.filter (·.q == 3)),
   bits 5 5 exceptions⟩
/-- The c 9 for the Klein finite exclusion, given by `let mask := bits 9 3 (exceptions.filter
  (·.q != 3)) ⟨9, 3, 3, mask9, mask, mask⟩`. -/
def c9 : Config :=
  let mask := bits 9 3 (exceptions.filter (·.q != 3))
  ⟨9, 3, 3, mask9, mask, mask⟩

/- Raw arithmetic mod n. -/
/-- The r data for the Klein finite exclusion, with `val` among its fields. -/
structure R (n : ℕ) where
  /-- The value of `R`, of type `ℕ`. -/
  val : ℕ

variable {n : ℕ}

instance : Zero (R n) := ⟨⟨0⟩⟩
instance : One (R n) := ⟨⟨1⟩⟩
instance : NatCast (R n) := ⟨R.mk⟩
instance : Add (R n) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg (R n) := ⟨fun a => ⟨(n-1) * a.val⟩⟩
instance : Sub (R n) := ⟨fun a b => a + -b⟩
instance : Mul (R n) := ⟨fun a b => ⟨a.val * b.val⟩⟩
instance : Pow (R n) ℕ := ⟨fun a e => ⟨a.val ^ e⟩⟩

/-- The res for the Klein finite exclusion, given by `a.val % m`. -/
def R.res (m : ℕ) (a : R n) := a.val % m

/-- The norm of type `R n` used in the Klein finite exclusion. -/
def R.norm (a : R n) : R n := ⟨a.res n⟩

/-- The zero mod for the Klein finite exclusion, given by `a.res m == 0`. -/
def R.zeroMod (m : ℕ) (a : R n) : Bool := a.res m == 0

/-- The zero vec for the Klein finite exclusion, given by `v.x.zeroMod m && v.y.zeroMod m &&
  v.z.zeroMod m`. -/
def zeroVec (m : ℕ) (v : Vec (R n)) : Bool :=
  v.x.zeroMod m && v.y.zeroMod m && v.z.zeroMod m

/-- The vectors for the Klein finite exclusion, given by `let l := List.range m l.flatMap fun x
  => l.flatMap fun y => l.map fun z => ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩`. -/
def vectors (m : ℕ) : List (Vec (R m)) :=
  let l := List.range m
  l.flatMap fun x => l.flatMap fun y => l.map fun z => ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩

/-- The every for the Klein finite exclusion, given by `List.rec true (fun x _ rec => f x &&
  rec) xs`. -/
def every {α : Type} (xs : List α) (f : α → Bool) : Bool :=
  List.rec true (fun x _ rec => f x && rec) xs

/-- The keep for the Klein finite exclusion, given by `List.rec [] (fun x _ rec => bif f x then
  x :: rec else rec) xs`. -/
def keep {α : Type} (xs : List α) (f : α → Bool) : List α :=
  List.rec [] (fun x _ rec => bif f x then x :: rec else rec) xs

section
variable {A : Type}

/-- A label has three fields h,t,j. -/
def start [Zero A] (d : Vec A) : InvData A :=
  ⟨0, d.x, d.y, d.z⟩

variable [One A] [Add A] [Sub A] [Mul A] [Pow A ℕ]

/-- First local Bezout coefficient (for h³). -/
def a0 (d : Vec A) := (d.x^3)^11

/-- Second local Bezout coefficient (for j). -/
def b0 (d : Vec A) := (1 - a0 d * d.x^3) * d.z^11

/-- The error for the Klein finite exclusion, given by `1 - (a0 d * d.x^3 + b0 d * d.z)`. -/
def error (d : Vec A) := 1 - (a0 d * d.x^3 + b0 d * d.z)

end

/-- The tensor for the Klein finite exclusion, given by `(start d).mainForm (a0 d).norm (b0
  d).norm`. -/
def tensor (d : Vec (R n)) : Form (R n) :=
  (start d).mainForm (a0 d).norm (b0 d).norm

/-- Try to divide by 3 (note 3 * 7 = 1 mod 4 or 5). -/
def R.third (a : R n) : R n :=
  ⟨a.val / 3 + (a.val % 3) * 7⟩

/-- The ghat for the Klein finite exclusion, given by `(B.g3 v).map R.third`. -/
def ghat (B : Form (R n)) (v : Vec (R n)) : Vec (R n) :=
  (B.g3 v).map R.third

/-- The that for the Klein finite exclusion, given by `(ghat B v).dot ((B.M v).adj.mulVec (ghat
  B v))`. -/
def that (B : Form (R n)) (v : Vec (R n)) : R n :=
  (ghat B v).dot ((B.M v).adj.mulVec (ghat B v))

namespace Config
variable (C : Config)

/-- Modular solution conditions. -/
def relevant (d : Vec (R C.n)) : Bool :=
  (d.z^2 + d.y^3 - d.x^7).zeroMod C.n &&
  !(d.z.zeroMod C.p && d.y.zeroMod C.p) &&
  (List.range C.n).any (fun u => (d.z - (R.mk u)^2).zeroMod C.n)

/-- Index into the masks. -/
def idx (B : Form (R C.n)) (v : Vec (R C.n)) : ℕ :=
  ((B.q v).res C.n * C.n + (B.h v).res C.n) * C.k + (that B v).res C.k

/-- Check that all inputs are ok and all left-right pairs satisfy a test.
This organization lets us cache the expensive flags function across passes. -/
def survey {α : Type} (xs : List α)
    (flags : α → Bool × Bool × Bool) (test : α → α → Bool) : Bool :=
  let ls := keep xs fun x => (flags x).2.1
  let rs := keep xs fun x => (flags x).2.2
  (every xs fun x => (flags x).1) && every ls fun x => every rs (test x)

/-- The flags of type `Bool × Bool × Bool` used in the Klein finite exclusion. -/
def flags (B : Form (R C.n)) (v : Vec (R C.n)) : Bool × Bool × Bool :=
  let i := C.idx B v
  let ok :=
    -- integrality division check
    zeroVec C.n (B.g3 v - (ghat B v).scale 3) &&
    -- mask constraint on primitive vectors
    (zeroVec C.p v || C.mask.testBit i)
  (ok, C.left.testBit i, C.right.testBit i)

/-- The scan for the Klein finite exclusion, given by `survey (vectors C.n) (C.flags B) (fun v
  w => zeroVec C.p (v.cross w))`. -/
def scan (B : Form (R C.n)) : Bool :=
  survey (vectors C.n) (C.flags B) (fun v w => zeroVec C.p (v.cross w))

/-- The Boolean check for the Klein finite exclusion, given by `every (vectors C.n) fun d =>
  !C.relevant d || ((error d).zeroMod C.n && C.scan (tensor d))`. -/
def check : Bool :=
  every (vectors C.n) fun d =>
    !C.relevant d || ((error d).zeroMod C.n && C.scan (tensor d))

end Config

/-- The checked condition, expressed by `c4.check = true ∧ c5.check = true ∧ c9.check = true`. -/
def Checked : Prop := c4.check = true ∧ c5.check = true ∧ c9.check = true

end OAI.NumberTheory.Beal.Klein.Initial
