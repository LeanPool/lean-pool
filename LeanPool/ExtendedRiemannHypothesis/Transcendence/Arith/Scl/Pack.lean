/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Basic.Real.Basic
public meta import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Scl.Simplex
public import Mathlib.Algebra.Ring.Divisibility.Basic

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl
noncomputable section
@[expose] public section
namespace RealTerm

-- Fixed operators, for convenient expression construction
/-- The real constant zero in quoted arithmetic terms. -/
abbrev zero : ℝ := 0
/-- The real constant one in quoted arithmetic terms. -/
abbrev one : ℝ := 1
/-- Real negation in quoted arithmetic terms. -/
abbrev neg (a : ℝ) := -a
/-- Real addition in quoted arithmetic terms. -/
abbrev add (a b : ℝ) := a + b
/-- Scalar multiplication by a natural coefficient in quoted terms. -/
abbrev scale (n : Nat) (a : ℝ) := n * a
/-- The weak inequality relation in quoted real terms. -/
abbrev le (a b : ℝ) := a ≤ b
/-- The strict inequality relation in quoted real terms. -/
abbrev lt (a b : ℝ) := a < b
/-- The equality relation in quoted real terms. -/
abbrev eq (a b : ℝ) := a = b

/-- Real multiplication with the natural coefficient on the right. -/
abbrev scaleRight (a : ℝ) (n : Nat) := a * n
/-- Embed a natural coefficient into a quoted real term. -/
abbrev nat (n : Nat) : ℝ := n

end RealTerm
end
end

namespace Pack
open RealTerm

/-- Move to the next digit position by multiplying by the base `b + 1`. -/
@[expose] public def up (b d : Nat) : Nat := Nat.mul b.succ d

/-- The successive real variables and their place values in the packed certificate. -/
public inductive Slots (b : Nat) : Nat → Type where
  | nil : Slots b 1
  | cons (d : Nat) (x : ℝ) (s : Slots b d) : Slots b (up b d)

variable {b c : Nat}

/-- There are integer coefficients of modulus ≤ m such that the linear
form evaluates to x in this environment, and evaluates to z at the
corresponding powers of the base b + 1. -/
private def Reps {c : Nat} (s : Slots b c) (m : Nat) (x : ℝ) (z : ℤ) : Prop :=
  match s with
  | .nil => x = 0 ∧ z = 0
  | .cons d y t => ∃ a : ℤ, |a| ≤ m ∧ Reps t m (x - a * y) (z - a * d)

private theorem reps_zero (s : Slots b c) (m : Nat) : Reps s m 0 0 := by
  induction s with
  | nil => simp [Reps]
  | cons d y t ih => rw [Reps]; exact ⟨0, by simp, by simpa⟩

private theorem reps_add (s : Slots b c) (m n : Nat) (x x' : ℝ) (z z' : ℤ)
    (h : Reps s m x z) (k : Reps s n x' z') :
    Reps s (m + n) (x + x') (z + z') := by
  induction s generalizing x x' z z' with
  | nil =>
    simp only [Reps] at *
    simp [h.1, h.2, k.1, k.2]
  | cons d y t ih =>
    rw [Reps] at h k ⊢
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', k⟩ := k
    refine ⟨a + a', ?_, ?_⟩
    · rw [Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add ha ha')
    · rw [Int.cast_add, add_mul, add_mul, add_sub_add_comm, add_sub_add_comm z]
      exact ih _ _ _ _ h k

private theorem digits (s : Slots b c) (m : Nat) (hm : m ≤ b) (x : ℝ) (z : ℤ)
    (h : Reps s m x z) :
    |z| < c ∧ (z = 0 → x = 0) := by
  induction s generalizing x z with
  | nil =>
    rw [Reps] at h
    simp [h.1, h.2]
  | cons d y t ih =>
    rw [Reps] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨hsmall, hzero⟩ := ih _ _ h
    constructor
    · calc |z|
        _ ≤ |z - a * d| + |a * d| := by simpa using abs_add_le (z - a * d) (a * d)
        _ < d + (b : ℤ) * d := by
          refine add_lt_add_of_lt_of_le hsmall ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hm)) (by simp)
        _ = _ := by
          change _ = ((b.succ * d : Nat) : ℤ)
          simp [add_mul, add_comm]
    · intro hz
      rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hsmall
      have : a = 0 := by
        by_contra h
        exact hsmall.not_ge (le_mul_of_one_le_left (by simp) (by have := abs_pos.mpr h; omega))
      simpa [hz, this] using hzero

/-- The base and real-variable slots used to encode a linear certificate. -/
public structure Env where
  /-- One less than the base used for digit encoding. -/
  b : Nat
  /-- The modulus determined by the number of occupied slots. -/
  cap : Nat
  /-- The real variables associated with the digit positions. -/
  slots : Slots b cap

/-- A packed witness for a real linear form, with a modulus and coefficient bound. -/
public def Word (e : Env) (x : ℝ) (k : Nat) : Prop :=
  ∃ (m : Nat) (z : ℤ), Reps e.slots m x z ∧
    (e.cap : ℤ) ∣ k - z ∧ m * e.cap ≤ k

/-- Check that a certificate word is below the next modulus and divisible by the current one. -/
@[expose] public def check (b c k : Nat) : Bool :=
  Nat.ble k.succ (up b c) && Nat.beq (Nat.mod k c) 0

private theorem decode (e : Env) (x : ℝ) (k : Nat) (h : Word e x k)
    (hk : check e.b e.cap k = true) : x = 0 := by
  obtain ⟨m, z, r, d, hm⟩ := h
  unfold check at hk
  rw [Bool.and_eq_true] at hk
  have hk' : k < e.b.succ * e.cap := Nat.le_of_ble_eq_true hk.1
  have hdiv : e.cap ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hk.2)
  obtain ⟨hz, h⟩ := digits e.slots m
    (Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_right' (hm.trans_lt hk'))) x z r
  have dz : (e.cap : ℤ) ∣ z := by
    simpa using dvd_sub (show (e.cap : ℤ) ∣ (k : ℤ) by exact_mod_cast hdiv) d
  apply h
  by_contra h
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr h)
    (by rcases abs_choice z with e|e <;> simpa [e]))

/-- A slot suffix whose linear encodings also hold in the larger environment. -/
public def Suffix (s : Slots b c) {d : Nat} (t : Slots b d) : Prop :=
  d ≤ c ∧ ∀ m x z, Reps t m x z → Reps s m x z

public theorem full (b c : Nat) (s : Slots b c) : Suffix s s :=
  ⟨le_rfl, fun _ _ _ => id⟩

private theorem smaller (b d : Nat) : d ≤ up b d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos b)

/-- Encode a positive occurrence of a variable at digit position `d`. -/
@[expose] public def pos (c d : Nat) := Nat.add (Nat.add c c) d
/-- Encode a negative occurrence of a variable at digit position `d`. -/
@[expose] public def neg (c d : Nat) := Nat.sub (Nat.add c c) d

section
variable (b c : Nat) (s : Slots b c) (d : Nat) (x : ℝ) (t : Slots b d)
variable (h : Suffix s (.cons d x t))
include h

public theorem tail : Suffix s t :=
  ⟨(smaller b d).trans h.1, fun m y z r => h.2 m y z (by
    rw [Reps]; exact ⟨0, by simp, by simpa⟩)⟩

public theorem atomP : Word ⟨b, c, s⟩ x (pos c d) := by
  refine ⟨1, d, h.2 1 x d ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c + d : Nat) : ℤ) - d
    rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c + d; omega

public theorem atomM : Word ⟨b, c, s⟩ (RealTerm.neg x) (neg c d) := by
  have := (smaller b d).trans h.1
  refine ⟨1, -d, h.2 1 (-x) (-d) ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨-1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c - d : Nat) : ℤ) - -d
    rw [Nat.cast_sub (by omega), sub_neg_eq_add, sub_add_cancel, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c - d; omega

end

public section
variable (e : Env)

theorem zeroP : Word e RealTerm.zero 0 :=
  ⟨0, 0, reps_zero _ _, by simp, by simp⟩

theorem zeroM : Word e (RealTerm.neg RealTerm.zero) 0 := by
  rw [RealTerm.neg, RealTerm.zero, neg_zero]; exact zeroP e

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

theorem addP (x y : ℝ) (k l : Nat) (h : Word e x k) (g : Word e y l) :
    Word e (add x y) (Nat.add k l) := by
  obtain ⟨m, z, r, d, b⟩ := h
  obtain ⟨n, z', r', d', b'⟩ := g
  refine ⟨m + n, z + z', reps_add _ _ _ _ _ _ _ r r', ?_, ?_⟩
  · change _ ∣ ((k + l : Nat) : ℤ) - _
    rw [Nat.cast_add, add_sub_add_comm]
    exact dvd_add d d'
  · rw [add_mul]
    exact Nat.add_le_add b b'

theorem addM (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) :
    Word e (RealTerm.neg (add x y)) (Nat.add k l) := by
  rw [RealTerm.neg, add, neg_add]
  exact addP e _ _ k l h g

theorem scaleP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scale n x) (Nat.mul n k) := by
  change Word e (n * x) (n * k)
  induction n with
  | zero => simpa using zeroP e
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact addP e _ _ _ _ ih h

theorem scaleM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scale n x)) (Nat.mul n k) := by
  simpa using scaleP e (-x) k n h

theorem rightP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scaleRight x n) (Nat.mul n k) := by
  rw [scaleRight, mul_comm]; exact scaleP e x k n h

theorem rightM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scaleRight x n)) (Nat.mul n k) := by
  rw [scaleRight, mul_comm]; exact scaleM e x k n h

theorem natP (k n : Nat) (h : Word e 1 k) :
    Word e (RealTerm.nat n) (Nat.mul n k) := by
  simpa using scaleP e 1 k n h

theorem natM (k n : Nat) (h : Word e (RealTerm.neg 1) k) :
    Word e (RealTerm.neg (RealTerm.nat n)) (Nat.mul n k) := by
  simpa using scaleM e 1 k n h

/-- A word of score k is nonnegative (positive if s). -/
def Pass (k : Nat) (s : Bool) : Prop :=
  ∃ x, Word e x k ∧ (bif s then 0 < x else 0 ≤ x)

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

theorem ofLE (p : x ≤ y) : Pass e (Nat.add k l) false :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 ≤ -x + y; simpa using add_le_add_right p (-x)⟩

theorem ofLT (p : x < y) : Pass e (Nat.add k l) true :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 < -x + y; simpa using add_lt_add_right p (-x)⟩

theorem ofEq (p : x = y) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.le

theorem ofEqRev (p : y = x) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.ge

end

theorem empty : Pass e 0 false := ⟨0, zeroP e, le_refl _⟩

theorem sum (k l : Nat) (s t : Bool) (h : Pass e k s) (g : Pass e l t) :
    Pass e (Nat.add k l) (s || t) := by
  obtain ⟨x, r, p⟩ := h
  obtain ⟨y, r', p'⟩ := g
  refine ⟨x + y, addP e _ _ _ _ r r', ?_⟩
  cases s <;> cases t
  · exact add_nonneg p p'
  · exact add_pos_of_nonneg_of_pos p p'
  · exact add_pos_of_pos_of_nonneg p p'
  · exact add_pos p p'

theorem mul (k : Nat) (s : Bool) (n : Nat) (h : Pass e k s) :
    Pass e (Nat.mul n.succ k) s := by
  obtain ⟨x, r, p⟩ := h
  refine ⟨_, scaleP e x k n.succ r, ?_⟩
  have pos : (0:ℝ) < n.succ := Nat.cast_pos.mpr n.succ_pos
  cases s
  · exact mul_nonneg pos.le p
  · exact mul_pos pos p

end

public section
variable (b c : Nat) (slots : Slots b c)

theorem concludeZero (x : ℝ) (k : Nat) (h : Word ⟨b, c, slots⟩ x k)
    (d : check b c k = true) : x = 0 :=
  decode _ x k h d

theorem finish (k : Nat) (h : Pass ⟨b, c, slots⟩ k true)
    (d : check b c k = true) : False := by
  obtain ⟨x, r, p⟩ := h
  exact (show 0 < x from p).ne' (decode _ x k r d)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

theorem concludeLE (s : Bool) (h : Pass ⟨b, c, slots⟩ k s) : x ≤ y := by
  by_contra! p
  cases s <;> exact finish b c slots _
    (sum _ _ _ _ true h (mul _ _ true n (ofLT _ _ _ _ _ hy hx p))) d

theorem concludeLT (h : Pass ⟨b, c, slots⟩ k true) : x < y := by
  by_contra! p
  exact finish b c slots _
    (sum _ _ _ true false h (mul _ _ false n (ofLE _ _ _ _ _ hy hx p))) d

end

end Pack

public meta section
open Lean

/-- Linear expression. Reals, with scaling by Nat (coerced) on either
side. Use add-neg for subtraction, assuming defeq. For a one variable,
just use a variable interpreted as one. The `nat u n` constructor denotes
the real `(n : ℝ)`; it assumes variable number `u` is interpreted as one. -/
inductive Side where
  | zero
  | var (i : Nat)
  | neg (x : Side)
  | add (x y : Side)
  | scale (n : Nat) (x : Side)
  | scaleRight (x : Side) (n : Nat)
  | nat (u n : Nat)
  deriving Inhabited, Repr, BEq, Hashable

/-- A comparison between two symbolic real arithmetic sides. -/
structure Lit where
  /-- The comparison relation, either strict, weak, or equality. -/
  r : Rel
  /-- The left side of the symbolic comparison. -/
  lhs : Side
  /-- The right side of the symbolic comparison. -/
  rhs : Side
  deriving Inhabited, Repr, BEq, Hashable

/-- Accumulate a scaled symbolic side into a sparse form. -/
def Side.fma (next : Simplex.Form) (c : Int) : Side → Simplex.Form
  | .zero => next
  | .var i => (i, c) :: next
  | .neg x => Side.fma next (-c) x
  | .add x y => Side.fma (Side.fma next c y) c x
  | .scale n x | .scaleRight x n => Side.fma next (c * n) x
  | .nat u n => (u, c * n) :: next

/-- Rebuild the Lean expression denoted by a symbolic side. -/
def Side.real (v : Array Expr) : Side → Expr
  | .zero => mkConst ``RealTerm.zero
  | .var i => v[i]!
  | .neg x => mkApp (mkConst ``RealTerm.neg) (Side.real v x)
  | .add x y => mkApp2 (mkConst ``RealTerm.add) (Side.real v x) (Side.real v y)
  | .scale n x => mkApp2 (mkConst ``RealTerm.scale) (mkRawNatLit n) (Side.real v x)
  | .scaleRight x n => mkApp2 (mkConst ``RealTerm.scaleRight) (Side.real v x) (mkRawNatLit n)
  | .nat _ n => mkApp (mkConst ``RealTerm.nat) (mkRawNatLit n)

namespace Lit
/-- Literal for a weak inequality of two sides. -/
@[inline] def le (a b : Side) : Lit := ⟨.le, a, b⟩
/-- Literal for a strict inequality of two sides. -/
@[inline] def lt (a b : Side) : Lit := ⟨.lt, a, b⟩
/-- Literal for equality of two sides. -/
@[inline] def eq (a b : Side) : Lit := ⟨.eq, a, b⟩
/-- Whether the literal denotes a strict inequality. -/
@[inline] def strict (l : Lit) : Bool := l.r == .lt
/-- Complement for inequalities -/
@[inline] def opp (l : Lit) : Lit := ⟨if l.strict then .le else .lt, l.rhs, l.lhs⟩
/-- Sparse form given by the right side of the comparison minus its left side. -/
@[inline] def form (l : Lit) : Simplex.Form := l.rhs.fma (l.lhs.fma [] (-1)) 1

/-- Rebuild the Lean proposition denoted by a comparison. -/
def real (v : Array Expr) (l : Lit) : Expr :=
  let f := match l.r with
    | .le => ``RealTerm.le
    | .lt => ``RealTerm.lt
    | .eq => ``RealTerm.eq
  mkApp2 (mkConst f) (l.lhs.real v) (l.rhs.real v)

end Lit

namespace Farkas

/-- A formal linear combination of assumptions, paired with their proofs. -/
abbrev Combo := Array (Lit × Expr × Int)

/-- The distinct variables and total coefficient weight used to size a packed certificate. -/
structure Scan where
  /-- The set of variable IDs used by the certificate. -/
  vars : Std.HashSet Nat := ∅
  /-- The total absolute coefficient weight of the certificate terms. -/
  mass : Nat := 0

/-- Accumulate the variables and weights from a scaled comparison. -/
def Scan.add (s : Scan) (l : Lit) (n : Nat) : Scan :=
  l.form.foldl (fun s (i, c) => ⟨s.vars.insert i, s.mass + c.natAbs * n⟩) s

/-- Scan the terms and optional target to size the packed certificate. -/
def Combo.scan (ps : Combo) (target : Option (Lit × Nat)) : Scan :=
  let s := ps.foldl (fun s (l, _, k) => s.add l k.natAbs) ({} : Scan)
  if let some (l, n) := target then s.add l n else s

/-- A word with a sign: records a real-valued term `x` and a proof of
`Word env (±x) score`. -/
structure Term where
  /-- The real term expression represented by the packed value. -/
  x : Expr
  /-- The encoded natural value for this term. -/
  score : Expr
  /-- The proof that the term has the given packed value. -/
  pf : Expr
  deriving Inhabited

/-- The packed representations of a variable with both signs. -/
structure Atom where
  /-- The packed term for the variable itself. -/
  pos : Term
  /-- The packed term for its negative. -/
  neg : Term
  deriving Inhabited

/-- Prepared expressions and atoms for constructing a packed certificate. -/
structure Table where
  /-- The encoded base parameter. -/
  b : Expr
  /-- The encoded slot modulus. -/
  cap : Expr
  /-- The expression for the variable slots. -/
  slots : Expr
  /-- The packaged certificate environment expression. -/
  env : Expr
  /-- The prepared positive and negative terms keyed by variable ID. -/
  atoms : Std.HashMap Nat Atom

/-- Prepare the slot environment and both signs of each variable required by the scan. -/
def mkTable (v : Array Expr) (s : Scan) : Table := Id.run do
  let b := mkRawNatLit (2 * s.mass)
  let mut cells := []
  let mut cap := mkRawNatLit 1
  let mut slots := mkApp (mkConst ``Pack.Slots.nil) b
  for i in s.vars do
    cells := (i, cap, slots) :: cells
    slots := mkApp4 (mkConst ``Pack.Slots.cons) b cap v[i]! slots
    cap := mkApp2 (mkConst ``Pack.up) b cap
  let mut h := mkApp3 (mkConst ``Pack.full) b cap slots
  let mut atoms : Std.HashMap Nat Atom := ∅
  for (i, d, t) in cells do
    let x := v[i]!
    let hp := mkApp7 (mkConst ``Pack.atomP) b cap slots d x t h
    let hn := mkApp7 (mkConst ``Pack.atomM) b cap slots d x t h
    atoms := atoms.insert i ⟨⟨x, mkApp2 (mkConst ``Pack.pos) cap d, hp⟩,
      ⟨x, mkApp2 (mkConst ``Pack.neg) cap d, hn⟩⟩
    h := mkApp7 (mkConst ``Pack.tail) b cap slots d x t h
  return ⟨b, cap, slots, mkApp3 (mkConst ``Pack.Env.mk) b cap slots, atoms⟩

namespace Table

/-- Select the packed atom for a variable of the requested sign. -/
def atom (t : Table) (i : Nat) (neg : Bool) : Term :=
  if neg then t.atoms[i]!.neg else t.atoms[i]!.pos

/-- Encode a symbolic arithmetic side and construct the proof of its encoded value. -/
def term (t : Table) (neg : Bool) : Side → Term
  | .zero =>
    let lem := if neg then ``Pack.zeroM else ``Pack.zeroP
    ⟨mkConst ``RealTerm.zero, mkRawNatLit 0, mkApp (mkConst lem) t.env⟩
  | .var i => t.atom i neg
  | .neg x =>
    let a := t.term (!neg) x
    ⟨mkApp (mkConst ``RealTerm.neg) a.x, a.score,
      if neg then mkApp4 (mkConst ``Pack.negM) t.env a.x a.score a.pf else a.pf⟩
  | .add x y =>
    let a := t.term neg x
    let b := t.term neg y
    let lem := if neg then ``Pack.addM else ``Pack.addP
    ⟨mkApp2 (mkConst ``RealTerm.add) a.x b.x,
      mkApp2 (mkConst ``Nat.add) a.score b.score,
      mkApp7 (mkConst lem) t.env a.x b.x a.score b.score a.pf b.pf⟩
  | .scale n x =>
    let a := t.term neg x
    let k := mkRawNatLit n
    let lem := if neg then ``Pack.scaleM else ``Pack.scaleP
    ⟨mkApp2 (mkConst ``RealTerm.scale) k a.x, mkApp2 (mkConst ``Nat.mul) k a.score,
      mkApp5 (mkConst lem) t.env a.x a.score k a.pf⟩
  | .scaleRight x n =>
    let a := t.term neg x
    let k := mkRawNatLit n
    let lem := if neg then ``Pack.rightM else ``Pack.rightP
    ⟨mkApp2 (mkConst ``RealTerm.scaleRight) a.x k, mkApp2 (mkConst ``Nat.mul) k a.score,
      mkApp5 (mkConst lem) t.env a.x a.score k a.pf⟩
  | .nat i n =>
    let a := t.atom i neg
    let k := mkRawNatLit n
    let lem := if neg then ``Pack.natM else ``Pack.natP
    ⟨mkApp (mkConst ``RealTerm.nat) k, mkApp2 (mkConst ``Nat.mul) k a.score,
      mkApp4 (mkConst lem) t.env a.score k a.pf⟩

/-- A combined certificate component with an encoded value, strictness, and proof. -/
structure Piece where
  /-- The encoded value of the component. -/
  score : Expr
  /-- Whether the component contributes a strict comparison. -/
  strict : Bool
  /-- The proof expression for the packed component. -/
  pf : Expr
  deriving Inhabited

/-- Convert a comparison and its signed multiplier into a packed certificate component. -/
def piece (t : Table) (p : Lit × Expr × Int) : Piece :=
  let (l, h, c) := p
  let a := t.term true (if c < 0 then l.rhs else l.lhs)
  let b := t.term false (if c < 0 then l.lhs else l.rhs)
  let lem := match l.r with
    | .le => ``Pack.ofLE
    | .lt => ``Pack.ofLT
    | .eq => if c < 0 then ``Pack.ofEqRev else ``Pack.ofEq
  let pf := mkApp8 (mkConst lem) t.env a.x b.x a.score b.score a.pf b.pf h
  let k := mkApp2 (mkConst ``Nat.add) a.score b.score
  if c.natAbs == 1 then ⟨k, l.strict, pf⟩ else
  let n := mkRawNatLit (c.natAbs - 1)
  ⟨mkApp2 (mkConst ``Nat.mul) (mkApp (mkConst ``Nat.succ) n) k, l.strict,
    mkApp5 (mkConst ``Pack.mul) t.env k (toExpr l.strict) n pf⟩

/-- Combine all certificate components by balanced recursion over their array. -/
def combine (t : Table) (ps : Combo) : Piece := go 0 ps.size
where
  go (i j : Nat) : Piece :=
    if hEmpty : j ≤ i then ⟨mkRawNatLit 0, false, mkApp (mkConst ``Pack.empty) t.env⟩
    else if hSingle : j = i + 1 then t.piece ps[i]!
    else
      let a := go i ((i + j) / 2)
      let b := go ((i + j) / 2) j
      ⟨mkApp2 (mkConst ``Nat.add) a.score b.score, a.strict || b.strict,
        mkApp7 (mkConst ``Pack.sum) t.env a.score b.score
          (toExpr a.strict) (toExpr b.strict) a.pf b.pf⟩
  termination_by j - i
  decreasing_by all_goals omega

end Table

/-- The proof expression for the final Boolean certificate check when it reduces to true. -/
def finishTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Produce the final Lean proof from the packed components and optional target. -/
def Table.emit (t : Table) (ps : Combo) (target : Option (Lit × Nat)) : Expr :=
  let p := t.combine ps
  match target with
  | none => mkApp6 (mkConst ``Pack.finish) t.b t.cap t.slots p.score p.pf finishTrue
  | some (l, k) =>
    let a := t.term false l.lhs
    let b := t.term true l.rhs
    let f := mkAppN (mkConst (if l.strict then ``Pack.concludeLT else ``Pack.concludeLE))
      #[t.b, t.cap, t.slots, p.score, a.x, b.x, a.score, b.score,
        a.pf, b.pf, mkRawNatLit (k - 1), finishTrue]
    if l.strict then mkApp f p.pf else mkApp2 f (toExpr p.strict) p.pf

/-- Produce an inequality proof or contradiction by linear combination.

* `v` is the array of real expressions for variables.
* `ps` gives hypotheses (`Lit`, a comparison between two `Side`s),
  proofs, and nonzero integer combination coefficients, positive for
  inequalities.
* `target = some (l,n)`: conclusion is the inequality `l`, and n is
  a positive integer. We require that the combination of the hypotheses
  yields n times this inequality. More precisely, combining the
  *formal* linear expressions (RHS minus LHS, cf. `Lit.form`) of the
  hypotheses with the given coefficients must yield n times that
  of `l`. And if `l` is strict, there must be a strict hypothesis.
* `target = none`: contradiction. Require the combination to give zero,
  with some strict hypothesis.

Expressions and proofs of literals must refer to the same `v`.
`.nat u _` requires `v[u]` to be defeq to one.

Resource expectations (also for `emitZero`): suitable for tens to
hundreds of summands of moderate bit complexity. `Side`s are treated
as trees, not DAGs. Proof DAG depth includes an O(number of distinct
variables used) term from the environment. Packed natural numbers have
bit length comparable to number of variables used times coefficient
bit complexity. -/
def emit (v : Array Expr) (ps : Combo) (target : Option (Lit × Nat)) : Expr :=
  (mkTable v (ps.scan target)).emit ps target

/-- Prove that a formally vanishing linear expression is zero. -/
def emitZero (v : Array Expr) (x : Side) : Expr :=
  let t := mkTable v (Scan.add {} (.eq x .zero) 1)
  let a := t.term false x
  mkApp7 (mkConst ``Pack.concludeZero) t.b t.cap t.slots a.x a.score a.pf finishTrue

end Farkas
end
end OAI.NumberTheory.Transcendence.Arith.Scl
