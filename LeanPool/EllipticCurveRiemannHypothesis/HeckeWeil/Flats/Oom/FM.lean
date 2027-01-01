/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public meta import Lean
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A little (strict) linear arithmetic engine

For the cost/exponent bookkeeping in our proof of the Euclidean flats theorem.
Cylindrical search with resolution/FM conflict learning.
Proof-producing, no reliance on solver correctness/completeness. Proofs are
resolution-style:

* A literal expresses an affine form being nonnegative or positive; a clause is
  a disjunction.
* Learn a clause using a "pivot" literal q of our choice. In the left parent, transform
  literals by adding an appropriate multiple of ¬q, and in the right by q.
  Then take union. The result holds whichever way the pivot goes.

More specifically, working along an order of the variables:

* Bucket clauses by their top variable x (highest index occurring with nonzero
  coefficient).
* Seek a solution: trail assigning the variables in order. At x, try to choose it
  maximizing (or minimizing, symmetrically) among values satisfying the bucket:
  + Tentative value from just those clauses imposing an upper bound
    (up to open/closed semantics, allowing unbounded).
  + If this works, assign x and continue.
  + Otherwise there's a clause giving the upper bound, and another clause there
    whose lower direction literals conflict with the bound. From these learn
    either a stricter upper bound (conditional on the trail so far) or a clause
    in strictly earlier variables violated along the trail (backtrack).

Think of this also as doing complete projection (like Fourier–Motzkin) lazily:
starting at the last variable one could project, bucket by bucket, through
conflicts of this form.

See also Forward for a significant simplification heuristic.
-/

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

noncomputable section

/-- The real number `0`, ending a linear combination. -/
public def dotZ : ℝ := 0
/-- The real number `1`, the variable that carries constant terms. -/
public def dotU : ℝ := 1
/-- One step of a linear combination, `k * x + y` for an integer `k`. -/
public def dot (k : Int) (x y : ℝ) : ℝ := k * x + y

/-- The literal `p > 0` if `strict`, and `p ≥ 0` otherwise. -/
public def Holds (strict : Bool) (p : ℝ) : Prop :=
  if strict then p > 0 else p ≥ 0

public theorem dot_eq (k : Int) (x y : ℝ) : dot k x y = k * x + y := by
  unfold dot; rfl
public theorem dotZ_eq : dotZ = 0 := by
  unfold dotZ; rfl
public theorem dotU_eq : dotU = 1 := by
  unfold dotU; rfl

/-- The negation of `Holds s p`. -/
public def Miss (s : Bool) (p : ℝ) : Prop := ¬Holds s p

public theorem miss_false (p : ℝ) : Miss false p ↔ p < 0 := by simp [Miss, Holds]
public theorem miss_true (p : ℝ) : Miss true p ↔ p ≤ 0 := by simp [Miss, Holds]

/-- The linear identity `a * p + b * q = c * r` with integer coefficients. -/
public def Fuse (a b c : Int) (p q r : ℝ) : Prop :=
  a * p + b * q = c * r

public theorem fuse_nil (a b c : Int) : Fuse a b c dotZ dotZ dotZ := by
  simp [Fuse, dotZ]

public theorem fuse_both (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (x : ℝ) (k l m : Int) (he : a * k + b * l = c * m) :
    Fuse a b c (dot k x p) (dot l x q) (dot m x r) := by
  have h : (a : ℝ) * k + (b : ℝ) * l = (c : ℝ) * m := by exact_mod_cast he
  unfold Fuse at *
  unfold dot
  linear_combination hf + x * h

public theorem fuse_cancel (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (x : ℝ) (k l : Int) (he : a * k + b * l = 0) :
    Fuse a b c (dot k x p) (dot l x q) r := by
  simpa [dot] using fuse_both a b c p q r hf x k l 0 (by simpa using he)

public theorem fuse_left (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (x : ℝ) (k m : Int) (he : a * k = c * m) :
    Fuse a b c (dot k x p) q (dot m x r) := by
  simpa [dot] using fuse_both a b c p q r hf x k 0 m (by simpa using he)

public theorem fuse_right (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (x : ℝ) (l m : Int) (he : b * l = c * m) :
    Fuse a b c p (dot l x q) (dot m x r) := by
  simpa [dot] using fuse_both a b c p q r hf x 0 l m (by simpa using he)

public theorem holds_mul (s : Bool) (p : ℝ) {a : ℝ} (ha : 0 < a) : Holds s (a * p) ↔ Holds s p := by
  cases s <;> simp [Holds, mul_pos_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left ha]

private theorem holds_add {s t : Bool} {p q : ℝ} (h : Holds s p) (k : Holds t q) :
    Holds (s || t) (p + q) := by
  cases s <;> cases t <;> simp_all [Holds] <;> linarith

private theorem pos {n : Int} (h : decide (0 < n) = true) : (0 : ℝ) < n := by
  exact_mod_cast of_decide_eq_true h

public theorem fuse_pos (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (ha : decide (0 < a) = true) (hc : decide (0 < c) = true)
    (hb : decide (0 < b) = true) (s t : Bool)
    (hr : Miss (s || t) r) (hq : Holds t q) : Miss s p := by
  intro hp
  apply hr
  rw [← holds_mul _ _ (pos hc), ← hf]
  exact holds_add ((holds_mul _ _ (pos ha)).2 hp) ((holds_mul _ _ (pos hb)).2 hq)

public theorem fuse_neg (a b c : Int) (p q r : ℝ) (hf : Fuse a b c p q r)
    (ha : decide (0 < a) = true) (hc : decide (0 < c) = true)
    (hb : decide (0 < -b) = true) (s t : Bool)
    (hr : Miss (s || !t) r) (hq : Miss t q) : Miss s p := by
  intro hp
  apply hr
  have h : Holds (!t) (-q) := by cases t <;> simpa [Holds, Miss] using hq
  have h' := (holds_mul _ _ (pos hb)).2 h
  rw [Int.cast_neg, neg_mul_neg] at h'
  rw [← holds_mul _ _ (pos hc), ← hf]
  exact holds_add ((holds_mul _ _ (pos ha)).2 hp) h'

public theorem miss_zero : Miss true (dot 0 dotU dotZ) := by simp [Miss, Holds, dot, dotZ]
public theorem miss_neg (s : Bool) (k : Int) (hk : decide (k < 0) = true) :
    Miss s (dot k dotU dotZ) := by
  have := of_decide_eq_true hk
  cases s <;> simp [Miss, Holds, dot, dotU, dotZ, this, this.le]

public theorem pivot (s : Bool) (p : ℝ)
    (left : Miss s p → False) (right : Holds s p → False) : False := left right

end

public theorem weaken (s t : Bool) (a b : Int) (x : ℝ)
    (h : decide (if !s && t then a < b else a ≤ b) = true)
    (k : Miss t (dot b dotU x)) : Miss s (dot a dotU x) := by
  intro e; apply k
  have le : dot a dotU x ≤ dot b dotU x := by
    simpa [dot, dotU] using show a ≤ b from by
      have hh := of_decide_eq_true h
      split at hh <;> omega
  cases s <;> cases t
  · exact le_trans e le
  · have lt : dot a dotU x < dot b dotU x := by simpa [dot, dotU] using h
    exact lt_of_le_of_lt e lt
  · exact (lt_of_lt_of_le e le).le
  · exact lt_of_lt_of_le e le

-- Helps share proof subterms: pass parent proofs as arguments instead of
-- inserting them under all the binders in a step.
public theorem combine (a b c : Prop) (f : a → b → c) (x : a) (y : b) : c := f x y

namespace FM
open Lean

public meta section

/-- Linear part of the affine form; sparse. Positive variable indices strictly
decreasing and all coefficients nonzero. -/
abbrev Vec := List (Nat × Int)

/-- Literal; for proof terms we also use variable 0 set to 1, writing the constant
term first, even if zero. -/
structure Lit where
  /-- Whether the linear inequality expressed by the literal is strict. -/
  strict : Bool
  /-- The integer constant term of the literal. -/
  const : Int
  /-- The coefficient vector giving the linear part of the literal. -/
  vec : Vec
  deriving Inhabited, BEq, Repr

/-- The index of the leading variable of a literal, `0` if it has no variable terms. -/
def Lit.top (p : Lit) := (p.vec.headD (0, 0)).1
/-- The coefficient of the leading variable of a literal, `0` if it has no variable terms. -/
def Lit.lead (p : Lit) := (p.vec.headD (0, 0)).2

/-- Whether a literal has no variable terms and its constant makes it false. -/
def Lit.empty (p : Lit) : Bool :=
  p.vec.isEmpty && (p.const < 0 || p.const == 0 && p.strict)

-- For equal linear part: p dominates in disjunction.
/-- Whether `p` is weaker than or equal to `q`, comparing constants and strictness, for literals
with the same linear part. -/
def Lit.dominates (p q : Lit) : Bool :=
  p.const > q.const || (p.const == q.const && (q.strict || !p.strict))

/-- The `Expr` for an integer literal, built with `Int.ofNat` or `Int.negSucc`. -/
def enc : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- The expression `Eq.refl x` at the type named `tp`. -/
def reflOf (tp : Name) (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst tp) x

/-- The proof term `Eq.refl true`, used to discharge decidable side conditions. -/
def ok := reflOf ``Bool (toExpr true)

/-- A variable of the solver: its expression, whether to prefer its maximum, and whether anchor
expansion is allowed. -/
structure Var where
  /-- The expression that this solver variable stands for. -/
  expr : Expr
  /-- Prefer maximum (vs minimum) -/
  mx : Bool
  /-- allow anchor expansion -/
  pure : Bool := false
  deriving Inhabited

/-- An array of solver variables. -/
abbrev Vars := Array Var

/-- The expression adding `k` times the variable `x` to the linear form `e`. -/
def prepend (V : Vars) (e : Expr) (x : Nat) (k : Int) :=
  mkApp3 (mkConst ``dot) (enc k) V[x]!.expr e

/-- The expression for the linear form given by a sparse coefficient vector. -/
def vecExpr (V : Vars) (l : Vec) :=
  l.foldr (fun (x, k) e => prepend V e x k) (mkConst ``dotZ)

/-- The expression for the affine form of a literal, including its constant term. -/
def Lit.expr (p : Lit) (V : Vars) :=
  prepend V (vecExpr V p.vec) 0 p.const

/-- The type expressing that the literal `p` fails. -/
def Lit.miss (p : Lit) (V : Vars) :=
  mkApp2 (mkConst ``Miss) (toExpr p.strict) (p.expr V)

/-- A proof that a literal with no variable terms and a false constant fails. -/
def Lit.refuteEmpty (p : Lit) : Expr :=
  if p.const == 0 then mkConst ``miss_zero
  else mkApp3 (mkConst ``miss_neg) (toExpr p.strict) (enc p.const) ok

/-- Expressions for three linear forms `p`, `q`, `r` with a proof of the identity relating them. -/
structure FuseCert where
  /-- The expression for the first linear form `p` in the identity. -/
  p : Expr
  /-- The expression for the second linear form `q` in the identity. -/
  q : Expr
  /-- The expression for the third linear form `r` in the identity. -/
  r : Expr
  /-- The proof of the identity relating the linear forms `p`, `q` and `r`. -/
  pf : Expr
  deriving Inhabited

/-- Extends a fusion certificate by one variable with coefficients `k`, `l`, `m`, omitting zero
terms unless `mandatory`. -/
def fuseStep (V : Vars) (abc : Array Expr) (c : Int)
    (f : FuseCert) (x : Nat) (k l m : Int) (mandatory := false) : FuseCert :=
  let build (name : Name) (cs : Array Int) :=
    mkApp (mkAppN (mkApp5 (mkAppN (mkConst name) abc) f.p f.q f.r f.pf
      V[x]!.expr) (cs.map enc)) (reflOf ``Int (enc (c * m)))
  let add (e : Expr) (k : Int) := if !mandatory && k == 0 then e else prepend V e x k
  ⟨add f.p k, add f.q l, add f.r m,
   if !mandatory && k == 0 then build ``fuse_right #[l, m]
   else if !mandatory && l == 0 then build ``fuse_left #[k, m]
   else if !mandatory && m == 0 then build ``fuse_cancel #[k, l]
   else build ``fuse_both #[k, l, m]⟩

/-- Bounded recursion implementing `mergeFold`; the first argument limits the depth. -/
def mergeFoldAux (recursionLimit : Nat) {α : Type} [Inhabited α] (p q : Vec)
    (init : α) (step : Nat → Int → Int → α → α) : α :=
  match recursionLimit with
  | 0 => default
  | bound + 1 =>
    match p, q with
    | [], _ => q.foldr (fun (x, l) => step x 0 l) init
    | _, [] => p.foldr (fun (x, k) => step x k 0) init
    | (x, k) :: ps, (y, l) :: qs =>
      if x > y then step x k 0 (mergeFoldAux bound ps q init step)
      else if y > x then step y 0 l (mergeFoldAux bound p qs init step)
      else step x k l (mergeFoldAux bound ps qs init step)

/-- Folds `step` over the two sparse vectors merged by variable index, passing both coefficients. -/
def mergeFold {α : Type} [Inhabited α] (p q : Vec)
    (init : α) (step : Nat → Int → Int → α → α) : α :=
  mergeFoldAux 1000000000 p q init step
/-- A certificate that `a * p + b * q` equals `c` times the reduced affine form, for literals `p`
and `q`. -/
def fuseCert (V : Vars) (p q : Lit) (a b c : Int) : FuseCert :=
  let abc := #[enc a, enc b, enc c]
  let z := mkConst ``dotZ
  let cert := mergeFold p.vec q.vec
    (FuseCert.mk z z z (mkAppN (mkConst ``fuse_nil) abc))
    (fun x k l f => fuseStep V abc c f x k l ((a * k + b * l) / c))
  fuseStep V abc c cert 0 p.const q.const ((a * p.const + b * q.const) / c) true

/-- The literal with affine form `a * p + b * q`, dropping zero coefficients and combining
strictness according to the sign of `b`. -/
def rawCombine (p q : Lit) (a b : Int) : Lit :=
  ⟨p.strict || (q.strict == decide (b > 0)), a * p.const + b * q.const,
   mergeFold p.vec q.vec [] fun x k l es =>
     let m := a * k + b * l
     if m == 0 then es else (x, m) :: es⟩

/-- The literal divided by the gcd of its coefficients and constant, paired with that divisor. -/
def Lit.primitive (p : Lit) : Lit × Int :=
  let g := p.vec.foldl (fun d (_, k) => d.gcd k.natAbs) p.const.natAbs
  if g ≤ 1 then (p, 1)
  else (⟨p.strict, p.const / g, p.vec.map fun (x, k) => (x, k / g)⟩, g)

/-- x = top variable of q. Cancel that variable in p (its coefficient given by
`coeff`, nonzero) using q. Returns (r,a,b,c) with a p + b q = c r on affine forms,
a,c positive, b nonzero. Strictness also computed (at literal level, negative b
means we're using ¬q). -/
def elim (p q : Lit) (coeff : Int) : Lit × Int × Int × Int :=
  let a := (q.lead.natAbs : Int)
  let b := if q.lead > 0 then -coeff else coeff
  let (r, c) := (rawCombine p q a b).primitive
  (r, a, b, c)

/-- Proofs have no loose bvars and are stored thunky (dormant until needed).
Open clauses are functions of the refutations of lits returning False. -/
structure Clause where
  /-- The array of literals that make up the clause. -/
  lits : Array Lit
  /-- The thunked proof of the clause, constructed only when needed. -/
  proof : Thunk Expr
  /-- Flag recording whether the clause is a learned clause; `false` by default. -/
  learned : Bool := false
  deriving Inhabited

/-- Wraps `body` in binders, lambdas if `lam` and arrows otherwise, assuming the failure of each
literal. -/
def bindMiss (V : Vars) (lam : Bool) (lits : Array Lit) (body : Expr) :=
  lits.foldr (fun lit e => (if lam then Expr.lam else Expr.forallE)
    `m (lit.miss V) e .default) body

/-- The largest leading variable index among the literals of a clause. -/
def Clause.top (c : Clause) := c.lits.foldl (fun t p => max t p.top) 0

/-- The proposition of a clause: the failure of all its literals implies `False`. -/
def Clause.type (c : Clause) (V : Vars) :=
  bindMiss V false c.lits (mkConst ``False)

/-- Building the literal set of a clause: drop manifestly false literals,
and keep just the weakest per linear part. -/
structure Compact where
  /-- A map from linear parts of literals to natural numbers, used to keep one literal per linear
  part. -/
  map : Std.HashMap Vec Nat := {}
  /-- The array of literals collected for the clause. -/
  lits : Array Lit := #[]
  deriving Inhabited

/-- Inserts a literal, keeping only the weakest literal for each linear part and ignoring false
constant ones. -/
def Compact.add (d : Compact) (p : Lit) : Compact :=
  if p.empty then d else
  let {map, lits} := d
  match map[p.vec]? with
  | none => ⟨map.insert p.vec lits.size, lits.push p⟩
  | some i => if lits[i]!.dominates p then ⟨map, lits⟩ else ⟨map, lits.set! i p⟩

/-- A proof that `p` fails, derived from the failure of the kept literal with the same linear part.
-/
def Compact.miss (d : Compact) (V : Vars) (p : Lit) (offset : Nat) : Expr :=
  if p.empty then p.refuteEmpty else
  let i := d.map[p.vec]!
  let q := d.lits[i]!
  let h := mkBVar (offset + d.lits.size - 1 - i)
  if q.strict == p.strict && q.const == p.const then h else
  mkApp7 (mkConst ``weaken) (toExpr p.strict) (toExpr q.strict) (enc p.const)
    (enc q.const) (vecExpr V p.vec) ok h

/-- Merges the literals of a clause that share a linear part, adjusting its proof accordingly. -/
def compact (V : Vars) (cl : Clause) : Clause :=
  let d := cl.lits.foldl Compact.add {}
  if d.lits.size == cl.lits.size then cl else
  ⟨d.lits, Thunk.mk fun _ =>
    bindMiss V true d.lits (mkAppN cl.proof.get (cl.lits.map fun p => d.miss V p 0)), cl.learned⟩

/-- A transformed literal together with the combination coefficients used, if any. -/
structure Transform where
  /-- The literal obtained by the transformation. -/
  lit : Lit
  /-- The triple of integer combination coefficients used by the transformation, if any. -/
  coeffs : Option (Int × Int × Int)

-- Cancel the top variable if possible with ¬q or q, as appropriate for the side.
/-- Eliminates the top variable of `p` using `q` when their leading signs match the chosen side,
otherwise leaves `p` unchanged. -/
def transform (left : Bool) (q p : Lit) : Transform :=
  if p.top == q.top && (decide (p.lead > 0) == decide (q.lead > 0)) == left then
    let (r, abc) := elim p q p.lead
    ⟨r, some abc⟩
  else ⟨p, none⟩

/-- The proof of one branch of a resolution step, feeding the parent clause proof with refutations
of its transformed literals. -/
def resolveBranch (V : Vars) (d : Compact) (q : Lit) (left : Bool)
    (cl : Clause) (ts : Array Transform) (parent : Expr) : Expr :=
  let body := (cl.lits.zip ts).foldl (init := parent) fun e (p, t) =>
    mkApp e <|
    if left && p == q then mkBVar 0
    else
      let h := d.miss V t.lit 1
      match t.coeffs with
      | none => h
      | some (a, b, c) =>
        let f := fuseCert V p q a b c
        mkAppN (mkConst (if left then ``fuse_neg else ``fuse_pos))
          #[enc a, enc b, enc c, f.p, f.q, f.r, f.pf, ok, ok, ok,
            toExpr p.strict, toExpr q.strict, h, mkBVar 0]
  let premise := if left then q.miss V
    else mkApp2 (mkConst ``Holds) (toExpr q.strict) (q.expr V)
  mkLambda `h .default premise body

/-- The learning step: transform, union and compact. No assignment needed here. -/
def resolve (V : Vars) (q : Lit) (left right : Clause) : Clause :=
  let ls := left.lits.map (transform true q)
  let rs := right.lits.map (transform false q)
  let add := fun (d : Compact) (t : Transform) => d.add t.lit
  let d := rs.foldl add (ls.foldl add {})
  ⟨d.lits, Thunk.mk fun _ =>
    let n := d.lits.size
    let b := mkApp4 (mkConst ``pivot) (toExpr q.strict) (q.expr V)
      (resolveBranch V d q true left ls (mkBVar (n + 2)))
      (resolveBranch V d q false right rs (mkBVar (n + 1)))
    let lt := left.type V
    let rt := right.type V
    mkApp6 (mkConst ``combine) lt rt (bindMiss V false d.lits (mkConst ``False))
      (mkLambda `l .default lt (mkLambda `r .default rt (bindMiss V true d.lits b)))
      left.proof.get right.proof.get, true⟩

-- Cuts partition a copy of ℚ oriented in the preferred-maximizing direction
-- (so we aim for the positive-most solution).
-- A cut (v,incl) denotes x≤v ("incl"), x<v if not.
/-- A bound on a variable: a rational value, whether it is included, the literal witnessing it, and
a count. -/
structure Cut where
  /-- The rational value of the bound on the variable. -/
  val : Rat
  /-- Whether the bound value itself is included in the allowed range. -/
  incl : Bool
  /-- The literal witnessing this bound. -/
  witness : Lit
  /-- A natural number count attached to the bound, equal to `1` by default. -/
  count : Nat := 1
  deriving Inhabited

/-- Orders cuts by value, placing an exclusive cut before an inclusive one of equal value. -/
def Cut.lt (a b : Cut) : Bool :=
  a.val < b.val || (a.val == b.val && b.incl && !a.incl)

/-- A clause with the cuts delimiting the allowed values of the current variable from below and
above. -/
structure Bounds where
  /-- The clause from which these bounds on the current variable arise. -/
  cl : Clause
  /-- The optional cut such that values to the left of it are allowed. -/
  below : Option Cut -- allowed left of this
  /-- The optional cut such that values to the right of it are allowed. -/
  above : Option Cut -- or right of this

/-- The value assigned to a variable, with the clause and cut that force it when the bound is
attained. -/
structure Assign where
  /-- The rational value assigned to the variable, in true coordinates. -/
  val : Rat -- true coord
  /-- The clause and cut forcing the value when the bound is attained, if any. -/
  locked : Option (Clause × Cut) -- if attained
  deriving Inhabited

/-- The array of assignments made so far, one per variable. -/
abbrev Trail := Array Assign

/-- Returns `v` if `mx` holds and `-v` otherwise. -/
def orient (mx : Bool) (v : Rat) := if mx then v else -v

/-- Interpret clause at x given trail for earlier variables. None if satisfied by a literal
not involving x, otherwise cuts with witnessing literals. A cut denotes the upper bound
literal itself or the complement of the lower bound literal. Either bound may be absent;
for conflict processing we'll be assuming x is the top variable, so not both absent. -/
def bounds? (mx : Bool) (x : Nat) (tr : Trail) (cl : Clause) : Option Bounds := Id.run do
  let mut below := none
  let mut above := none
  for p in cl.lits do
    let here := p.top == x
    let v := (if here then p.vec.tail else p.vec).foldl
      (fun v (i, k) => v + tr[i]!.val * k) (p.const : Rat)
    if here then
      let left := mx == decide (p.lead < 0)
      let c : Cut := ⟨orient mx (-v / p.lead), left != p.strict, p, 1⟩
      let update (old : Option Cut) : Option Cut :=
        match old with
        | none => some c
        | some o =>
          let prefer := if left then o.lt c else c.lt o
          some { (if prefer then c else o) with count := o.count + 1 }
      if left then below := update below else above := update above
    else if v > 0 || (v == 0 && !p.strict) then return none
  return some ⟨cl, below, above⟩

/-- Pivot choice heuristic in multiple-vs-multiple conflicts.

Take witness from upper cut, substitute some earlier variables using how their
assignments arise from endpoints (strictly earlier variables). Keeps the cut the
same at this trail.

Why do this? Many cost formulas are monotone computations of upper bounds from
some core parameters. When projecting conflicts through intermediate variables,
a cut written in terms of other intermediate values might reintroduce them with
the "wrong" sign in the new clause. We'd rather work over the core parameters;
cases will then split on those during search (not solely on active pieces of
piecewise-linear cost formulas). -/
def anchor (V : Vars) (tr : Trail) (q : Lit) : Lit := Id.run do
  let mut q := q
  let mut i := q.top
  repeat
    let some (j, k) := q.vec.find? (·.1 < i) | break
    i := j
    if V[j]!.pure then
      if let some (cl, c) := tr[j]!.locked then
        if !cl.learned then
          q := { (elim q c.witness k).1 with strict := q.strict }
  return q

/-- Clause A upper bounds x by cut a. At that bound (infinitesimally below, if open)
another clause B fails; in particular, its cut b for the lower bound is ≥ a.
Pick pivot cutting between a and b inclusive. After resolution, the literals involving x
come only from B's *upper* direction; all literals are violated at a. -/
def conflict (V : Vars) (tr : Trail)
    (A : Clause) (a : Cut) (B : Clause) (b : Cut) : Clause :=
  if a.count == 1 then resolve V a.witness A B
  else if b.count == 1 then resolve V b.witness B A
  else resolve V (anchor V tr a.witness) A B

/-- Choose preferred value for x or learn from conflict (see top of file). -/
def bucket (V : Vars) (tr : Trail) (clauses : Array Clause) : Assign ⊕ Clause := Id.run do
  let x := tr.size
  let mx := V[x]!.mx
  let bs := clauses.filterMap (bounds? mx x tr)
  let mut bound? : Option (Clause × Cut) := none
  for b in bs do
    if b.above.isNone then
      let u := b.below.get!
      if bound?.all (fun (_, a) => u.lt a) then bound? := some (b.cl, u)
  let some (A, a) := bound? |
    let high := bs.foldl (fun v b => max v (b.above.get!.val + 1)) 0
    return .inl ⟨orient mx high, none⟩
  -- Check endpoint (for open upper, just below).
  let mut lo := a.val - 1
  for b in bs do
    if b.below.all (·.lt a) then
      let req := b.above.get!
      if !req.lt a then return .inr (conflict V tr A a b.cl req)
      lo := max lo req.val
  if a.incl then return .inl ⟨orient mx a.val, some (A, a)⟩
  else return .inl ⟨orient mx ((a.val + lo) / 2), none⟩

/-- Outcome of the solver: unsatisfiable with a proof, or satisfiable with a trail of values. -/
inductive Result
  | unsat (proof : Expr)
  | sat (tr : Trail)
  deriving Inhabited

/-- `V[0]` required always, expr dotU. -/
def solve (V : Vars) (cs : Array Clause) : CoreM Result := do
  let mut buckets := Array.replicate V.size #[]
  for cl in cs do
    let cl := compact V cl
    let x := cl.top
    if x == 0 then
      if cl.lits.isEmpty then return .unsat cl.proof.get
    else buckets := buckets.modify x (·.push cl)
  let mut tr : Trail := #[⟨1, none⟩]
  repeat
    if tr.size == V.size then return .sat tr
    match bucket V tr buckets[tr.size]! with
    | .inl a => tr := tr.push a
    | .inr cl =>
      let mut cl := cl
      repeat
        Core.checkSystem "Oom"
        let x := cl.top
        if x == 0 then return .unsat cl.proof.get
        buckets := buckets.modify x (·.push cl)
        let locked := tr[x]?.bind (·.locked)
        tr := tr.shrink x
        -- Optimization: at the new top, if the offending value was itself
        -- locked by a clause, see if we can continue conflict processing.
        let some (A, a) := locked | break
        let some b := bounds? V[x]!.mx x tr cl | break
        let some req := b.above | break
        cl := conflict V tr A a cl req
  return .sat tr

/-- The distinguished first variable, representing the constant `1`. -/
def one : Var := { expr := mkConst ``dotU, mx := true }

end
end FM
end OAI.NumberTheory.HeckeWeil.Flats.Oom
