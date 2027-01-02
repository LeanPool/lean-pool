/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Embedding

/-! # Trials, requests, ballots and winners -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR
variable {S : Studio}

/-- A predicate `N` selecting neutral objects of the carpet, together with its input data. -/
structure Setup (P : Carpet S) where
  /-- The predicate selecting the neutral objects of the carpet. -/
  N : S.Obj → Prop
  input : P.Input N

/-- Extreme slope bound, expressed as estimates from bottom and top. -/
structure Band (Q : Carpet S) (A : S.Obj) (c : ℝ) : Prop where
  upper {x : Q.Cut A} : Q.Reg x → Q.deg x ≤ c * len x
  lower {x : Q.Cut A} : Q.Reg x → Q.deg x ≤ Q.total A + c * (Q.rk A - len x)

variable {P : Carpet S}

/-- A tolerance-`tol` enlargement of the carpet `P` along an embedding, preserving totals and glides
and satisfying band and strip conditions. -/
structure Trial (σ : Setup P) where
  /-- The enlarged carpet of the trial. -/
  Q : Carpet S
  /-- The embedding of `P` into the enlarged carpet `Q`. -/
  e : P.Emb Q
  /-- The tolerance of the trial, between zero and one. -/
  tol : ℝ
  tol_nonneg : 0 ≤ tol
  tol_le : tol ≤ 1
  sym : Q.Sym
  total (A) : Q.total A = P.total A
  glide {A B} {f : S.Hom A B} {k} : P.Glide f k → Q.Glide f k
  band {A} : σ.N A → Q.Band A tol
  orth {A B} (x : Q.Cut A) (y : P.Cut B) : Q.Orth x (e.cut y)
  reg_strip {A B} {x x' : Q.Cut A} {y : P.Cut B} :
    Q.Reg x → Q.Reg x' → x ≤ x' → P.Reg y →
    Q.Reg (Q.strip x x' (e.cut y))
  bound_strip {A B} {x x' : Q.Cut A} {y : P.Cut B} :
    Q.Reg x → Q.Reg x' → x ≤ x' → P.Reg y →
    Q.deg x * P.rk B + len x * P.total B +
      (Q.deg x' - Q.deg x) * len y + (len x' - len x) * P.deg y ≤
    Q.deg (Q.strip x x' (e.cut y))
  twist_strip {B C} {f : S.Hom B C} {k} (g : P.Glide f k)
      {A} {x x' : Q.Cut A} {y : P.Cut B} :
    Q.Reg x → Q.Reg x' → x ≤ x' → P.Reg y →
    Q.deg (Q.strip x x' (e.cut (P.map f y))) - Q.deg (Q.strip x x' (e.cut y)) =
      len x * (P.total C - P.total B) +
      (len x' - len x) * (P.deg (P.map f y) - P.deg y)

/-- Tilt with nonnegative weight and two references. -/
structure Tint (L : Type*) where
  /-- The first reference of the tilt. -/
  u : L
  /-- The second reference of the tilt. -/
  v : L
  /-- The nonnegative weight of the tilt. -/
  w : ℝ
  nonneg : 0 ≤ w

namespace Tint
variable {L M : Type*}

/-- Applies `f` to both reference points of a tilt, keeping its weight. -/
def map (f : L → M) (t : Tint L) : Tint M :=
  ⟨f t.u, f t.v, t.w, t.nonneg⟩

instance [Bot L] : Zero (Tint L) :=
  ⟨⟨⊥, ⊥, 0, le_rfl⟩⟩

variable [Lattice L] [Len L]

/-- The function `x ↦ w * (len (x ⊓ u) + len (x ⊓ v))` of a tilt. -/
def val (t : Tint L) (x : L) :=
  t.w * (len (x ⊓ t.u) + len (x ⊓ t.v))

/-- Adds the valuation of the tilt `t` to the degree `d`. -/
def add (t : Tint L) (d : Deg L ℝ) := d.plus t.val

end Tint

mutual
  /-- A request: two references, a nonnegative weight, a strike `t` and a positive quadratic
  coefficient `β`. -/
  inductive Request (P : Carpet S) : S.Obj → Type 1 where
    | mk {A} (u v : Ref P A) (w : ℝ) (hw : 0 ≤ w) (t β : ℝ) (hβ : 0 < β) : Request P A

  /-- A symbolic reference to a cut: an old regular cut, a request's answer, or its cylinder or
  preimage. -/
  inductive Ref (P : Carpet S) : S.Obj → Type 1 where
    | old {A} (x : P.Cut A) (reg : P.Reg x) : Ref P A
    | gen {A} (r : Request P A) : Ref P A
    | cyl {A} (r : Request P A) (B : S.Obj) : Ref P (A * B)
    | pre {A B} (f : S.Hom A B) (r : Request P B) : Ref P A
end

mutual
  /-- The nesting depth of a request, one more than the maximum depth of its two references. -/
  def Request.depth : {A : S.Obj} → Request P A → ℕ
    | _, .mk u v .. => max u.depth v.depth + 1

  /-- The depth of a reference: zero for old cuts, else the depth of the underlying request. -/
  def Ref.depth : {A : S.Obj} → Ref P A → ℕ
    | _, .old .. => 0
    | _, .gen r | _, .cyl r _ | _, .pre _ r => r.depth
end

/-- A request bundled with its object. -/
structure Ticket (P : Carpet S) where
  /-- The object on which the request is made. -/
  A : S.Obj
  /-- The request on the object `A`. -/
  req : Request P A

/-- The ticket consisting of the request `r` and its object. -/
def Request.ticket {A} (r : Request P A) : Ticket P := ⟨_, r⟩

namespace Ticket

/-- The depth of the ticket's request. -/
def depth (i : Ticket P) := i.req.depth

open Classical in
/-- A linear order on `I` comparing first by `d`, then by a chosen well-order. -/
@[instance_reducible] def depthOrder {I : Type*} (d : I → ℕ) : LinearOrder I :=
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  LinearOrder.lift' (fun i => toLex (d i, i)) (fun _ _ h => congrArg (Prod.snd ∘ ofLex) h)

instance : LinearOrder (Ticket P) := depthOrder depth

instance : WellFoundedLT (Ticket P) :=
  (wellFounded_lt.prod_lex WellOrderingRel.isWellOrder.wf).onFun
    (f := fun i : Ticket P => (i.depth, i))

lemma lt_of_depth_lt {i j : Ticket P} (h : i.depth < j.depth) : i < j :=
  Prod.Lex.left _ _ h

end Ticket

namespace Request
variable {A : S.Obj}

/-- The tilt formed by the two references and weight of a request. -/
def refs : Request P A → Tint (Ref P A)
  | .mk u v w hw .. => ⟨u, v, w, hw⟩

/-- The strike parameter `t` of a request. -/
def strike : Request P A → ℝ
  | .mk _ _ _ _ t .. => t

/-- The positive quadratic coefficient `β` of a request. -/
def beta : Request P A → ℝ
  | .mk _ _ _ _ _ β _ => β

lemma pos (r : Request P A) : 0 < r.beta := by
  cases r; exact ‹(0 : ℝ) < _›

lemma u_lt (r : Request P A) : r.refs.u.depth < r.depth := by
  cases r; rw [depth]; exact Nat.lt_succ_of_le (le_max_left ..)

lemma v_lt (r : Request P A) : r.refs.v.depth < r.depth := by
  cases r; rw [depth]; exact Nat.lt_succ_of_le (le_max_right ..)

end Request

/-- A trial together with a regular cut chosen as the answer to every request. -/
structure Ballot (σ : Setup P) extends Trial σ where
  /-- The cut of `Q` chosen as the answer to each request. -/
  vote {A} : Request P A → Q.Cut A
  reg_vote {A} (r : Request P A) : Q.Reg (vote r)

variable {σ : Setup P}

namespace Ballot
variable (W : Ballot σ)

/-- Interprets a symbolic reference as a cut in the ballot's carpet. -/
def read : {A : S.Obj} → Ref P A → W.Q.Cut A
  | _, .old x _ => W.e.cut x
  | _, .gen r => W.vote r
  | _, .cyl r B => W.Q.right (W.vote r) B
  | _, .pre f r => W.Q.comap f (W.vote r)

/-- The tilt of a request with its references read in the ballot. -/
def tint {A} (r : Request P A) : Tint (W.Q.Cut A) := r.refs.map W.read

/-- Request objective at `x`: degree plus tilt minus `strike * len x` plus `beta * len x ^ 2`. -/
def objective {A} (r : Request P A) (x : W.Q.Cut A) :=
  W.Q.deg x + (W.tint r).val x - r.strike * len x + r.beta * len x ^ 2

/-- The objective of the ticket's request at the ballot's vote. -/
def score (i : Ticket P) := W.objective i.req (W.vote i.req)

/-- A tolerance-zero ballot whose scores are nearly maximal among small-tolerance ballots matching
all earlier scores. -/
structure Sharp : Prop where
  zero : W.tol = 0
  sharp (i : Ticket P) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ B : Ballot σ, B.tol ≤ δ →
      (∀ j, j < i → W.score j ≤ B.score j) →
      B.score i ≤ W.score i + ε

/-- A sharp ballot whose votes are dense in the cuts of every object. -/
structure Winner : Prop extends W.Sharp where
  dense (A) : DenseRange (@W.vote A)

end Ballot

end OAI.NumberTheory.BSD.RADCOM.Carpet
