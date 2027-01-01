/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Pool
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Words
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Arity

/-! # Queries, packs and pools -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open EC Igneous NSA Growth

/-- The slants: internal integer-valued functions on tiles and `I`. -/
abbrev Slant (I : Obj.{0}) := Tile ⟶ᵢ I ⟶ᵢ ℤˢ

/-- The internal object of queries on `I`, assembled from the spectral queries. -/
@[internal] def queryObj (E : Env) (I : Obj.{0}) : Obj :=
  ★[j := job E, T := Tile](Spectral.Query j T I)

/-- The type of queries on `I`. -/
abbrev Query (E : Env) (I : Obj.{0}) : Type := queryObj E I

variable {E : Env} {I A B : Obj.{0}}

namespace Query

/-- The vector (slant) of a query. -/
@[internal] def vec (u : Query E I) : Slant I := ★(u.vec)
/-- The test (pick) of a query. -/
@[internal] def test (u : Query E I) : Pick E := ★(u.test)
/-- The rate of a query. -/
@[internal] def rate (u : Query E I) : ℝˢ := ★(u.rate)
/-- The query with vector `v`, test `T` and rate `q`. -/
@[internal] def mk (v : Slant I) (T : Pick E) (q : ℝˢ) : Query E I := ★(⟨v,T,q⟩)
/-- The reverse of a query. -/
@[internal] def reverse (u : Query E I) : Query E I := ★(u.reverse)

@[simp] theorem vec_mk (v : Slant I) (T : Pick E) (q) : (mk v T q).vec = v := by standardize; rfl
@[simp] theorem test_mk (v : Slant I) (T : Pick E) (q) : (mk v T q).test = T := by standardize; rfl
@[simp] theorem rate_mk (v : Slant I) (T : Pick E) (q) : (mk v T q).rate = q := by standardize; rfl
@[simp] theorem reverse_vec (u : Query E I) : u.reverse.vec = u.vec := by standardize; rfl
@[simp] theorem reverse_rate (u : Query E I) : u.reverse.rate = u.rate := by standardize; rfl
@[simp] theorem reverse_test (u : Query E I) :
    pickRead u.reverse.test = opack (fun x => pickRead u.test (-x)) := by standardize; rfl

end Query

/-- The packs of queries: internal families of queries indexed by `A`. -/
abbrev QPack (E : Env) (I A : Obj.{0}) := A ⟶ᵢ queryObj E I

/-- The pins: `I` paired with a Boolean. -/
abbrev pins (I : Obj.{0}) := I ×ᵢ fixed Bool

/-- The internal object of pool data: roots and rates over `I`. -/
abbrev poolObj (E : Env) (I : Obj.{0}) := (I ⟶ᵢ Rod E) ×ᵢ (I ⟶ᵢ ℝˢ)
/-- The type of pools on `I`. -/
abbrev Pool (E : Env) (I : Obj.{0}) : Type := poolObj E I

namespace Pool

variable (P : Pool E I)

/-- The roots of the pool: the first component. -/
@[internal] def root : I ⟶ᵢ Rod E := ifst P
/-- The rates of the pool: the second component. -/
@[internal] def rate : I ⟶ᵢ ℝˢ := isnd P
/-- The pool with roots `x` and rates `q`. -/
@[internal] def mk (x : I ⟶ᵢ Rod E) (q : I ⟶ᵢ ℝˢ) : Pool E I := ipair x q

@[simp] theorem root_mk (x : I ⟶ᵢ Rod E) (q) : (mk x q).root = x := by standardize; rfl
@[simp] theorem rate_mk (x : I ⟶ᵢ Rod E) (q) : (mk x q).rate = q := by standardize; rfl

/-- The internal world object of spectral pools over jobs, tone space and tiles. -/
abbrev world (E : Env) (I : Obj.{0}) : Obj :=
  ★[j := job E, X := ToneSpace E, C := Tile](Spectral.Pool j X C I)

/-- The world pool built from the roots and rates of `P`. -/
@[internal] def worldPool : world E I :=
  ★(⟨Prod.fst,P.1,P.2⟩)

/-- The rod of a slant in the pool. -/
@[internal] def rod (v : Slant I) : Rod E := ★[w := P.worldPool](w.rod v)

/-- The line of a query: the probe line of the rod of its vector with its test. -/
@[internal] def line (u : Query E I) : Line E := probeLine (P.rod u.vec) u.test

/-- The book of lines of a pack of queries. -/
@[internal] def lines (a : QPack E I A) : Book E A := opack fun j => P.line (a j)

@[simp] theorem lines_apply (a : QPack E I A) (j) : P.lines a j = P.line (a j) := by
    standardize; rfl

/-- The peg query at a pin. -/
@[internal] def peg (p : pins I) : Query E I := ★[w := P.worldPool](w.peg p)
/-- The pack of pegs, one query per pin. -/
@[internal] def pegs : QPack E I (pins I) := opack P.peg

@[simp] theorem pegs_apply (p) : P.pegs p = P.peg p := by standardize; rfl

theorem peg_vec_entry (p b i) [Decidable (i = ifst p)] :
    (P.peg p).vec b i = if i = ifst p then 1 else 0 := by
  split <;> rename_i h <;> standardize with h <;> simp [Spectral.Pool.peg,h]

@[simp] theorem peg_rate (p) : (P.peg p).rate = P.rate (ifst p) := by standardize; rfl
@[simp] theorem peg_test (p) : (P.peg p).test = basicPick E (isnd p) := by standardize; rfl

@[simp] theorem peg_rod [f : HFinite I] (p) :
    P.rod (P.peg p).vec = P.root (ifst p) := by
  standardize with f
  let := Fintype.ofFinite I
  exact Spectral.Pool.peg_rod _ p

end Pool
end OAI.NumberTheory.RankCircuits.Harp
