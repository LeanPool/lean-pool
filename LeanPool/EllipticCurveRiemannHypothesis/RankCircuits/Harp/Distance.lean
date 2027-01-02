/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Pool
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Octave

/-! # Pool scopes, priced picks and valid queries -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open EC Igneous NSA Growth

/-- The pool scope at scale `g`: a zone of `g`, independent of the environment. -/
@[trop_unfold] def PoolScope (_E : Env) (g : Scale) := Zone g

/-- Fine enough for a query at precision g; not finer than the last master price. -/
@[trop_unfold] def Fine (E : Env) (g : Scale) (q : ℝˢ) :=
  0 < q ∧ g.Tiny q ∧ (master E)⁻¹ ^ 2 ≤ q ∧ PoolScope E g

variable {E : Env} {I A : Obj.{0}} {g : Scale}

theorem Fine.floor {q} (h : Fine E g q) : (master E)⁻¹ ^ 2 ≤ q := h.2.2.1
theorem Fine.zone {q} (h : Fine E g q) : Zone g := h.2.2.2

/-- A pick `T` is priced when every probe line of it is soft. -/
def Priced (T : Pick E) := ∀ x, Soft (probeLine x T)

theorem Blue.priced {T : Pick E} (h : Blue T) : Priced T := h.soft

theorem priced_basic (E : Env) (s) : Priced (basicPick E s) := (basic_blue E s).priced

theorem Query.priced_reverse {u : Query E I} (h : Priced u.test) :
    Priced u.reverse.test := by
  intro x
  rw [show probeLine x u.reverse.test = probeLine (-x) u.test by standardize; rfl]
  exact h _

theorem PoolScope.lt_alto (h : PoolScope E g) : g ≤ alto := by trop
theorem PoolScope.lt_top (h : PoolScope E g) : g ≤ topS := by trop

namespace Pool

variable (P : Pool E I)

/-- Axis price unit divided by a volume price unit. -/
@[internal, trop_unfold] def factor (w : ℝˢ) (i : I) : ℝˢ :=
  hsqrt (P.rate i) / hsqrt w

/-- The shape of a query at tile `b` and index `i`: the pool factor times the query vector entry. -/
@[internal, trop_unfold] def shape (u : Query E I) (b : Tile) (i : I) : ℝˢ :=
  P.factor u.rate i * u.vec b i

/-- Cost length relative to a volume reference. -/
@[internal,trop_unfold] def span (w : ℝˢ) (u : Query E I) : ℝˢ :=
  2 * u.rate / w

/-- A pool is ready at scale `g`: scope holds, `g` makes `I` small, and each rate is fine. -/
structure Ready (g : Scale) : Prop where
  scope : PoolScope E g
  small : g.Small I
  fine (i : I) : Fine E g (P.rate i)

/-- A query `u` is valid at scale `g`: its rate is fine, its test is priced, and all shapes are
moderate. -/
structure Valid (g : Scale) (u : Query E I) : Prop where
  fine : Fine E g u.rate
  priced : Priced u.test
  mod (b i) : g.Mod (P.shape u b i)

theorem ringing (u : Query E I) : Ringing (P.line u) := ringing_probe _ _

variable {P}

theorem Valid.soft {u} (h : P.Valid g u) : Soft (P.line u) := h.priced _

theorem Ready.shape_peg (r : P.Ready g) (p b i) [Decidable (i = ifst p)] :
    P.shape (P.peg p) b i = if i = ifst p then 1 else 0 := by
  rw [shape,peg_vec_entry,peg_rate]
  split
  · subst i
    rw [factor,div_self (by trop [r.fine (ifst p)])]
    standardize; simp
  · rw [show ((0 : ℤˢ) : ℝˢ) = 0 by standardize; simp,mul_zero]

theorem Ready.peg (r : P.Ready g) (p) : P.Valid g (P.peg p) := by
  classical
  refine ⟨?_,?_,fun b i => ?_⟩
  · rw [peg_rate]; exact r.fine _
  · rw [peg_test]; exact priced_basic _ _
  · rw [r.shape_peg]; split <;> trop

end Pool
end OAI.NumberTheory.RankCircuits.Harp
