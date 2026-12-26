/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.EffDefs
public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.MvPolynomial

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.QE
import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.QuantifierBasic
import LeanPool.ABCConjecture.NumberTheory.Transcendence.Eff.Nonuniform

/-!
# Effective formulas in disjunctive normal form

Also: an applicative operation on tasks for gathering a finite list of
parameters. Used to rename variables (even when variable equality cannot
be decided).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

namespace DNF

variable {V W Z : Type}

/-- An integral polynomial paired with the required truth value of its positivity test. -/
abbrev Literal (V : Type) := MvPolynomial V ℤ × Bool
/-- A list of signed polynomial tests to be satisfied simultaneously. -/
abbrev Clause (V : Type) := List (Literal V)

/-- The required Boolean agrees with whether the polynomial is strictly positive on the
assignment. -/
def Test (i : Literal V) (x : V → ℝ) : Prop :=
  i.2 = true ↔ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x i.1

/-- Every literal of the clause holds at the assignment. -/
def Sat (c : Clause V) (x : V → ℝ) : Prop :=
  ∀ i ∈ c, Test i x

theorem eval_iff (d : DNF V) (x : V → ℝ) :
    d.eval x ↔ ∃ c ∈ d, Sat c x := Iff.rfl

/-- The formula with the single empty clause, satisfied by every assignment. -/
def top : DNF V := [[]]
/-- The formula with no clauses, satisfied by no assignments. -/
def bot : DNF V := []
/-- The formula consisting of one signed polynomial test. -/
def lit (p : MvPolynomial V ℤ) (b : Bool) : DNF V := [[(p, b)]]

/-- Conjoin two formulas by concatenating the clauses for each pair of choices. -/
def conj (d e : DNF V) : DNF V :=
  d.flatMap fun c => e.map fun c' => c ++ c'

/-- Disjoin two formulas by concatenating their lists of alternative clauses. -/
def disj (d e : DNF V) : DNF V := d ++ e

/-- Conjoin a list of formulas, using the true formula for the empty list. -/
def allOf (l : List (DNF V)) : DNF V := l.foldr conj top
/-- Disjoin a list of formulas, using the false formula for the empty list. -/
def anyOf (l : List (DNF V)) : DNF V := l.foldr disj bot

/-- Negate a clause by disjoining the negations of its literals. -/
def notClause (c : Clause V) : DNF V := anyOf (c.map fun i => lit i.1 !i.2)
/-- Negate a formula by conjoining the negations of all its clauses. -/
def neg (d : DNF V) : DNF V := allOf (d.map notClause)

@[simp] theorem eval_top (x : V → ℝ) : top.eval x := by simp [top, eval]
@[simp] theorem eval_bot (x : V → ℝ) : ¬ bot.eval x := by simp [bot, eval]

@[simp] theorem eval_lit (p : MvPolynomial V ℤ) (b : Bool) (x : V → ℝ) :
    (lit p b).eval x ↔ (b = true ↔ 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) := by
  simp [lit, eval, -Prod.forall]

@[simp] theorem eval_conj (d e : DNF V) (x : V → ℝ) :
    (d.conj e).eval x ↔ d.eval x ∧ e.eval x := by
  simp only [eval_iff]
  constructor
  · rintro ⟨clause, membership, satisfaction⟩
    obtain ⟨left, hleft, membership⟩ := List.mem_flatMap.mp membership
    obtain ⟨right, hright, rfl⟩ := List.mem_map.mp membership
    exact ⟨⟨left, hleft, fun i hi => satisfaction i (List.mem_append_left _ hi)⟩,
      ⟨right, hright, fun i hi => satisfaction i (List.mem_append_right _ hi)⟩⟩
  · rintro ⟨⟨left, hleft, hs⟩, ⟨right, hright, ht⟩⟩
    refine ⟨left ++ right, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨left, hleft, List.mem_map.mpr ⟨right, hright, rfl⟩⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (hs i) (ht i)

@[simp] theorem eval_disj (d e : DNF V) (x : V → ℝ) :
    (d.disj e).eval x ↔ d.eval x ∨ e.eval x := by
  simp [disj, eval, or_and_right, exists_or]

@[simp] theorem eval_allOf (l : List (DNF V)) (x : V → ℝ) :
    (allOf l).eval x ↔ ∀ d ∈ l, d.eval x := by
  induction l with
  | nil => simp [allOf]
  | cons d l ih =>
    change (d.conj (allOf l)).eval x ↔ _
    simp [ih]

@[simp] theorem eval_anyOf (l : List (DNF V)) (x : V → ℝ) :
    (anyOf l).eval x ↔ ∃ d ∈ l, d.eval x := by
  induction l with
  | nil => simp [anyOf]
  | cons d l ih =>
    change (d.disj (anyOf l)).eval x ↔ _
    simp [ih]

theorem eval_notClause (c : Clause V) (x : V → ℝ) :
    (notClause c).eval x ↔ ¬ Sat c x := by
  simp [notClause, Sat, Test, -Prod.forall, -Prod.exists, not_iff]

@[simp] theorem eval_neg (d : DNF V) (x : V → ℝ) :
    d.neg.eval x ↔ ¬ d.eval x := by
  rw [eval_iff d]
  simp [neg, eval_notClause]

/-- Change the polynomial in a literal while retaining its Boolean sign. -/
def mapLit (f : MvPolynomial V ℤ → MvPolynomial W ℤ) (i : Literal V) : Literal W := (f i.1, i.2)
/-- Apply the polynomial transformation to every literal of a clause. -/
def mapClause (f : MvPolynomial V ℤ → MvPolynomial W ℤ) (c : Clause V) : Clause W :=
  c.map (mapLit f)
/-- Apply the polynomial transformation to every clause of the formula. -/
def mapPoly (f : MvPolynomial V ℤ → MvPolynomial W ℤ) (d : DNF V) : DNF W :=
  d.map (mapClause f)

/-- Rename the variables of every polynomial in the formula. -/
def rename (f : V → W) : DNF V → DNF W := mapPoly (MvPolynomial.rename f)

/-- Substitute a polynomial for each variable throughout the formula. -/
def bind (f : V → MvPolynomial W ℤ) : DNF V → DNF W := mapPoly (MvPolynomial.aeval f)

theorem eval_mapPoly (f : MvPolynomial V ℤ → MvPolynomial W ℤ) (x : W → ℝ) (y : V → ℝ)
    (h : ∀ p, MvPolynomial.eval₂ (Int.castRingHom ℝ) x (f p) =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) y p)
    (d : DNF V) :
    (mapPoly f d).eval x ↔ d.eval y := by
  simp [mapPoly, eval, mapClause, mapLit, -Prod.exists, -Prod.forall, h]

@[simp] theorem eval_rename (f : V → W) (d : DNF V) (x : W → ℝ) :
    (d.rename f).eval x ↔ d.eval (x ∘ f) :=
  eval_mapPoly _ _ _ (MvPolynomial.eval₂_rename _ _ _) _

@[simp] theorem eval_bind (f : V → MvPolynomial W ℤ) (d : DNF V) (x : W → ℝ) :
    (d.bind f).eval x ↔ d.eval (fun i => MvPolynomial.eval₂ (Int.castRingHom ℝ) x (f i)) :=
  eval_mapPoly _ _ _ (MvPolynomial.comp_aeval_apply f (MvPolynomial.aeval x)) _

@[effect] theorem can_top :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.top V)) := by
  unfold DNF.top
  eff

@[effect] theorem can_bot :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.bot V)) := by
  unfold DNF.bot
  eff

@[effect] theorem can_lit :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.lit V)) := by
  unfold DNF.lit
  eff

@[effect] theorem can_conj :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.conj V)) := by
  unfold DNF.conj
  eff

@[effect] theorem can_disj :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.disj V)) := by
  unfold DNF.disj
  eff

@[effect] theorem can_allOf :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.allOf V)) := by
  unfold DNF.allOf
  eff

@[effect] theorem can_anyOf :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.anyOf V)) := by
  unfold DNF.anyOf
  eff

@[effect] theorem can_notClause :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.notClause V)) := by
  unfold DNF.notClause
  eff

@[effect] theorem can_neg :
    Can (ALL (V : Type) [ERep V],
      getE (@DNF.neg V)) := by
  unfold DNF.neg
  eff

@[effect] theorem can_mapLit :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.mapLit V W)) := by
  unfold DNF.mapLit
  eff

@[effect] theorem can_mapClause :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.mapClause V W)) := by
  unfold DNF.mapClause
  eff

@[effect] theorem can_mapPoly :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.mapPoly V W)) := by
  unfold DNF.mapPoly
  eff

@[effect] theorem can_rename :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.rename V W)) := by
  unfold DNF.rename
  eff

@[effect] theorem can_bind :
    Can (ALL (V : Type) (W : Type) [ERep V] [ERep W],
      getE (@DNF.bind V W)) := by
  unfold DNF.bind
  eff

end DNF

/-! ## Gathering finite support -/

universe u

/-- An effective task that can receive an arbitrarily sized finite environment of parameters. -/
abbrev EnvTask (V : Type u) := ∀ n : ℕ, (Fin n → V) → ETask

/-- Solve task after gathering enough parameters. Synthesize a finite
environment, and prepare to solve the task in any finite environment
that extends this. -/
def gather {V : Type u} [ERep V] (A : EnvTask V) : ETask :=
  SOME n, SOME v : Fin n → V,
    getE n ∧ₑ getE v ∧ₑ
    INPUT (m : ℕ) (w : Fin m → V) (e : Fin n → Fin m), ALL (_ : w ∘ e = v), A m w

namespace Gather

/-- Discharge: you get a finite environment and solution. -/
theorem run :
    Can (ALL (V : Type*) [ERep V] (A : EnvTask V),
      gather A ⟶ₑ SOME n, SOME v : Fin n → V, getE n ∧ₑ getE v ∧ₑ A n v) := by
  eff_intro' V A +h
  eff_obtain n v (data) := h
  eff_use n
  eff_use v
  eff_split
  · eff
  eff_split
  · eff
  eff_apply data eff_snd eff_snd n v id rfl <;> eff

theorem unit :
    Can (ALL (V : Type*) [ERep V] (A : EnvTask V),
      (INPUT n v, A n v) ⟶ₑ gather A) := by
  eff_intro' V A
  eff_use 0
  eff_use Fin.elim0
  eff

theorem ap :
    Can (ALL (V : Type*) [ERep V] (A B : EnvTask V),
      gather A ⟶ₑ gather (fun n v => A n v ⟶ₑ B n v) ⟶ₑ gather B) := by
  eff_intro' V A B +h +k
  eff_obtain m v (alg) := h
  eff_obtain n w (fn) := k
  eff_use m + n
  eff_use Fin.append v w
  eff_split
  · eff
  eff_split
  · unfold Fin.append; eff
  eff_intro l u e he
  eff_apply fn eff_snd eff_snd l u (e ∘ Fin.natAdd m)
  · rw [← Function.comp_assoc, he]; ext; simp
  · eff
  · eff
  · eff
  · eff_apply alg eff_snd eff_snd l u (e ∘ Fin.castAdd n)
    · rw [← Function.comp_assoc, he]; ext; simp
    all_goals eff

theorem variable_pick :
    Can (ALL (V : Type*) [ERep V], INPUT x : V,
      gather (fun n v => FIND i : Fin n, v i = x)) := by
  eff_intro' V x
  eff_use 1
  eff_use fun _ => x
  eff_split
  · eff
  eff_split
  · eff
  eff_intro _ w e he
  eff_use e 0
  · eff
  · exact congrFun he 0

theorem list :
    Can (ALL (V : Type*) [ERep V] (α : Type*) [ERep α]
        (β : ℕ → Type*) [∀ n, ERep (β n)]
        (f : ∀ n, (Fin n → V) → β n → α),
      (INPUT a : α, gather (fun n v => FIND b : β n, f n v b = a)) ⟶ₑ
      INPUT l : List α, gather (fun n v => FIND k : List (β n), k.map (f n v) = l)) := by
  eff_intro' V α β f +h
  eff_list_induction a l ih
  · eff_apply unit
    eff_intro _ _
    eff_use []
    · eff
    · rfl
  · eff_apply ap V (fun n v => FIND k : List (β n), k.map (f n v) = l)
    · eff_apply ih
    eff_apply ap V (fun n v => FIND b : β n, f n v b = a)
    · eff_apply h; eff
    eff_apply unit
    eff_intro n v s t
    eff_obtain b hb := s
    eff_obtain k hk := t
    eff_use b :: k
    · eff
    · rw [List.map_cons, hb, hk]

open MvPolynomial in
/-- Lift any operation for gathering variables (i.e. finding a
variable whose rename gives the input variable) to gather polynomials. -/
theorem mvPolynomial :
    Can (ALL (V : Type*) [ERep V] (σ : Type*) [ERep σ]
        (τ : ℕ → Type*) [∀ n, ERep (τ n)]
        (r : ∀ n, (Fin n → V) → τ n → σ)
        (R : Type*) [CommSemiring R] [ERep R],
      (INPUT x : σ, gather (fun n v => FIND i : τ n, r n v i = x)) ⟶ₑ
      INPUT p : MvPolynomial σ R,
        gather (fun n v => FIND q : MvPolynomial (τ n) R, rename (r n v) q = p)) := by
  eff_intro' V σ τ r R +g
  let A (p : MvPolynomial σ R) : EnvTask V :=
    fun n v => FIND q : MvPolynomial (τ n) R, rename (r n v) q = p
  eff_apply Mv.can_induction R σ (fun p => gather (A p))
  · eff_apply unit
    eff_intro _ _
    eff_use 0
    · eff
    · rw [map_zero]
  · eff_intro a
    eff_apply unit
    eff_intro _ _
    eff_use C a
    · eff
    · rw [rename_C]
  · eff_intro p q ih jh
    eff_apply ap V (A q)
    · eff_apply jh
    eff_apply ap V (A p)
    · eff_apply ih
    eff_apply unit
    eff_intro n v s t
    eff_obtain p' hp := s
    eff_obtain q' hq := t
    eff_use p' + q'
    · eff
    · rw [map_add, hp, hq]
  · eff_intro p x ih
    eff_apply ap V (A p)
    · eff_apply ih
    eff_apply ap V (fun n v => FIND i : τ n, r n v i = x)
    · eff_apply g; eff
    eff_apply unit
    eff_intro n v s t
    eff_obtain i hi := s
    eff_obtain q hq := t
    eff_use q * X i
    · eff
    · rw [map_mul, hq, rename_X, hi]

theorem dnf :
    Can (ALL (V : Type*) [ERep V] (σ : Type) [ERep σ]
        (τ : ℕ → Type) [∀ n, ERep (τ n)]
        (r : ∀ n, (Fin n → V) → τ n → σ),
      (INPUT x : σ, gather (fun n v => FIND i : τ n, r n v i = x)) ⟶ₑ
      INPUT d : DNF σ, gather (fun n v => FIND e : DNF (τ n), e.rename (r n v) = d)) := by
  eff_intro' V σ τ r +h
  eff_apply list V (DNF.Clause σ) (fun n => DNF.Clause (τ n))
    (fun n v => DNF.mapClause (MvPolynomial.rename (r n v)))
  eff_apply list V (DNF.Literal σ) (fun n => DNF.Literal (τ n))
    (fun n v => DNF.mapLit (MvPolynomial.rename (r n v)))
  eff_intro i
  eff_apply ap V (fun n v =>
    FIND q : MvPolynomial (τ n) ℤ, MvPolynomial.rename (r n v) q = i.1)
  · eff_apply mvPolynomial V σ τ r ℤ
    · eff_apply h
    · eff
  eff_apply unit
  eff_intro _ _ s
  eff_obtain q hq := s
  eff_use (q, i.2)
  · eff
  · exact Prod.ext hq rfl

theorem variable_sum :
    Can (ALL (V : Type*) [ERep V] (W : Type*) [ERep W],
      INPUT x : V ⊕ W,
        gather (fun n v => FIND y : Fin n ⊕ W, Sum.map v id y = x)) := by
  eff_intro' V W x
  eff_destruct! x with [a] [b]
  · eff_apply ap V (fun n v => FIND i : Fin n, v i = a)
    · eff_apply variable_pick; eff
    eff_apply unit
    eff_intro _ _ s
    eff_obtain i hi := s
    eff_use Sum.inl i
    · eff
    · simp [hi]
  · eff_apply unit
    eff_intro _ _
    eff_use Sum.inr b
    · eff
    · rfl

end Gather

namespace DNF

/-- Find a version using only finitely many variables. -/
theorem can_finite :
    Can (ALL (V : Type) [ERep V],
      INPUT d : DNF V, SOME (n : ℕ) (v : Fin n → V) (e : DNF (Fin n)),
        ensureE (e.rename v = d) (getE n ∧ₑ getE v ∧ₑ getE e)) := by
  eff_intro' V d
  eff_obtain n v (k) := Gather.run V (fun n v => FIND e : DNF (Fin n), e.rename v = d)
  · eff_apply Gather.dnf V V Fin (fun _ v => v)
    · eff_apply Gather.variable_pick
    · eff
  eff_obtain e h := k eff_snd eff_snd
  eff_use n
  eff_use v
  eff_use e
  eff_split
  · eff
  · exact h

/-- Find a version using only finitely many variables on the left. -/
theorem can_finite_left :
    Can (ALL (V : Type) [ERep V] (W : Type) [ERep W],
      INPUT d : DNF (V ⊕ W), SOME (n : ℕ) (v : Fin n → V) (e : DNF (Fin n ⊕ W)),
        ensureE (e.rename (Sum.map v id) = d) (getE n ∧ₑ getE v ∧ₑ getE e)) := by
  eff_intro' V W d
  eff_obtain n v (k) := Gather.run V (fun n v =>
    FIND e : DNF (Fin n ⊕ W), e.rename (Sum.map v id) = d)
  · eff_apply Gather.dnf V (V ⊕ W) (fun n => Fin n ⊕ W) (fun _ v => Sum.map v id)
    · eff_apply Gather.variable_sum
    · eff
  eff_obtain e h := k eff_snd eff_snd
  eff_use n
  eff_use v
  eff_use e
  eff_split
  · eff
  · exact h


variable {V : Type}

open Geo Geo.SA MvPolynomial

/-- Express equality of two polynomials by excluding both strict orders. -/
def litEq (p q : MvPolynomial V ℤ) := DNF.conj (lit (p - q) false) (lit (q - p) false)

@[simp] theorem eval_litEq (p q : MvPolynomial V ℤ) (x : V → ℝ) :
    (litEq p q).eval x ↔ p.eval₂ (Int.castRingHom ℝ) x = q.eval₂ (Int.castRingHom ℝ) x := by
  rw [le_antisymm_iff]
  simp [litEq]

@[effect] theorem can_litEq :
    Can (ALL (V : Type) [ERep V], getE (@litEq V)) := by
  unfold litEq
  eff

end DNF
end OAI.NumberTheory.Transcendence.Effective
