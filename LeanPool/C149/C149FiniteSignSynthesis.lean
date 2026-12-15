/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RealPolynomialMatrixEncoding
public import Mathlib.Basic.Sign.Defs

/-! Finite coefficient-sign invariance yields an actual quantifier-free rational
polynomial formula. The construction uses a finite classical choice of accepted
sign patterns; it introduces neither quantifier nor projection syntax into the
quantifier-free language. The separate CH development must supply the finite
invariance theorem before this module can prove any projection closure. -/

@[expose] public section



noncomputable section

namespace C149.FiniteSignSynthesis

open C149.RealPolynomialMatrixEncoding

/-- Rational polynomials in the real parameters. -/
abbrev QPoly (σ : Type*) := C149.RealPolynomialMatrixEncoding.Poly σ

/-- Encode the specified sign of one polynomial. -/
def signAtom {σ : Type*} (p : QPoly σ) : SignType → Formula σ
  | .zero => .eq p 0
  | .neg => .lt p 0
  | .pos => .lt 0 p

@[simp] theorem holds_signAtom {σ : Type*} (p : QPoly σ) (s : SignType)
    (x : σ → ℝ) :
    (signAtom p s).Holds x ↔ SignType.sign (peval x p) = s := by
  cases s <;> simp [signAtom, Formula.Holds, sign_eq_zero_iff,
    sign_eq_neg_one_iff, sign_eq_one_iff]

/-- Encode a simultaneous assignment of signs to all polynomials in a finite family. -/
def patternFormula {σ ι : Type*} [Fintype ι]
    (p : ι → QPoly σ) (s : ι → SignType) : Formula σ :=
  Formula.allFinite (fun i => signAtom (p i) (s i))

@[simp] theorem holds_patternFormula {σ ι : Type*} [Fintype ι]
    (p : ι → QPoly σ) (s : ι → SignType) (x : σ → ℝ) :
    (patternFormula p s).Holds x ↔
      ∀ i, SignType.sign (peval x (p i)) = s i := by
  simp [patternFormula]

/-- Disjoin the formulas in a list. -/
def anyList {σ : Type*} : List (Formula σ) → Formula σ
  | [] => .neg .truth
  | f :: fs => .disj f (anyList fs)

@[simp] theorem holds_anyList {σ : Type*} (fs : List (Formula σ))
    (x : σ → ℝ) : (anyList fs).Holds x ↔ ∃ f ∈ fs, f.Holds x := by
  induction fs with
  | nil => simp [anyList, Formula.Holds]
  | cons f fs ih => simp [anyList, Formula.Holds, ih]

/-- Sign patterns realized by at least one assignment satisfying the predicate. -/
def selectedPatterns {σ ι : Type*} [Fintype ι]
    (p : ι → QPoly σ) (S : (σ → ℝ) → Prop) : Finset (ι → SignType) := by
  classical
  exact Finset.univ.filter (fun s =>
    ∃ x : σ → ℝ, (∀ i, SignType.sign (peval x (p i)) = s i) ∧ S x)

/-- Disjoin the formulas for all sign patterns admitted by the predicate. -/
def formulaOfPatterns {σ ι : Type*} [Fintype ι]
    (p : ι → QPoly σ) (S : (σ → ℝ) → Prop) : Formula σ := by
  classical
  exact anyList ((selectedPatterns p S).toList.map (patternFormula p))

@[simp] theorem holds_formulaOfPatterns {σ ι : Type*} [Fintype ι]
    (p : ι → QPoly σ) (S : (σ → ℝ) → Prop) (x : σ → ℝ) :
    (formulaOfPatterns p S).Holds x ↔
      ∃ s ∈ selectedPatterns p S,
        ∀ i, SignType.sign (peval x (p i)) = s i := by
  classical
  simp [formulaOfPatterns]

/-- Any property of real parameter assignments invariant under finitely many
polynomial signs has a genuine finite Boolean polynomial description. -/
theorem holds_formulaOfPatterns_iff {σ ι : Type*} [Fintype ι]
    (p : ι → QPoly σ) (S : (σ → ℝ) → Prop)
    (hS : ∀ x y : σ → ℝ,
      (∀ i, SignType.sign (peval x (p i)) = SignType.sign (peval y (p i))) →
        (S x ↔ S y)) (x : σ → ℝ) :
    (formulaOfPatterns p S).Holds x ↔ S x := by
  classical
  rw [holds_formulaOfPatterns]
  constructor
  · rintro ⟨s, hs, hx⟩
    rcases (Finset.mem_filter.mp hs).2 with ⟨y, hy, hyS⟩
    exact (hS y x (fun i => (hy i).trans (hx i).symm)).mp hyS
  · intro hxS
    let s : ι → SignType := fun i => SignType.sign (peval x (p i))
    refine ⟨s, ?_, fun _ => rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, x, fun _ => rfl, hxS⟩

theorem exists_formula_of_finite_sign_invariance {σ ι : Type*} [Finite ι]
    (p : ι → QPoly σ) (S : (σ → ℝ) → Prop)
    (hS : ∀ x y : σ → ℝ,
      (∀ i, SignType.sign (peval x (p i)) = SignType.sign (peval y (p i))) →
        (S x ↔ S y)) :
    ∃ g : Formula σ, ∀ x, g.Holds x ↔ S x := by
  let := Fintype.ofFinite ι
  exact ⟨formulaOfPatterns p S, holds_formulaOfPatterns_iff p S hS⟩

theorem isRationalSemialgebraic_of_finite_sign_invariance
    {σ ι : Type*} [Finite ι] (p : ι → QPoly σ) (S : Set (σ → ℝ))
    (hS : ∀ x y : σ → ℝ,
      (∀ i, SignType.sign (peval x (p i)) = SignType.sign (peval y (p i))) →
        (x ∈ S ↔ y ∈ S)) :
    IsRationalSemialgebraic S := by
  let := Fintype.ofFinite ι
  exact ⟨formulaOfPatterns p (fun x => x ∈ S),
    fun x => (holds_formulaOfPatterns_iff p (fun x => x ∈ S) hS x).symm⟩


end C149.FiniteSignSynthesis
