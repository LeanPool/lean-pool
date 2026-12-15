/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RealPolynomialMatrixEncoding
public import Mathlib.Algebra.MvPolynomial.Rename

/-! Genuine first-order polynomial syntax, separate from the quantifier-free
syntax used to define rational semialgebraicity. An `ex n` is the standard
finite abbreviation for n consecutive existential real quantifiers. No
projection-closure or elimination theorem is asserted here. -/

@[expose] public section


noncomputable section

namespace C149.FirstOrderPolynomialFormula
open C149.RealPolynomialMatrixEncoding

namespace QF
/-- Quantifier-free formulas over rational polynomial atoms. -/
abbrev Formula := RealPolynomialMatrixEncoding.Formula

/-- Rename variables in a quantifier-free polynomial formula. -/
def rename {σ τ : Type} (f : σ → τ) : Formula σ → Formula τ
  | .truth => .truth
  | .eq p q => .eq (MvPolynomial.rename f p) (MvPolynomial.rename f q)
  | .le p q => .le (MvPolynomial.rename f p) (MvPolynomial.rename f q)
  | .lt p q => .lt (MvPolynomial.rename f p) (MvPolynomial.rename f q)
  | .neg p => .neg (rename f p)
  | .conj p q => .conj (rename f p) (rename f q)
  | .disj p q => .disj (rename f p) (rename f q)

@[simp] theorem holds_rename {σ τ : Type} (f : σ → τ) (p : Formula σ)
    (x : τ → ℝ) : (rename f p).Holds x ↔ p.Holds (x ∘ f) := by
  induction p <;> simp_all [rename,RealPolynomialMatrixEncoding.Formula.Holds,
    peval,MvPolynomial.eval₂Hom_rename]
end QF

/-- Finite Boolean first-order formulas with rational polynomial atoms.
Finite tuple quantification is an abbreviation for ordinary first-order real
quantification, not a new semialgebraic-set constructor. -/
inductive Formula : Type → Type 1 where
  | atom {σ : Type} : QF.Formula σ → Formula σ
  | neg {σ : Type} : Formula σ → Formula σ
  | conj {σ : Type} : Formula σ → Formula σ → Formula σ
  | disj {σ : Type} : Formula σ → Formula σ → Formula σ
  | ex {σ : Type} (n : ℕ) : Formula (σ ⊕ Fin n) → Formula σ

/-- Interpret a first-order polynomial formula at a real assignment. -/
def Formula.Holds {σ : Type} (x : σ → ℝ) : Formula σ → Prop
  | .atom p => p.Holds x
  | .neg p => ¬p.Holds x
  | .conj p q => p.Holds x ∧ q.Holds x
  | .disj p q => p.Holds x ∨ q.Holds x
  | .ex _ p => ∃ w, p.Holds (Sum.elim x w)

/-- Rename free variables while keeping the coordinates bound by each quantifier. -/
def Formula.rename {σ τ : Type} (f : σ → τ) : Formula σ → Formula τ
  | .atom p => .atom (QF.rename f p)
  | .neg p => .neg (p.rename f)
  | .conj p q => .conj (p.rename f) (q.rename f)
  | .disj p q => .disj (p.rename f) (q.rename f)
  | .ex n p => .ex n (p.rename (Sum.map f id))

@[simp] theorem Formula.holds_rename {σ τ : Type} (f : σ → τ)
    (p : Formula σ) (x : τ → ℝ) :
    (p.rename f).Holds x ↔ p.Holds (x ∘ f) := by
  induction p generalizing τ with
  | atom p => exact QF.holds_rename f p x
  | neg p ih => simp only [rename,Holds,ih]
  | conj p q ihp ihq => simp only [rename,Holds,ihp,ihq]
  | disj p q ihp ihq => simp only [rename,Holds,ihp,ihq]
  | ex n p ih =>
    simp only [rename,Holds,ih]
    apply exists_congr
    intro w
    have he : Sum.elim x w ∘ Sum.map f id=Sum.elim (x ∘ f) w := by
      funext i
      cases i <;> rfl
    rw [he]

/-- A finite type's tuple binder is obtained solely by relabeling its real
coordinates as Fin (card ι). -/
def Formula.existsFinite {σ ι : Type} [Fintype ι]
    (p : Formula (σ ⊕ ι)) : Formula σ :=
  .ex (Fintype.card ι) (p.rename (Sum.map id (Fintype.equivFin ι)))

@[simp] theorem Formula.holds_existsFinite {σ ι : Type} [Fintype ι]
    (p : Formula (σ ⊕ ι)) (x : σ → ℝ) :
    (Formula.existsFinite p).Holds x ↔ ∃ w : ι → ℝ, p.Holds (Sum.elim x w) := by
  simp only [existsFinite,Holds,holds_rename]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w ∘ Fintype.equivFin ι,?_⟩
    convert hw using 1
    funext i
    cases i <;> rfl
  · rintro ⟨w,hw⟩
    refine ⟨w ∘ (Fintype.equivFin ι).symm,?_⟩
    convert hw using 1
    funext i
    cases i <;> simp

/-- Disjunction over a finite list of first-order formulas. -/
def Formula.anyList {σ : Type} : List (Formula σ) → Formula σ
  | [] => .neg (.atom .truth)
  | p::ps => .disj p (anyList ps)

@[simp] theorem Formula.holds_anyList {σ : Type} (x : σ → ℝ)
    (ps : List (Formula σ)) : (Formula.anyList ps).Holds x ↔ ∃ p∈ps, p.Holds x := by
  induction ps with
  | nil => simp [anyList,Holds,RealPolynomialMatrixEncoding.Formula.Holds]
  | cons p ps ih => simp [anyList,Holds,ih]

/-- Disjunction over formulas indexed by a finite type. -/
def Formula.anyFinite {σ ι : Type} [Fintype ι]
    (p : ι → Formula σ) : Formula σ :=
  Formula.anyList ((Finset.univ : Finset ι).toList.map p)

@[simp] theorem Formula.holds_anyFinite {σ ι : Type} [Fintype ι]
    (x : σ → ℝ) (p : ι → Formula σ) :
    (Formula.anyFinite p).Holds x ↔ ∃ i, (p i).Holds x := by
  simp [Formula.anyFinite]

end C149.FirstOrderPolynomialFormula
