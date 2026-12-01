/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FirstOrderPolynomialFormula

/-! Compositional consequences of genuine one-real-coordinate projection.
The argument is an explicit dependency, not an axiom or a definition of
semialgebraicity. A later public join must supply the proved projection theorem. -/

@[expose] public section


noncomputable section

namespace C149.FirstOrderElimination
open C149.FirstOrderPolynomialFormula

/-- The exact generic one-coordinate mathematical input used below. -/
def RationalQFProjection : Prop :=
  ∀ (σ : Type) [Fintype σ] (f : QF.Formula (σ ⊕ Unit)),
    ∃ g : QF.Formula σ, ∀ x : σ → ℝ,
      g.Holds x ↔ ∃ t : ℝ, f.Holds (Sum.elim x (fun _ => t))

/-- Repeated one-real-coordinate projection eliminates an arbitrary finite
block. The remaining coordinates are never specialized. -/
theorem project_fin (hProjection : RationalQFProjection) (n : ℕ)
    {σ : Type} [Finite σ] (f : QF.Formula (σ ⊕ Fin n)) :
    ∃ g : QF.Formula σ, ∀ x : σ → ℝ,
      g.Holds x ↔ ∃ w : Fin n → ℝ, f.Holds (Sum.elim x w) := by
  induction n with
  | zero =>
    refine ⟨QF.rename (Sum.elim id Fin.elim0) f,?_⟩
    intro x
    rw [QF.holds_rename]
    constructor
    · intro h
      refine ⟨Fin.elim0,?_⟩
      convert h using 1
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact Fin.elim0 i
    · rintro ⟨w,hw⟩
      convert hw using 1
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact Fin.elim0 i
  | succ n ih =>
    let := Fintype.ofFinite σ
    let r : σ ⊕ Fin (n+1) → (σ ⊕ Fin n) ⊕ Unit :=
      Sum.elim (fun i => .inl (.inl i))
        (Fin.cases (.inr ()) (fun i => .inl (.inr i)))
    obtain ⟨g,hg⟩ := hProjection (σ ⊕ Fin n) (QF.rename r f)
    obtain ⟨q,hq⟩ := ih g
    refine ⟨q,?_⟩
    intro x
    rw [hq]
    simp only [hg,QF.holds_rename]
    constructor
    · rintro ⟨w,t,ht⟩
      refine ⟨Fin.cases t w,?_⟩
      convert ht using 1
      funext i
      cases i with
      | inl i => rfl
      | inr i => refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    · rintro ⟨w,hw⟩
      refine ⟨fun i => w i.succ,w 0,?_⟩
      convert hw using 1
      funext i
      cases i with
      | inl i => rfl
      | inr i => refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Structural first-order elimination, including nested negations and thus
universal quantifiers represented by `¬∃¬`. -/
theorem eliminate (hProjection : RationalQFProjection) {σ : Type}
    (f : FirstOrderPolynomialFormula.Formula σ) :
    ∀ [Finite σ], ∃ g : QF.Formula σ, ∀ x : σ → ℝ, g.Holds x ↔ f.Holds x := by
  induction f with
  | atom p => intro; exact ⟨p,fun _ => Iff.rfl⟩
  | neg p ih =>
    intro
    obtain ⟨g,hg⟩ := ih
    exact ⟨.neg g,fun x => not_congr (hg x)⟩
  | conj p q ihp ihq =>
    intro
    obtain ⟨g,hg⟩ := ihp
    obtain ⟨h,hh⟩ := ihq
    exact ⟨.conj g h,fun x => and_congr (hg x) (hh x)⟩
  | disj p q ihp ihq =>
    intro
    obtain ⟨g,hg⟩ := ihp
    obtain ⟨h,hh⟩ := ihq
    exact ⟨.disj g h,fun x => or_congr (hg x) (hh x)⟩
  | ex n p ih =>
    intro
    obtain ⟨g,hg⟩ := ih
    obtain ⟨h,hh⟩ := project_fin hProjection n g
    refine ⟨h,fun x => (hh x).trans ?_⟩
    exact exists_congr (fun w => hg (Sum.elim x w))

/-- A genuine first-order rational polynomial definable set is semialgebraic
once the proved generic projection principle is supplied. -/
theorem isRationalSemialgebraic (hProjection : RationalQFProjection)
    {σ : Type} [Finite σ] (f : FirstOrderPolynomialFormula.Formula σ) :
    RealPolynomialMatrixEncoding.IsRationalSemialgebraic {x | f.Holds x} := by
  obtain ⟨g,hg⟩ := eliminate hProjection f
  exact ⟨g,fun x => (hg x).symm⟩

end C149.FirstOrderElimination
