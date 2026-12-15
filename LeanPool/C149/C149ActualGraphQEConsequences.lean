/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FirstOrderElimination
public import LeanPool.C149.C149ActualOptimumFormula
public import LeanPool.C149.C149PolynomialScalarSpecialization
public import Mathlib.FieldTheory.AlgebraicClosure

/-! Actual C149 graph and value consequences, with the generic projection
principle shown explicitly as a dependency. The final unconditional public
exports must instantiate this principle with a mathematical proof. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.ActualGraphQEConsequences
open C149.FirstOrderPolynomialFormula C149.FirstOrderElimination
open C149.PolynomialCoordinates C149.PhysicalDomainFormula
open C149.ActualOptimumFormula C149.PolynomialScalarSpecialization

variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The literal global source-domain optimum graph, on every real public
assignment. No projection constructor appears in semialgebraicity. -/
theorem graph_isRationalSemialgebraic (hProjection : RationalQFProjection) :
    RealPolynomialMatrixEncoding.IsRationalSemialgebraic
      {x : Public H → ℝ | Valid (decodePublic x) ∧
        (decodePublic x).output=GeneralRateProfile.profile (decodePublic x).tau
          (decodePublic x).c (decodePublic x).alpha (decodePublic x).beta
          (decodePublic x).xi} := by
  obtain ⟨g,hg⟩ := eliminate hProjection (graphFormula H)
  exact ⟨g,fun x => (graphFormula_coordinates_iff x).symm.trans (hg x).symm⟩

/-- All public coordinates except the output are controls. -/
abbrev Controls (H : Type) := {i : Public H // i≠.output}

/-- Output is the unique scalar variable; every other public coordinate is
retained as a freely varying control. -/
def splitPublic : Public H → Controls H ⊕ Unit :=
  fun i => if h : i=.output then .inr () else .inl ⟨i,h⟩

omit [Fintype H] [Nonempty H] in
theorem section_environment {K : Type} [Field K] [Algebra K ℝ]
    (p : Parameters H) (a : Controls H → K)
    (ha : ∀ i, algebraMap K ℝ (a i) = p.encode i.val) (y : ℝ) :
    environment a y ∘ splitPublic=(replaceOutput p y).encode := by
  funext i
  cases i with
  | entry b i j =>
    simpa only [Function.comp_apply,splitPublic,Public.entry.injEq,reduceCtorEq,
      ↓reduceDIte,environment,Sum.elim_inl,replaceOutput,Parameters.encode] using
      ha ⟨.entry b i j,by simp⟩
  | c =>
    simpa only [Function.comp_apply,splitPublic,reduceCtorEq,↓reduceDIte,
      environment,Sum.elim_inl,replaceOutput,Parameters.encode] using ha ⟨.c,by simp⟩
  | alpha =>
    simpa only [Function.comp_apply,splitPublic,reduceCtorEq,↓reduceDIte,
      environment,Sum.elim_inl,replaceOutput,Parameters.encode] using ha ⟨.alpha,by simp⟩
  | beta =>
    simpa only [Function.comp_apply,splitPublic,reduceCtorEq,↓reduceDIte,
      environment,Sum.elim_inl,replaceOutput,Parameters.encode] using ha ⟨.beta,by simp⟩
  | xi =>
    simpa only [Function.comp_apply,splitPublic,reduceCtorEq,↓reduceDIte,
      environment,Sum.elim_inl,replaceOutput,Parameters.encode] using ha ⟨.xi,by simp⟩
  | output => rfl

/-- Algebraic controls in any algebraic coefficient field imply algebraic
actual optimum. Existence and uniqueness come from the actual graph theorem;
there is no assumed physical witness and no algebraicity premise on output. -/
theorem profile_isAlgebraic_of_coefficient_field (hProjection : RationalQFProjection)
    {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℝ]
    [IsScalarTower ℚ K ℝ] [Algebra.IsAlgebraic ℚ K]
    (p : Parameters H) (hv : Valid p) (a : Controls H → K)
    (ha : ∀ i, algebraMap K ℝ (a i) = p.encode i.val) :
    IsAlgebraic ℚ (GeneralRateProfile.profile p.tau p.c p.alpha p.beta p.xi) := by
  obtain ⟨g,hg⟩ := eliminate hProjection (graphFormula H)
  let f := QF.rename splitPublic g
  let v := GeneralRateProfile.profile p.tau p.c p.alpha p.beta p.xi
  have hs (y : ℝ) : f.Holds (environment a y) ↔ Valid p ∧ y=v := by
    dsimp only [f]
    rw [QF.holds_rename,section_environment p a ha y,hg,
      graphFormula_iff]
    rfl
  apply algebraic_value_of_unique_polynomial_section a f v
  · exact (hs v).mpr ⟨hv,rfl⟩
  · intro y hy
    exact ((hs y).mp hy).2

/-- Source-faithful algebraic-data conclusion for an arbitrary finite helper.
Only helper entries and the four controls are assumed algebraic. -/
theorem profile_isAlgebraic (hProjection : RationalQFProjection)
    (p : Parameters H) (hv : Valid p)
    (htau_re : ∀ i j, IsAlgebraic ℚ (p.tau i j).re)
    (htau_im : ∀ i j, IsAlgebraic ℚ (p.tau i j).im)
    (hc : IsAlgebraic ℚ p.c) (ha : IsAlgebraic ℚ p.alpha)
    (hb : IsAlgebraic ℚ p.beta) (hxi : IsAlgebraic ℚ p.xi) :
    IsAlgebraic ℚ (GeneralRateProfile.profile p.tau p.c p.alpha p.beta p.xi) := by
  have hcontrol : ∀ i : Controls H, IsAlgebraic ℚ (p.encode i.val) := by
    rintro ⟨i,hi⟩
    cases i with
    | entry b i j => cases b <;> simp [Parameters.encode,part,htau_re,htau_im]
    | c => exact hc
    | alpha => exact ha
    | beta => exact hb
    | xi => exact hxi
    | output => exact False.elim (hi rfl)
  let a : Controls H → algebraicClosure ℚ ℝ :=
    fun i => ⟨p.encode i.val,mem_algebraicClosure_iff.mpr (hcontrol i)⟩
  exact profile_isAlgebraic_of_coefficient_field hProjection p hv a (fun _ => rfl)

end C149.ActualGraphQEConsequences
