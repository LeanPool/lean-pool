/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ActualAchievableFormula
public import LeanPool.C149.C149PhysicalDomainFormula
public import LeanPool.C149.C149GeneralProfileAttainment

/-! The actual C149 global physical profile graph is first-order polynomial.
The maximum is derived from accepted native attainment and supremum bounds.
This theorem supplies the actual graph to a separate genuine QE theorem; it
does not assert that a quantified formula is already semialgebraic. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.ActualOptimumFormula
open C149.RealPolynomialMatrixEncoding C149.PolynomialCoordinates
open C149.GeneralRateProfile C149.GeneralProfileAttainment
open C149.ActualAchievableFormula C149.PhysicalDomainFormula

variable {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Replace the output coordinate while retaining the other public parameters. -/
def replaceOutput (p : Parameters H) (t : ℝ) : Parameters H := {p with output:=t}

/-- Send the output coordinate to a fresh slot and embed every other coordinate on the left. -/
def shiftOutput : Public H → Public H ⊕ Fin 1
  | .output => .inr 0
  | q => .inl q

omit [Fintype H] [DecidableEq H] [Nonempty H] in
private theorem output_assignment (p : Parameters H) (w : Fin 1 → ℝ) :
    Sum.elim p.encode w ∘ shiftOutput=(replaceOutput p (w 0)).encode := by
  funext i
  cases i <;> rfl

/-- Assert that the fresh output is achievable and strictly exceeds the public output. -/
def higherFormula (H : Type) [Fintype H] [DecidableEq H] :
    FirstOrderPolynomialFormula.Formula (Public H ⊕ Fin 1) :=
  .conj ((achievableFormula H).rename shiftOutput)
    (.atom (.lt (MvPolynomial.X (.inl .output)) (MvPolynomial.X (.inr 0))))

/-- Assert that the parameters are valid and the output is achievable with no greater achievable
output. -/
def graphFormula (H : Type) [Fintype H] [DecidableEq H] :
    FirstOrderPolynomialFormula.Formula (Public H) :=
  .conj (domainFormula H) (.conj (achievableFormula H)
    (.neg (.ex 1 (higherFormula H))))

private theorem higherFormula_iff (p : Parameters H)
    (hc : 0 ≤ p.c) (hc1 : p.c < 1) (hab : p.alpha ≤ p.beta) :
    (FirstOrderPolynomialFormula.Formula.ex 1 (higherFormula H)).Holds p.encode ↔
      ∃ t : ℝ, t∈rateValues p.tau p.c p.alpha p.beta p.xi ∧ p.output<t := by
  simp only [FirstOrderPolynomialFormula.Formula.Holds,higherFormula,
    FirstOrderPolynomialFormula.Formula.holds_rename,output_assignment,
    RealPolynomialMatrixEncoding.Formula.Holds,peval,MvPolynomial.eval₂Hom_X',
    Sum.elim_inl,Sum.elim_inr,Parameters.encode]
  constructor
  · rintro ⟨w,hw,hy⟩
    refine ⟨w 0,?_,hy⟩
    exact (achievableFormula_iff (replaceOutput p (w 0)) hc hc1 hab).mp hw
  · rintro ⟨t,ht,hyt⟩
    refine ⟨fun _ => t,?_,hyt⟩
    exact (achievableFormula_iff (replaceOutput p t) hc hc1 hab).mpr ht

/-- Actual attainment and the actual output upper bound identify the profile
with an achievable value for which no greater achievable value exists. -/
theorem profile_eq_iff_maximal (p : Parameters H) (hv : Valid p) :
    p.output=profile p.tau p.c p.alpha p.beta p.xi ↔
      p.output∈rateValues p.tau p.c p.alpha p.beta p.xi ∧
      ¬∃ t, t∈rateValues p.tau p.c p.alpha p.beta p.xi ∧ p.output<t := by
  rcases hv with ⟨htau,ht,hc,hc1,ha,hab,hxi⟩
  have hb := rateValues_bddAbove p.tau p.c p.alpha p.beta p.xi hc.le hc1
    (ha.le.trans hab)
  constructor
  · intro heq
    rw [heq]
    refine ⟨profile_mem_rateValues _ _ _ _ _ htau.posSemidef hc.le hc1 ha.le hab hxi,?_⟩
    rintro ⟨t,ht,hgt⟩
    exact (not_lt_of_ge (le_csSup hb ht)) hgt
  · rintro ⟨hy,hmax⟩
    apply le_antisymm (le_csSup hb hy)
    apply csSup_le ⟨p.output,hy⟩
    intro t ht
    exact le_of_not_gt (fun hlt => hmax ⟨t,ht,hlt⟩)

/-- Exact global physical-domain graph in arbitrary finite positive dimension.
This is a first-order definability result; QE and semialgebraicity are separate
mathematical claims. -/
theorem graphFormula_iff (p : Parameters H) :
    (graphFormula H).Holds p.encode ↔
      Valid p ∧ p.output=profile p.tau p.c p.alpha p.beta p.xi := by
  simp only [graphFormula,FirstOrderPolynomialFormula.Formula.Holds]
  rw [domainFormula_iff]
  constructor
  · rintro ⟨hv,ha,hn⟩
    have hc := hv.2.2.1
    have hc1 := hv.2.2.2.1
    have hab := hv.2.2.2.2.2.1
    refine ⟨hv,(profile_eq_iff_maximal p hv).mpr ⟨?_,?_⟩⟩
    · exact (achievableFormula_iff p hc.le hc1 hab).mp ha
    · exact fun h => hn ((higherFormula_iff p hc.le hc1 hab).mpr h)
  · rintro ⟨hv,hy⟩
    have hc := hv.2.2.1
    have hc1 := hv.2.2.2.1
    have hab := hv.2.2.2.2.2.1
    obtain ⟨ha,hn⟩ := (profile_eq_iff_maximal p hv).mp hy
    exact ⟨hv,(achievableFormula_iff p hc.le hc1 hab).mpr ha,
      fun h => hn ((higherFormula_iff p hc.le hc1 hab).mp h)⟩

/-- All real coordinate assignments are covered, rather than only an
unproved subset declared to represent physical parameters. -/
theorem graphFormula_coordinates_iff (x : Public H → ℝ) :
    (graphFormula H).Holds x ↔
      Valid (decodePublic x) ∧ (decodePublic x).output=
        profile (decodePublic x).tau (decodePublic x).c (decodePublic x).alpha
          (decodePublic x).beta (decodePublic x).xi := by
  simpa only [encode_decode] using graphFormula_iff (decodePublic x)

end C149.ActualOptimumFormula
