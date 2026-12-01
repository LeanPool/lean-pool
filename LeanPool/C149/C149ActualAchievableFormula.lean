/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialCoordinates
public import LeanPool.C149.C149DRE41SortedOutputLog

/-! A genuine finite first-order formula for the literal achievable native
output set, in arbitrary finite positive helper dimension. All combined rate
permutations are included. Real witnesses reconstruct actual complex unitary
frames, PSD factors and the normalized inverse-Gram matrices. -/

@[expose] public section


noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace C149.ActualAchievableFormula
open C149.RealPolynomialMatrixEncoding C149.PolynomialCoordinates
open C149.PolynomialFeasibility C149.PolynomialThresholdMass
open C149.PolynomialNativeObjective C149.FinitePolynomialRateCells
open C149.GeneralRateProfile C149.DRE43ThresholdSupport
open C149.DRE41.SortedOutputLog

variable {H : Type} [Fintype H] [DecidableEq H] {n : ℕ}

/-- The variable assignment combining encoded public parameters and witnesses on their disjoint
index sets. -/
abbrev assignment (p : Parameters H) {e : (H ⊕ H) ≃ Fin (n + 1)}
    (w : WitnessData e) := Sum.elim p.encode w.encode

/-- The polynomial feasibility formula for the comparison block, both spectral frames with their
Gram witnesses, and the crossed caps and input budget. -/
def feasibleBody (e : (H ⊕ H) ≃ Fin (n + 1)) :
    RealPolynomialMatrixEncoding.Formula (Public H ⊕ Witness H e) :=
  feasibleFormula (tauPoly e) (matrixPoly e .comparison)
    (matrixPoly e .frame0) (matrixPoly e .frame1)
    (matrixPoly e .gram0) (matrixPoly e .gram1)
    (PolynomialCoordinates.ratePoly e false) (PolynomialCoordinates.ratePoly e true)
    (controlPoly e .alpha) (controlPoly e .beta) (controlPoly e .xi)

/-- The polynomial native objective for the prescribed combined rate order, using the comparison
block and its complement together with full and prefix inverse Gram witnesses. -/
def nativePoly (e : (H ⊕ H) ≃ Fin (n + 1)) :
    RealPolynomialMatrixEncoding.Poly (Public H ⊕ Witness H e) :=
  outputPoly e (matrixPoly e .comparison) ((tauPoly e).sub (matrixPoly e .comparison))
    (matrixPoly e .frame0) (matrixPoly e .frame1)
    (PolynomialCoordinates.ratePoly e false) (PolynomialCoordinates.ratePoly e true)
    (fullInversePoly e) (prefixInversePoly e)

/-- The conjunction of the inverse Gram equations for the full frames and every prefix cut in the
prescribed rate order. -/
def inverseBody (e : (H ⊕ H) ≃ Fin (n + 1)) :
    RealPolynomialMatrixEncoding.Formula (Public H ⊕ Witness H e) :=
  inverseConstraints e (controlPoly e .c) (matrixPoly e .frame0) (matrixPoly e .frame1)
    (fullInversePoly e) (prefixInversePoly e)

/-- The polynomial condition that the two rate lists combined in the prescribed order are sorted. -/
def orderBody (e : (H ⊕ H) ≃ Fin (n + 1)) :
    RealPolynomialMatrixEncoding.Formula (Public H ⊕ Witness H e) :=
  sortingFormula (sortedPoly e (PolynomialCoordinates.ratePoly e false)
    (PolynomialCoordinates.ratePoly e true))

/-- Every atom is rational polynomial. The branch has no analytic operation,
matrix inverse, PSD predicate, hidden unitary type or assumed native graph. -/
def branchBody (e : (H ⊕ H) ≃ Fin (n + 1)) :
    RealPolynomialMatrixEncoding.Formula (Public H ⊕ Witness H e) :=
  .conj (feasibleBody e) (.conj (orderBody e)
    (.conj (inverseBody e) (.eq (controlPoly e .output) (nativePoly e))))

private theorem feasible_unitaries (e : (H ⊕ H) ≃ Fin (n + 1))
    (x : Public H ⊕ Witness H e → ℝ) (h : (feasibleBody e).Holds x) :
    (unitaryFormula (matrixPoly e .frame0)).Holds x ∧
      (unitaryFormula (matrixPoly e .frame1)).Holds x := by
  have ha := (RealPolynomialMatrixEncoding.Formula.holds_allList x _).mp h
  constructor
  · exact ha _ (by simp)
  · exact ha _ (by simp)

/-- The two polynomial unitary equations reconstruct the actual full complex
unitary-group element, with exactly the supplied real/imaginary entries. -/
theorem unitary_reconstruction {σ : Type} (x : σ → ℝ) (F : PMatrix σ H H)
    (h : (unitaryFormula F).Holds x) :
    ∃ U : Matrix.unitaryGroup H ℂ, F.eval x=(U : Matrix H H ℂ) := by
  refine ⟨⟨F.eval x,?_⟩,rfl⟩
  rw [Unitary.mem_iff]
  simpa only [star_eq_conjTranspose] using (holds_unitaryFormula x F).mp h

private theorem feasibleBody_iff (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e) (U0 U1 : Matrix.unitaryGroup H ℂ)
    (h0 : w.matrix .frame0 = (U0 : Matrix H H ℂ))
    (h1 : w.matrix .frame1 = (U1 : Matrix H H ℂ)) :
    (feasibleBody e).Holds (assignment p w) ↔
      Feasible p.tau p.alpha p.beta p.xi (w.matrix .comparison) U0 U1
        (w.rate false) (w.rate true) ∧
      w.matrix .comparison=w.matrix .gram0*(w.matrix .gram0)ᴴ ∧
      p.tau-w.matrix .comparison=w.matrix .gram1*(w.matrix .gram1)ᴴ := by
  have hh := holds_feasibleFormula_iff (assignment p w)
    (tauPoly e) (matrixPoly e .comparison) (matrixPoly e .frame0) (matrixPoly e .frame1)
    (matrixPoly e .gram0) (matrixPoly e .gram1)
    (PolynomialCoordinates.ratePoly e false) (PolynomialCoordinates.ratePoly e true)
    (controlPoly e .alpha) (controlPoly e .beta) (controlPoly e .xi) U0 U1
    (by simpa using h0) (by simpa using h1)
  simpa only [feasibleBody,assignment,eval_tauPoly,eval_matrixPoly,eval_controlPoly,
    PolynomialCoordinates.eval_ratePoly,Parameters.encode] using hh

omit [DecidableEq H] in
private theorem orderBody_iff (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e) :
    (orderBody e).Holds (assignment p w) ↔
      Antitone (Sum.elim (w.rate false) (w.rate true) ∘ e.symm) := by
  simp only [orderBody, holds_sortingFormula, eval_sortedPoly, assignment,
    PolynomialCoordinates.eval_ratePoly]

private theorem nativePoly_eq (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e) (U0 U1 : Matrix.unitaryGroup H ℂ)
    (h0 : w.matrix .frame0 = (U0 : Matrix H H ℂ))
    (h1 : w.matrix .frame1 = (U1 : Matrix H H ℂ))
    (hc : 0 ≤ p.c) (hc1 : p.c < 1) (hab : p.alpha ≤ p.beta)
    (hF : Feasible p.tau p.alpha p.beta p.xi (w.matrix .comparison) U0 U1
      (w.rate false) (w.rate true))
    (hs : (orderBody e).Holds (assignment p w))
    (hi : (inverseBody e).Holds (assignment p w)) :
    peval (assignment p w) (nativePoly e)=
      physicalRateOutput (w.matrix .comparison) (p.tau-w.matrix .comparison)
        p.c p.beta U0 U1 (w.rate false) (w.rate true) := by
  have hh := eval_outputPoly_eq_native (assignment p w) e (controlPoly e .c)
    (matrixPoly e .comparison) ((tauPoly e).sub (matrixPoly e .comparison))
    (matrixPoly e .frame0) (matrixPoly e .frame1)
    (PolynomialCoordinates.ratePoly e false) (PolynomialCoordinates.ratePoly e true)
    (fullInversePoly e) (prefixInversePoly e) U0 U1
    (by simpa using h0) (by simpa using h1) p.beta
    (by simpa [assignment,Parameters.encode] using hc)
    (by simpa [assignment,Parameters.encode] using hc1)
    (by simpa [assignment] using hF.gamma0_nonneg)
    (by simpa [assignment] using hF.gamma1_nonneg)
    (by simpa [assignment] using hF.gamma0_cap)
    (by simpa [assignment] using fun i => (hF.gamma1_cap i).trans hab) hs hi
  simpa only [nativePoly,assignment,eval_matrixPoly,PMatrix.eval_sub,eval_tauPoly,
    eval_controlPoly,Parameters.encode,PolynomialCoordinates.eval_ratePoly] using hh

/-- A satisfying polynomial branch produces an actual feasible tuple and
its literal native physical output. -/
theorem branch_implies_actual (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e)
    (hc : 0 ≤ p.c) (hc1 : p.c < 1) (hab : p.alpha ≤ p.beta)
    (hb : (branchBody e).Holds (assignment p w)) :
    p.output∈rateValues p.tau p.c p.alpha p.beta p.xi := by
  rcases hb with ⟨hf,hs,hi,hy⟩
  obtain ⟨hu0,hu1⟩ := feasible_unitaries e (assignment p w) hf
  obtain ⟨U0,h0⟩ := unitary_reconstruction _ _ hu0
  obtain ⟨U1,h1⟩ := unitary_reconstruction _ _ hu1
  have h0' : w.matrix .frame0=(U0 : Matrix H H ℂ) := by simpa [assignment] using h0
  have h1' : w.matrix .frame1=(U1 : Matrix H H ℂ) := by simpa [assignment] using h1
  have hF := ((feasibleBody_iff e p w U0 U1 h0' h1').mp hf).1
  refine ⟨w.matrix .comparison,U0,U1,w.rate false,w.rate true,hF,?_⟩
  have hy' : p.output=peval (assignment p w) (nativePoly e) := by
    simpa only [RealPolynomialMatrixEncoding.Formula.Holds, assignment, eval_controlPoly,
      Parameters.encode] using hy
  exact hy'.trans (nativePoly_eq e p w U0 U1 h0' h1' hc hc1 hab hF hs hi)

/-- Explicit actual inverse matrices, including every empty or repeated-rate
cut. These are constructed witnesses, not assumptions of a desired graph. -/
def actualWitness (e : (H ⊕ H) ≃ Fin (n + 1)) (p : Parameters H)
    (C0 L0 L1 : Matrix H H ℂ) (U0 U1 : Matrix.unitaryGroup H ℂ)
    (g0 g1 : H → ℝ) : WitnessData e where
  matrix := fun s => match s with
    | .comparison => C0 | .frame0 => U0 | .frame1 => U1 | .gram0 => L0 | .gram1 => L1
  rate := fun b => if b then g1 else g0
  fullInverse := (C149.DRE43GramCompression.gram p.c
    ((cutFrame U0 Finset.univ)ᴴ*cutFrame U1 Finset.univ))⁻¹
  prefixInverse := fun j => (C149.DRE43GramCompression.gram p.c
    ((cutFrame U0 (prefixes e j.val).1)ᴴ*cutFrame U1 (prefixes e j.val).2))⁻¹

private theorem actualWitness_inverse (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (C0 L0 L1 : Matrix H H ℂ)
    (U0 U1 : Matrix.unitaryGroup H ℂ) (g0 g1 : H → ℝ)
    (hc : 0 ≤ p.c) (hc1 : p.c < 1) :
    (inverseBody e).Holds (assignment p (actualWitness e p C0 L0 L1 U0 U1 g0 g1)) := by
  let w := actualWitness e p C0 L0 L1 U0 U1 g0 g1
  have hcut0 (S : Finset H) :
      (cutPoly (matrixPoly e .frame0) S).eval (assignment p w)=cutFrame U0 S := by
    simp only [eval_cutPoly,assignment,eval_matrixPoly,w,actualWitness]
    rfl
  have hcut1 (S : Finset H) :
      (cutPoly (matrixPoly e .frame1) S).eval (assignment p w)=cutFrame U1 S := by
    simp only [eval_cutPoly,assignment,eval_matrixPoly,w,actualWitness]
    rfl
  have hci : peval (assignment p w) (controlPoly e .c)=p.c := by
    simp [assignment,Parameters.encode]
  change (inverseConstraints e (controlPoly e .c) (matrixPoly e .frame0)
    (matrixPoly e .frame1) (fullInversePoly e) (prefixInversePoly e)).Holds _
  simp only [inverseConstraints,RealPolynomialMatrixEncoding.Formula.Holds,
    RealPolynomialMatrixEncoding.Formula.holds_allFinite]
  constructor
  · apply (holds_inverseEquation_iff (assignment p w) _ _ _ _
      (by simpa only [hci] using hc) (by simpa only [hci] using hc1)
      (by rw [hcut0]; exact cutFrame_isometry U0 _)
      (by rw [hcut1]; exact cutFrame_isometry U1 _)).mpr
    rw [hci,hcut0,hcut1]
    simp only [assignment,eval_fullInversePoly,w,actualWitness]
  · intro j
    apply (holds_inverseEquation_iff (assignment p w) _ _ _ _
      (by simpa only [hci] using hc) (by simpa only [hci] using hc1)
      (by rw [hcut0]; exact cutFrame_isometry U0 _)
      (by rw [hcut1]; exact cutFrame_isometry U1 _)).mpr
    rw [hci,hcut0,hcut1]
    simp only [assignment,eval_prefixInversePoly,w,actualWitness]

/-- Every actual feasible tuple has real coordinates satisfying its sorted
polynomial branch. Existence of the PSD and inverse witnesses is proved. -/
theorem actual_implies_branch (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (C0 : Matrix H H ℂ) (U0 U1 : Matrix.unitaryGroup H ℂ)
    (g0 g1 : H → ℝ) (hc : 0 ≤ p.c) (hc1 : p.c < 1) (hab : p.alpha ≤ p.beta)
    (hF : Feasible p.tau p.alpha p.beta p.xi C0 U0 U1 g0 g1)
    (hy : p.output = physicalRateOutput C0 (p.tau - C0) p.c p.beta U0 U1 g0 g1)
    (hsort : Antitone (Sum.elim g0 g1 ∘ e.symm)) :
    ∃ w : WitnessData e, (branchBody e).Holds (assignment p w) := by
  obtain ⟨L0,hL0⟩ := (posSemidef_iff_exists_gram C0).mp hF.c0_pos
  obtain ⟨L1,hL1⟩ := (posSemidef_iff_exists_gram (p.tau-C0)).mp hF.c1_pos
  let w := actualWitness e p C0 L0 L1 U0 U1 g0 g1
  have h0 : w.matrix .frame0=(U0 : Matrix H H ℂ) := rfl
  have h1 : w.matrix .frame1=(U1 : Matrix H H ℂ) := rfl
  have hF' : Feasible p.tau p.alpha p.beta p.xi (w.matrix .comparison)
      U0 U1 (w.rate false) (w.rate true) := hF
  have hf : (feasibleBody e).Holds (assignment p w) :=
    (feasibleBody_iff e p w U0 U1 h0 h1).mpr ⟨hF',hL0,hL1⟩
  have hs : (orderBody e).Holds (assignment p w) :=
    (orderBody_iff e p w).mpr hsort
  have hi : (inverseBody e).Holds (assignment p w) :=
    actualWitness_inverse e p C0 L0 L1 U0 U1 g0 g1 hc hc1
  refine ⟨w,hf,hs,hi,?_⟩
  change peval (assignment p w) (controlPoly e .output)=_
  rw [show peval (assignment p w) (controlPoly e .output)=p.output by
    simp [assignment,Parameters.encode]]
  exact hy.trans (nativePoly_eq e p w U0 U1 h0 h1 hc hc1 hab hF' hs hi).symm

/-- The number of adjacent-rate intervals in a nonempty combined rate list. -/
abbrev layers (H : Type) [Fintype H] := Fintype.card (H ⊕ H) - 1

/-- A placement of the two label families in a single indexed rate list. -/
abbrev Ordering (H : Type) [Fintype H] := (H ⊕ H) ≃ Fin (layers H + 1)

/-- Finite disjunction over all orderings, each containing only finitely many
ordinary existential real witnesses. -/
def achievableFormula (H : Type) [Fintype H] [DecidableEq H] :
    FirstOrderPolynomialFormula.Formula (Public H) :=
  FirstOrderPolynomialFormula.Formula.anyFinite (fun e : Ordering H =>
    FirstOrderPolynomialFormula.Formula.existsFinite (.atom (branchBody e)))

/-- Bidirectional actual achievable-output graph, with no missing coordinate,
PSD, inverse, ordering, tie or zero-rate direction. -/
theorem achievableFormula_iff [Nonempty H] (p : Parameters H)
    (hc : 0 ≤ p.c) (hc1 : p.c < 1) (hab : p.alpha ≤ p.beta) :
    (achievableFormula H).Holds p.encode ↔
      p.output∈rateValues p.tau p.c p.alpha p.beta p.xi := by
  simp only [achievableFormula,FirstOrderPolynomialFormula.Formula.holds_anyFinite,
    FirstOrderPolynomialFormula.Formula.holds_existsFinite,
    FirstOrderPolynomialFormula.Formula.Holds]
  constructor
  · rintro ⟨e,w,hw⟩
    have hw' : (branchBody e).Holds (assignment p (decodeWitness w)) := by
      simpa only [assignment,witness_encode_decode] using hw
    exact branch_implies_actual e p _ hc hc1 hab hw'
  · rintro ⟨C0,U0,U1,g0,g1,hF,hy⟩
    let e0 := fullCoordinateEquiv (H:=H)
    let e := sortedIndexEquiv e0 (Sum.elim g0 g1)
    have hs : Antitone (Sum.elim g0 g1 ∘ e.symm) := sortedRates_antitone e0 _
    obtain ⟨w,hw⟩ := actual_implies_branch e p C0 U0 U1 g0 g1 hc hc1 hab hF hy hs
    exact ⟨e,w.encode,hw⟩

end C149.ActualAchievableFormula
