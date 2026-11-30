/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FinitePolynomialRateCells

/-! On each finite rate-order chamber the literal native objective is a
rational polynomial in real/imaginary matrix coordinates and auxiliary
inverse-Gram entries, constrained by polynomial equations. -/

@[expose] public section


noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace C149.PolynomialNativeObjective
open C149.RealPolynomialMatrixEncoding C149.PolynomialThresholdMass
open C149.FinitePolynomialRateCells C149.DRE43ThresholdSupport

variable {σ H : Type*} [Fintype H] [DecidableEq H] {n : ℕ}

/-- Restrict a polynomial matrix to the columns indexed by `S`, keeping all rows. -/
def cutPoly (F : PMatrix σ H H) (S : Finset H) : PMatrix σ H S :=
  ⟨F.re.submatrix id Subtype.val, F.im.submatrix id Subtype.val⟩

omit [Fintype H] [DecidableEq H] in
@[simp] theorem eval_cutPoly (x : σ → ℝ) (F : PMatrix σ H H) (S : Finset H) :
    (cutPoly F S).eval x=(F.eval x).submatrix id Subtype.val := rfl

/-- Place the two label families of rate polynomials in the order specified by `e`. -/
def sortedPoly (e : (H ⊕ H) ≃ Fin (n + 1))
    (g0 g1 : H → RealPolynomialMatrixEncoding.Poly σ) :
    Fin (n + 1) → RealPolynomialMatrixEncoding.Poly σ :=
  Sum.elim g0 g1 ∘ e.symm

omit [Fintype H] [DecidableEq H] in
@[simp] theorem eval_sortedPoly (x : σ → ℝ) (e : (H ⊕ H) ≃ Fin (n + 1))
    (g0 g1 : H → RealPolynomialMatrixEncoding.Poly σ) (i : Fin (n + 1)) :
    peval x (sortedPoly e g0 g1 i)=
      (Sum.elim (fun j => peval x (g0 j)) (fun j => peval x (g1 j)) ∘ e.symm) i := by
  unfold sortedPoly
  simp only [Function.comp_apply]
  cases e.symm i <;> rfl

/-- Require the evaluated rate polynomials to be nonincreasing in the finite index. -/
def sortingFormula (rho : Fin (n + 1) → RealPolynomialMatrixEncoding.Poly σ) : Formula σ :=
  Formula.allFinite (fun ij : Fin (n + 1) × Fin (n + 1) =>
    if ij.1 ≤ ij.2 then .le (rho ij.2) (rho ij.1) else .truth)

@[simp] theorem holds_sortingFormula (x : σ → ℝ)
    (rho : Fin (n + 1) → RealPolynomialMatrixEncoding.Poly σ) :
    (sortingFormula rho).Holds x ↔ Antitone (fun i => peval x (rho i)) := by
  simp only [sortingFormula,Formula.holds_allFinite]
  constructor
  · intro h i j hij
    simpa [hij,Formula.Holds] using h (i,j)
  · intro h ⟨i,j⟩
    by_cases hij : i≤j
    · simpa [hij,Formula.Holds] using h hij
    · simp [hij,Formula.Holds]

/-- Take the polynomial real trace of the compressed comparison weight multiplied by `R`. -/
def massPoly {I J : Type*} [Fintype I] [Fintype J]
    (C0 C1 : PMatrix σ H H) (U : PMatrix σ H I) (V : PMatrix σ H J)
    (R : PMatrix σ (I ⊕ J) (I ⊕ J)) : RealPolynomialMatrixEncoding.Poly σ :=
  ((comparisonWeightPoly C0 C1 U V).mul R).traceRe

/-- The subtype of indices in the full finite set of `H`. -/
abbrev FullIndex (H : Type*) [Fintype H] := ↥(Finset.univ : Finset H)

/-- Sum the full comparison mass weighted by the last rate and the prefix masses weighted by
adjacent rate differences. -/
def outputPoly (e : (H ⊕ H) ≃ Fin (n + 1))
    (C0 C1 F0 F1 : PMatrix σ H H)
    (g0 g1 : H → RealPolynomialMatrixEncoding.Poly σ)
    (Rfull : PMatrix σ (FullIndex H ⊕ FullIndex H) (FullIndex H ⊕ FullIndex H))
    (R : (j : Fin n) → PMatrix σ
      (↥(prefixes e j.val).1 ⊕ ↥(prefixes e j.val).2)
      (↥(prefixes e j.val).1 ⊕ ↥(prefixes e j.val).2)) : RealPolynomialMatrixEncoding.Poly σ :=
  sortedPoly e g0 g1 (index n)*
    massPoly C0 C1 (cutPoly F0 Finset.univ) (cutPoly F1 Finset.univ) Rfull+
  ∑ j : Fin n,
    (sortedPoly e g0 g1 (index j.val)-sortedPoly e g0 g1 (index (j.val+1)))*
      massPoly C0 C1 (cutPoly F0 (prefixes e j.val).1)
        (cutPoly F1 (prefixes e j.val).2) (R j)

/-- Require the normalized Gram inverse equations for the full cut and for every proper prefix
cut. -/
def inverseConstraints (e : (H ⊕ H) ≃ Fin (n + 1))
    (c : RealPolynomialMatrixEncoding.Poly σ) (F0 F1 : PMatrix σ H H)
    (Rfull : PMatrix σ (FullIndex H ⊕ FullIndex H) (FullIndex H ⊕ FullIndex H))
    (R : (j : Fin n) → PMatrix σ
      (↥(prefixes e j.val).1 ⊕ ↥(prefixes e j.val).2)
      (↥(prefixes e j.val).1 ⊕ ↥(prefixes e j.val).2)) : Formula σ :=
  .conj (inverseEquation c (cutPoly F0 Finset.univ) (cutPoly F1 Finset.univ) Rfull)
    (Formula.allFinite (fun j : Fin n => inverseEquation c
      (cutPoly F0 (prefixes e j.val).1) (cutPoly F1 (prefixes e j.val).2) (R j)))

/-- Exact polynomial/native join for every fixed combined ordering. All
inverse-Gram assumptions below are explicit finite polynomial constraints,
whose equivalence to actual matrix inverses has already been proved. -/
theorem eval_outputPoly_eq_native
    (x : σ → ℝ) (e : (H ⊕ H) ≃ Fin (n + 1))
    (c : RealPolynomialMatrixEncoding.Poly σ) (C0 C1 F0 F1 : PMatrix σ H H)
    (g0 g1 : H → RealPolynomialMatrixEncoding.Poly σ)
    (Rfull : PMatrix σ (FullIndex H ⊕ FullIndex H) (FullIndex H ⊕ FullIndex H))
    (R : (j : Fin n) → PMatrix σ
      (↥(prefixes e j.val).1 ⊕ ↥(prefixes e j.val).2)
      (↥(prefixes e j.val).1 ⊕ ↥(prefixes e j.val).2))
    (U0 U1 : Matrix.unitaryGroup H ℂ)
    (hU0 : F0.eval x = (U0 : Matrix H H ℂ)) (hU1 : F1.eval x = (U1 : Matrix H H ℂ))
    (beta : ℝ) (hc : 0 ≤ peval x c) (hc1 : peval x c < 1)
    (hlo0 : ∀ i, 0 ≤ peval x (g0 i)) (hlo1 : ∀ i, 0 ≤ peval x (g1 i))
    (hhi0 : ∀ i, peval x (g0 i) ≤ beta) (hhi1 : ∀ i, peval x (g1 i) ≤ beta)
    (hsort : (sortingFormula (sortedPoly e g0 g1)).Holds x)
    (hinv : (inverseConstraints e c F0 F1 Rfull R).Holds x) :
    peval x (outputPoly e C0 C1 F0 F1 g0 g1 Rfull R)=
      physicalRateOutput (C0.eval x) (C1.eval x) (peval x c) beta U0 U1
        (fun i => peval x (g0 i)) (fun i => peval x (g1 i)) := by
  have hcut0 (S : Finset H) : (cutPoly F0 S).eval x=cutFrame U0 S := by
    rw [eval_cutPoly,hU0]
    rfl
  have hcut1 (S : Finset H) : (cutPoly F1 S).eval x=cutFrame U1 S := by
    rw [eval_cutPoly,hU1]
    rfl
  have hs : Antitone (Sum.elim (fun i => peval x (g0 i))
      (fun i => peval x (g1 i)) ∘ e.symm) := by
    simpa only [holds_sortingFormula,eval_sortedPoly] using hsort
  rcases (show (inverseEquation c (cutPoly F0 Finset.univ)
      (cutPoly F1 Finset.univ) Rfull).Holds x ∧
      ∀ j : Fin n, (inverseEquation c (cutPoly F0 (prefixes e j.val).1)
        (cutPoly F1 (prefixes e j.val).2) (R j)).Holds x by
    simpa only [inverseConstraints,Formula.Holds,Formula.holds_allFinite] using hinv)
      with ⟨hfull,hprefix⟩
  have hmfull := polynomial_trace_eq_comparisonMass x c C0 C1
    (cutPoly F0 Finset.univ) (cutPoly F1 Finset.univ) Rfull hc hc1
    (by rw [hcut0]; exact cutFrame_isometry U0 _)
    (by rw [hcut1]; exact cutFrame_isometry U1 _) hfull
  have hmprefix (j : Fin n) := polynomial_trace_eq_comparisonMass x c C0 C1
    (cutPoly F0 (prefixes e j.val).1) (cutPoly F1 (prefixes e j.val).2) (R j) hc hc1
    (by rw [hcut0]; exact cutFrame_isometry U0 _)
    (by rw [hcut1]; exact cutFrame_isometry U1 _) (hprefix j)
  rw [physicalRateOutput_eq_finite_sum e (C0.eval x) (C1.eval x)
    (peval x c) beta hc hc1 U0 U1 _ _ hs hlo0 hlo1 hhi0 hhi1,Finset.sum_range]
  simp only [outputPoly,map_add,map_sum,map_mul,map_sub,eval_sortedPoly]
  rw [show peval x (massPoly C0 C1 (cutPoly F0 Finset.univ)
      (cutPoly F1 Finset.univ) Rfull)=
      comparisonMass (C0.eval x) (C1.eval x) (peval x c)
        (cutFrame U0 Finset.univ) (cutFrame U1 Finset.univ) by
    simpa only [massPoly,hcut0,hcut1] using hmfull]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simpa only [massPoly,hcut0,hcut1] using hmprefix j

end C149.PolynomialNativeObjective
