/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149RealPolynomialMatrixEncoding

/-! Exact finite polynomial body of the literal compatible-rate feasibility
relation. The only auxiliary PSD data are square Gram factors. This is an
encoding checkpoint; elimination of those real witnesses is not asserted. -/

@[expose] public section


noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace C149.PolynomialFeasibility
open C149.RealPolynomialMatrixEncoding
open C149.GeneralRateProfile C149.DRE43ThresholdSupport

variable {σ H : Type*} [Fintype H] [DecidableEq H]

/-- Polynomial matrix for the rate obtained by conjugating a diagonal rate matrix by `F`. -/
def ratePoly (F : PMatrix σ H H) (g : H → RealPolynomialMatrixEncoding.Poly σ) : PMatrix σ H H :=
  (F.mul (PMatrix.diagonal g)).mul F.conjTranspose

@[simp] theorem eval_ratePoly (x : σ → ℝ) (F : PMatrix σ H H)
    (g : H → RealPolynomialMatrixEncoding.Poly σ) :
    (ratePoly F g).eval x=
      F.eval x * Matrix.diagonal (fun i => (peval x (g i) : ℂ)) * (F.eval x)ᴴ := by
  simp [ratePoly]

omit [DecidableEq H] in
/-- A PSD constraint is equivalent to a square complex Gram equation. -/
theorem posSemidef_iff_exists_gram (A : Matrix H H ℂ) :
    A.PosSemidef ↔ ∃ L : Matrix H H ℂ, A=L*Lᴴ := by
  classical
  constructor
  · intro hA
    refine ⟨CFC.sqrt A, ?_⟩
    rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq]
    exact (CFC.sqrt_mul_sqrt_self A hA.nonneg).symm
  · rintro ⟨L, rfl⟩
    exact Matrix.posSemidef_self_mul_conjTranspose L

/-- Encode both unitary equations for a square complex polynomial matrix. -/
def unitaryFormula (F : PMatrix σ H H) : Formula σ :=
  .conj ((F.conjTranspose.mul F).eqFormula PMatrix.one)
    ((F.mul F.conjTranspose).eqFormula PMatrix.one)

@[simp] theorem holds_unitaryFormula (x : σ → ℝ) (F : PMatrix σ H H) :
    (unitaryFormula F).Holds x ↔
      (F.eval x)ᴴ*F.eval x=1 ∧ F.eval x*(F.eval x)ᴴ=1 := by
  simp [unitaryFormula, Formula.Holds]

/-- All equations are over rational MvPolynomial. C0, helper and the two full
complex frames remain unrestricted matrix coordinates. -/
def feasibleFormula (tau C0 F0 F1 L0 L1 : PMatrix σ H H)
    (g0 g1 : H → RealPolynomialMatrixEncoding.Poly σ)
    (alpha beta xi : RealPolynomialMatrixEncoding.Poly σ) : Formula σ :=
  Formula.allList [
    C0.eqFormula (L0.mul L0.conjTranspose),
    (tau.sub C0).eqFormula (L1.mul L1.conjTranspose),
    unitaryFormula F0,
    unitaryFormula F1,
    Formula.allFinite (fun i => .le 0 (g0 i)),
    Formula.allFinite (fun i => .le 0 (g1 i)),
    Formula.allFinite (fun i => .le (g0 i) beta),
    Formula.allFinite (fun i => .le (g1 i) alpha),
    (((ratePoly F0 g0).mul tau).mul (ratePoly F1 g1)).eqFormula PMatrix.zero,
    .le ((C0.mul (ratePoly F0 g0)).traceRe+
      ((tau.sub C0).mul (ratePoly F1 g1)).traceRe) xi]

theorem holds_feasibleFormula_iff (x : σ → ℝ)
    (tau C0 F0 F1 L0 L1 : PMatrix σ H H)
    (g0 g1 : H → RealPolynomialMatrixEncoding.Poly σ)
    (alpha beta xi : RealPolynomialMatrixEncoding.Poly σ)
    (U0 U1 : Matrix.unitaryGroup H ℂ)
    (hU0 : F0.eval x = (U0 : Matrix H H ℂ))
    (hU1 : F1.eval x = (U1 : Matrix H H ℂ)) :
    (feasibleFormula tau C0 F0 F1 L0 L1 g0 g1 alpha beta xi).Holds x ↔
      Feasible (tau.eval x) (peval x alpha) (peval x beta) (peval x xi)
        (C0.eval x) U0 U1 (fun i => peval x (g0 i)) (fun i => peval x (g1 i)) ∧
      C0.eval x=L0.eval x*(L0.eval x)ᴴ ∧
      tau.eval x-C0.eval x=L1.eval x*(L1.eval x)ᴴ := by
  have hu0 := Unitary.coe_star_mul_self U0
  have hu0' := Unitary.coe_mul_star_self U0
  have hu1 := Unitary.coe_star_mul_self U1
  have hu1' := Unitary.coe_mul_star_self U1
  simp only [feasibleFormula, Formula.allList, Formula.Holds, PMatrix.holds_eqFormula,
    PMatrix.eval_mul, PMatrix.eval_conjTranspose, PMatrix.eval_sub,
    PMatrix.eval_zero, Formula.holds_allFinite, map_zero, holds_unitaryFormula,
    PMatrix.eval_traceRe, map_add, eval_ratePoly, hU0, hU1, and_true]
  constructor
  · rintro ⟨hL0,hL1,_,_,hn0,hn1,hcap0,hcap1,hcompat,hbudget⟩
    refine ⟨⟨?_,?_,hn0,hn1,hcap0,hcap1,hcompat,hbudget⟩,hL0,hL1⟩
    · exact (posSemidef_iff_exists_gram _).mpr ⟨_,hL0⟩
    · exact (posSemidef_iff_exists_gram _).mpr ⟨_,hL1⟩
  · rintro ⟨hF,hL0,hL1⟩
    exact ⟨hL0,hL1,⟨hu0,hu0'⟩,⟨hu1,hu1'⟩,hF.gamma0_nonneg,hF.gamma1_nonneg,hF.gamma0_cap,
      hF.gamma1_cap,hF.compatible,hF.budget⟩

/-- The full feasibility body, including auxiliary factors and all controls,
is a finite Boolean combination of polynomial equalities and inequalities. -/
theorem body_isRationalSemialgebraic
    (tau C0 F0 F1 L0 L1 : PMatrix σ H H)
    (g0 g1 : H → RealPolynomialMatrixEncoding.Poly σ)
    (alpha beta xi : RealPolynomialMatrixEncoding.Poly σ) :
    IsRationalSemialgebraic {x |
      (feasibleFormula tau C0 F0 F1 L0 L1 g0 g1 alpha beta xi).Holds x} :=
  ⟨feasibleFormula tau C0 F0 F1 L0 L1 g0 g1 alpha beta xi, fun _ => Iff.rfl⟩

end C149.PolynomialFeasibility
