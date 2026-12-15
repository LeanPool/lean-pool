/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.Nonshort.Forward.LowT.Scale.Polynomial

/-!
# The duration slope at maximum duration

Clearing the positive duration denominator gives a polynomial in the scale
and order gap. Its scale derivatives at `1/4` are polynomials in the gap.
Evaluation commutes with differentiation, so no separate coefficient data
are needed for these derivatives.
-/

@[expose] public section

namespace SmoothedOctagon.LowTScale

/-- The boundary slope numerator as a polynomial in scale at a fixed gap. -/
noncomputable def slopePolynomial (j : ℝ) : Polynomial ℝ :=
  boundaryDerivative Polynomial.X (Polynomial.C j)

/-- The boundary slope numerator as a scale polynomial with polynomial coefficients in the gap. -/
noncomputable def slopeJoint : Polynomial (Polynomial ℝ) :=
  boundaryDerivative Polynomial.X (Polynomial.C Polynomial.X)

/-- The given derivative in scale of the boundary slope numerator, evaluated at scale one quarter.
-/
noncomputable def slopeJet (n : ℕ) : Polynomial ℝ :=
  ((Polynomial.derivative^[n]) slopeJoint).eval (Polynomial.C (1 / 4))

theorem slope_eval (h j : ℝ) : (slopePolynomial j).eval h = boundaryDerivative h j := by
  simpa [slopePolynomial] using
    boundaryDerivative_map (Polynomial.evalRingHom h) Polynomial.X (Polynomial.C j)

theorem slopeJoint_map (j : ℝ) :
    slopeJoint.map (Polynomial.evalRingHom j) = slopePolynomial j := by
  simpa [slopeJoint, slopePolynomial] using
    boundaryDerivative_map (Polynomial.mapRingHom (Polynomial.evalRingHom j))
      Polynomial.X (Polynomial.C Polynomial.X)

theorem slopeJet_eval (n : ℕ) (j : ℝ) :
    (slopeJet n).eval j = ((Polynomial.derivative^[n]) (slopePolynomial j)).eval (1 / 4) := by
  rw [← slopeJoint_map, Polynomial.iterate_derivative_map]
  have hm := Polynomial.eval_map_apply (Polynomial.evalRingHom j)
    (p := (Polynomial.derivative^[n]) slopeJoint) (Polynomial.C (1 / 4))
  simpa [slopeJet] using hm.symm

end SmoothedOctagon.LowTScale
