/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200MapGatesPoly

/-! # A nonnegative-coefficient polynomial for complete Gaussian parameter preprocessing
Each arithmetic fee is lifted exactly and checked under polynomial evaluation. -/

@[expose] public section

namespace C200.Coding.InnerBits.Parameter
open C200.Coding.Resource Polynomial
namespace Fee

/-- Polynomial lift of the certified native fee mulFee. -/
noncomputable def pmulFee (w : Polynomial ℕ) : Polynomial ℕ :=
  w * (18 * w + 1) + w

@[simp]
theorem pmulFee_eval (x : ℕ) (w : Polynomial ℕ) : (pmulFee w).eval x = mulFee (w.eval x) := by
  simp [pmulFee, mulFee]

/-- Polynomial lift of the certified native fee addFee. -/
noncomputable def paddFee (w : Polynomial ℕ) : Polynomial ℕ :=
  7 * w

@[simp]
theorem paddFee_eval (x : ℕ) (w : Polynomial ℕ) : (paddFee w).eval x = addFee (w.eval x) := by
  simp [paddFee, addFee]

/-- Polynomial lift of the certified native fee stepFee. -/
noncomputable def pstepFee (w : Polynomial ℕ) : Polynomial ℕ :=
  5 * pmulFee w + 2 * paddFee w + 3 * (w + 1)

@[simp]
theorem pstepFee_eval (x : ℕ) (w : Polynomial ℕ) : (pstepFee w).eval x = stepFee (w.eval x) :=
  by simp [pstepFee, stepFee]

/-- Polynomial lift of the certified native fee taylorWidth. -/
noncomputable def ptaylorWidth (H S : Polynomial ℕ) : Polynomial ℕ :=
  H + S * (H + S) + (S + 2)

@[simp]
theorem ptaylorWidth_eval (x : ℕ) (H S : Polynomial ℕ) :
    (ptaylorWidth H S).eval x = taylorWidth (H.eval x) (S.eval x) := by
  simp [ptaylorWidth, taylorWidth]

/-- Polynomial lift of the certified native fee projectFee. -/
noncomputable def pprojectFee (w g : Polynomial ℕ) : Polynomial ℕ :=
  16 * (w + 1) + 6 * w + (w + (g + w) * (16 * (w + 2))) + 6 * w + 6 * (g + w + 1) +
    8 * (w + g + 2)

@[simp]
theorem pprojectFee_eval (x : ℕ) (w g : Polynomial ℕ) :
    (pprojectFee w g).eval x = projectFee (w.eval x) (g.eval x) := by
  simp [pprojectFee, projectFee]

/-- Polynomial lift of the certified native fee squarePay. -/
noncomputable def psquarePay (g : Polynomial ℕ) : Polynomial ℕ :=
  (g + 1) * (18 * (g + 1) + 1) + 18 * (g + 1) + 5 * (g + 2)

@[simp]
theorem psquarePay_eval (x : ℕ) (g : Polynomial ℕ) :
    (psquarePay g).eval x = squarePay (g.eval x) := by simp [psquarePay, squarePay]

/-- Polynomial lift of the certified native fee kernelFee. -/
noncomputable def pkernelFee (H g r : Polynomial ℕ) : Polynomial ℕ :=
  let S := 2 * g + 2;
  let w := ptaylorWidth H S
  S * pstepFee w + pprojectFee w g + r * psquarePay g

@[simp]
theorem pkernelFee_eval (x : ℕ) (H g r : Polynomial ℕ) :
    (pkernelFee H g r).eval x = kernelFee (H.eval x) (g.eval x) (r.eval x) := by
  simp [pkernelFee, kernelFee]

/-- Polynomial lift of the certified native fee nativeExpFee. -/
noncomputable def pnativeExpFee (H p : Polynomial ℕ) : Polynomial ℕ :=
  let w := H + p + 2;
  let g := p + (p + 1) + 4;
  let r := p + 1
  w * (18 * w + 1) + 21 * w + 2 * (g + 1) + pkernelFee (H + r) g r

@[simp]
theorem pnativeExpFee_eval (x : ℕ) (H p : Polynomial ℕ) :
    (pnativeExpFee H p).eval x = nativeExpFee (H.eval x) (p.eval x) := by
  simp [pnativeExpFee, nativeExpFee]

/-- Polynomial lift of the certified native fee cacheWidth. -/
noncomputable def pcacheWidth (b : Polynomial ℕ) : Polynomial ℕ :=
  6 * b + 20

@[simp]
theorem pcacheWidth_eval (x : ℕ) (b : Polynomial ℕ) :
    (pcacheWidth b).eval x = cacheWidth (b.eval x) := by simp [pcacheWidth, cacheWidth]

/-- Polynomial lift of the certified native fee divFee. -/
noncomputable def pdivFee (w : Polynomial ℕ) : Polynomial ℕ :=
  w + w * (16 * (w + 2))

@[simp]
theorem pdivFee_eval (x : ℕ) (w : Polynomial ℕ) : (pdivFee w).eval x = divFee (w.eval x) := by
  simp [pdivFee, divFee]

/-- Polynomial lift of the certified native fee scanFee. -/
noncomputable def pscanFee (b : Polynomial ℕ) : Polynomial ℕ :=
  40 * (2 * b + 2) ^ 2 * (pcacheWidth b + 1)

@[simp]
theorem pscanFee_eval (x : ℕ) (b : Polynomial ℕ) : (pscanFee b).eval x = scanFee (b.eval x) :=
  by simp [pscanFee, scanFee]

/-- Polynomial lift of the certified native fee coldPostFee. -/
noncomputable def ppostFee (b : Polynomial ℕ) : Polynomial ℕ :=
  let w := pcacheWidth b
  (2 * b + 1) * pdivFee w + (2 * b + 2) * (8 * (w + 1)) + (2 * b + 1) * (8 * (w + 1)) +
        16 * (w + 1) +
      6 * w +
    pscanFee b

@[simp]
theorem ppostFee_eval (x : ℕ) (b : Polynomial ℕ) :
    (ppostFee b).eval x = coldPostFee (b.eval x) := by simp [ppostFee, coldPostFee]

/-- Polynomial lift of the certified native fee endpointFee. -/
noncomputable def pendpointFee (h p : Polynomial ℕ) (far : Bool) : Polynomial ℕ :=
  let w := (C (scaleWidth far)) * (h + 1)
  (C (scaleCost far)) * (h + 1) ^ 2 + 2 * (w + 1) + pnativeExpFee w p

@[simp]
theorem pendpointFee_eval (x : ℕ) (h p : Polynomial ℕ) (far : Bool) :
    (pendpointFee h p far).eval x = endpointFee (h.eval x) (p.eval x) far := by
  simp [pendpointFee, endpointFee]

/-- Polynomial lift of the certified native fee boxFee. -/
noncomputable def pboxFee (H b : Polynomial ℕ) : Polynomial ℕ :=
  (2 * b + 1) * (pendpointFee (H + b + 1) b true + pendpointFee (H + b + 1) b false) +
    ppostFee b

@[simp]
theorem pboxFee_eval (x : ℕ) (H b : Polynomial ℕ) :
    (pboxFee H b).eval x = boxFee (H.eval x) (b.eval x) := by simp [pboxFee, boxFee]

end Fee
/-- Bound on the complete cold code-row calculation at every physical block size,
including up to k+2 independently generated copies of the identical physical parameter row. -/
noncomputable def coldPolynomial (k M prec A E : ℕ) : Polynomial ℕ :=
  let Q : Polynomial ℕ := (2 * (X + 1)) ^ ((2 * prec) * M)
  C (k + 2) * Fee.pboxFee (C A * (Q + 1) ^ E) Q
@[simp]
theorem coldPolynomial_eval (D k M prec A E : ℕ) :
    (coldPolynomial k M prec A E).eval D =
      let Q := (2 * (D + 1)) ^ ((2 * prec) * M)
      (k + 2) * boxFee (A * (Q + 1) ^ E) Q :=
  by simp [coldPolynomial]
end C200.Coding.InnerBits.Parameter
