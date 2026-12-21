/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Centers2
public import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Degree
public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients2

/-! The finite Newton realization of the adjoint evolution in MQR (2.15). -/

@[expose] public section

namespace KPZDirectedLandscape.TASEP

/-- The dual mode obtained by signed Poisson evolution of the conjugated boundary row. -/
noncomputable def phiMode {N : ℕ} (t : ℝ) (y : Config N) (n j : Fin N) (_hj : j ≤ n) (z : ℤ) : ℝ :=
  (2 : ℝ) ^ z * newtonPoisson (n.val - j.val) (-t)
    (boundaryPolynomial
      ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j)) z

end KPZDirectedLandscape.TASEP
