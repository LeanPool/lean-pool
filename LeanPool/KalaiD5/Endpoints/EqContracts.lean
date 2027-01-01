/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Residual
public import LeanPool.KalaiD5.Endpoints.EqRowFourteen
public import LeanPool.KalaiD5.Endpoints.EqRowSixteenSixteen
public import LeanPool.KalaiD5.Endpoints.EqRowSixteenEighteen
public import LeanPool.KalaiD5.Endpoints.EqRowSixteenTwenty
public import LeanPool.KalaiD5.Endpoints.EqRowGroupOne
public import LeanPool.KalaiD5.Endpoints.EqRowEighteenEighteen
public import LeanPool.KalaiD5.Endpoints.EqRowTwentyEighteen
public import LeanPool.KalaiD5.Endpoints.EqRowTwentyTwenty
public import LeanPool.KalaiD5.Endpoints.EqRowTwentyTwentyTwo

/-!
# The equality contracts and the equality-branch residual reduction

* `residualOfEq`: the hypothesis `ResidualOfEq` of the equality assembly, discharged by
  `CentralAt.residual_of_eq` (`KalaiD5/Endpoints/Residual.lean`).
* `eqContracts`: the hypothesis `EqContracts` of the equality assembly, assembled from the
  equality row theorems in the conjunct order of `EqContracts`.

With these two, `kalai_d5_equality` (`KalaiD5/Targets.lean`) is
`kalai_d5_equality_of_eqContracts residualOfEq eqContracts`.
-/

@[expose] public section

namespace KalaiD5

/-- **The residual reduction on the equality branch**: the
proposition `ResidualOfEq` holds, by `CentralAt.residual_of_eq`. -/
theorem residualOfEq : ResidualOfEq :=
  fun hP hfull hc h5 h243 hH ↦ hc.residual_of_eq hP hfull h5 h243 hH

/-- **The equality contracts**: every row of `EqContracts` holds.
Each conjunct is a row theorem; the row `(18, 20)` and its polar `(20, 18)` come from
`eqRow_twenty_eighteen`, stated as `EqRow 20 18 ∧ EqRow 18 20`, with its components swapped. -/
theorem eqContracts : EqContracts :=
  ⟨eqRow_fourteen,
    eqRow_sixteen_sixteen,
    eqRow_sixteen_eighteen.1, eqRow_sixteen_eighteen.2,
    eqRow_sixteen_twenty.1, eqRow_sixteen_twenty.2,
    eqRow_sixteen_twentyTwo, eqRow_twentyTwo_sixteen,
    eqRow_sixteen_twentyFour_twentySix.1, eqRow_twentyFour_twentySix_sixteen.1,
    eqRow_sixteen_twentyFour_twentySix.2, eqRow_twentyFour_twentySix_sixteen.2,
    eqRow_eighteen_eighteen,
    eqRow_twenty_eighteen.2, eqRow_twenty_eighteen.1,
    eqRow_eighteen_large.1.1, eqRow_eighteen_large.1.2,
    eqRow_eighteen_large.2.1, eqRow_eighteen_large.2.2,
    eqRow_twenty_twenty,
    eqRow_twenty_twentyTwo.1, eqRow_twenty_twentyTwo.2⟩

end KalaiD5
