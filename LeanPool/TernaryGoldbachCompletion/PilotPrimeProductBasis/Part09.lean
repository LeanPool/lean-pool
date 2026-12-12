/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Modulus
public import LeanPool.TernaryGoldbachCompletion.PrimeProductCheck

/-! # Divisibility certificates for consecutive factors -/

@[expose] public section

namespace SmallGoldbach.PilotPrimeProduct

private theorem interval36 : rangeProduct 9 423001 11750 ∣ modulus ^ 11749 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval37 : rangeProduct 9 434751 11750 ∣ modulus ^ 11753 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval38 : rangeProduct 9 446501 11750 ∣ modulus ^ 11746 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval39 : rangeProduct 9 458251 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product36Depth10 : rangeProduct 10 423001 23500 ∣ modulus ^ 23502 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 423001)
    (size := 23500) (left := 11749) (right := 11753)
    (by decide) interval36 interval37

private theorem product38Depth10 : rangeProduct 10 446501 23500 ∣ modulus ^ 23496 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 446501)
    (size := 23500) (left := 11746) (right := 11750)
    (by decide) interval38 interval39

theorem part9 : rangeProduct 11 423001 47000 ∣ modulus ^ 46998 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 423001)
    (size := 47000) (left := 23502) (right := 23496)
    (by decide) product36Depth10 product38Depth10

end SmallGoldbach.PilotPrimeProduct
