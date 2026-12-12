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

private theorem interval0 : rangeProduct 9 1 11750 ∣ modulus ^ 11741 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval1 : rangeProduct 9 11751 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval2 : rangeProduct 9 23501 11750 ∣ modulus ^ 11752 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval3 : rangeProduct 9 35251 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product0Depth10 : rangeProduct 10 1 23500 ∣ modulus ^ 23491 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 1)
    (size := 23500) (left := 11741) (right := 11750)
    (by decide) interval0 interval1

private theorem product2Depth10 : rangeProduct 10 23501 23500 ∣ modulus ^ 23500 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 23501)
    (size := 23500) (left := 11752) (right := 11748)
    (by decide) interval2 interval3

theorem part0 : rangeProduct 11 1 47000 ∣ modulus ^ 46991 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 1)
    (size := 47000) (left := 23491) (right := 23500)
    (by decide) product0Depth10 product2Depth10

end SmallGoldbach.PilotPrimeProduct
