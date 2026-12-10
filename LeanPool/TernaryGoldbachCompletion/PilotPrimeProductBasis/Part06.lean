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

private theorem interval24 : rangeProduct 9 282001 11750 ∣ modulus ^ 11745 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval25 : rangeProduct 9 293751 11750 ∣ modulus ^ 11753 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval26 : rangeProduct 9 305501 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval27 : rangeProduct 9 317251 11750 ∣ modulus ^ 11753 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product24Depth10 : rangeProduct 10 282001 23500 ∣ modulus ^ 23498 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 282001)
    (size := 23500) (left := 11745) (right := 11753)
    (by decide) interval24 interval25

private theorem product26Depth10 : rangeProduct 10 305501 23500 ∣ modulus ^ 23503 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 305501)
    (size := 23500) (left := 11750) (right := 11753)
    (by decide) interval26 interval27

theorem part6 : rangeProduct 11 282001 47000 ∣ modulus ^ 47001 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 282001)
    (size := 47000) (left := 23498) (right := 23503)
    (by decide) product24Depth10 product26Depth10

end SmallGoldbach.PilotPrimeProduct
