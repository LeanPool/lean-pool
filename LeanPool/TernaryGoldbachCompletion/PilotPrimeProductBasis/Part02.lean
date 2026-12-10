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

private theorem interval8 : rangeProduct 9 94001 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval9 : rangeProduct 9 105751 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval10 : rangeProduct 9 117501 11750 ∣ modulus ^ 11751 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval11 : rangeProduct 9 129251 11750 ∣ modulus ^ 11753 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product8Depth10 : rangeProduct 10 94001 23500 ∣ modulus ^ 23498 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 94001)
    (size := 23500) (left := 11750) (right := 11748)
    (by decide) interval8 interval9

private theorem product10Depth10 : rangeProduct 10 117501 23500 ∣ modulus ^ 23504 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 117501)
    (size := 23500) (left := 11751) (right := 11753)
    (by decide) interval10 interval11

theorem part2 : rangeProduct 11 94001 47000 ∣ modulus ^ 47002 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 94001)
    (size := 47000) (left := 23498) (right := 23504)
    (by decide) product8Depth10 product10Depth10

end SmallGoldbach.PilotPrimeProduct
