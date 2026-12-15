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

private theorem interval16 : rangeProduct 9 188001 11750 ∣ modulus ^ 11752 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval17 : rangeProduct 9 199751 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval18 : rangeProduct 9 211501 11750 ∣ modulus ^ 11752 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval19 : rangeProduct 9 223251 11750 ∣ modulus ^ 11746 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product16Depth10 : rangeProduct 10 188001 23500 ∣ modulus ^ 23500 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 188001)
    (size := 23500) (left := 11752) (right := 11748)
    (by decide) interval16 interval17

private theorem product18Depth10 : rangeProduct 10 211501 23500 ∣ modulus ^ 23498 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 211501)
    (size := 23500) (left := 11752) (right := 11746)
    (by decide) interval18 interval19

theorem part4 : rangeProduct 11 188001 47000 ∣ modulus ^ 46998 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 188001)
    (size := 47000) (left := 23500) (right := 23498)
    (by decide) product16Depth10 product18Depth10

end SmallGoldbach.PilotPrimeProduct
