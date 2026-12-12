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

private theorem interval60 : rangeProduct 9 705001 11750 ∣ modulus ^ 11745 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval61 : rangeProduct 9 716751 11750 ∣ modulus ^ 11753 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval62 : rangeProduct 9 728501 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval63 : rangeProduct 9 740251 11750 ∣ modulus ^ 11752 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product60Depth10 : rangeProduct 10 705001 23500 ∣ modulus ^ 23498 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 705001)
    (size := 23500) (left := 11745) (right := 11753)
    (by decide) interval60 interval61

private theorem product62Depth10 : rangeProduct 10 728501 23500 ∣ modulus ^ 23502 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 728501)
    (size := 23500) (left := 11750) (right := 11752)
    (by decide) interval62 interval63

theorem part15 : rangeProduct 11 705001 47000 ∣ modulus ^ 47000 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 705001)
    (size := 47000) (left := 23498) (right := 23502)
    (by decide) product60Depth10 product62Depth10

end SmallGoldbach.PilotPrimeProduct
