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

private theorem interval48 : rangeProduct 9 564001 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval49 : rangeProduct 9 575751 11750 ∣ modulus ^ 11745 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval50 : rangeProduct 9 587501 11750 ∣ modulus ^ 11754 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval51 : rangeProduct 9 599251 11750 ∣ modulus ^ 11749 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product48Depth10 : rangeProduct 10 564001 23500 ∣ modulus ^ 23495 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 564001)
    (size := 23500) (left := 11750) (right := 11745)
    (by decide) interval48 interval49

private theorem product50Depth10 : rangeProduct 10 587501 23500 ∣ modulus ^ 23503 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 587501)
    (size := 23500) (left := 11754) (right := 11749)
    (by decide) interval50 interval51

theorem part12 : rangeProduct 11 564001 47000 ∣ modulus ^ 46998 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 564001)
    (size := 47000) (left := 23495) (right := 23503)
    (by decide) product48Depth10 product50Depth10

end SmallGoldbach.PilotPrimeProduct
