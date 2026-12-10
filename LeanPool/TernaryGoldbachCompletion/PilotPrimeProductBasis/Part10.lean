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

private theorem interval40 : rangeProduct 9 470001 11750 ∣ modulus ^ 11749 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval41 : rangeProduct 9 481751 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval42 : rangeProduct 9 493501 11750 ∣ modulus ^ 11751 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval43 : rangeProduct 9 505251 11750 ∣ modulus ^ 11751 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product40Depth10 : rangeProduct 10 470001 23500 ∣ modulus ^ 23499 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 470001)
    (size := 23500) (left := 11749) (right := 11750)
    (by decide) interval40 interval41

private theorem product42Depth10 : rangeProduct 10 493501 23500 ∣ modulus ^ 23502 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 493501)
    (size := 23500) (left := 11751) (right := 11751)
    (by decide) interval42 interval43

theorem part10 : rangeProduct 11 470001 47000 ∣ modulus ^ 47001 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 470001)
    (size := 47000) (left := 23499) (right := 23502)
    (by decide) product40Depth10 product42Depth10

end SmallGoldbach.PilotPrimeProduct
