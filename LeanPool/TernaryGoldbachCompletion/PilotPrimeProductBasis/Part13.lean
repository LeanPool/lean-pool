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

private theorem interval52 : rangeProduct 9 611001 11750 ∣ modulus ^ 11751 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval53 : rangeProduct 9 622751 11750 ∣ modulus ^ 11749 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval54 : rangeProduct 9 634501 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval55 : rangeProduct 9 646251 11750 ∣ modulus ^ 11755 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product52Depth10 : rangeProduct 10 611001 23500 ∣ modulus ^ 23500 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 611001)
    (size := 23500) (left := 11751) (right := 11749)
    (by decide) interval52 interval53

private theorem product54Depth10 : rangeProduct 10 634501 23500 ∣ modulus ^ 23503 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 634501)
    (size := 23500) (left := 11748) (right := 11755)
    (by decide) interval54 interval55

theorem part13 : rangeProduct 11 611001 47000 ∣ modulus ^ 47003 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 611001)
    (size := 47000) (left := 23500) (right := 23503)
    (by decide) product52Depth10 product54Depth10

end SmallGoldbach.PilotPrimeProduct
