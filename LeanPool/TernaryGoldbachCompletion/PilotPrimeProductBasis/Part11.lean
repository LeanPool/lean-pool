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

private theorem interval44 : rangeProduct 9 517001 11750 ∣ modulus ^ 11752 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval45 : rangeProduct 9 528751 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval46 : rangeProduct 9 540501 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval47 : rangeProduct 9 552251 11750 ∣ modulus ^ 11753 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product44Depth10 : rangeProduct 10 517001 23500 ∣ modulus ^ 23500 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 517001)
    (size := 23500) (left := 11752) (right := 11748)
    (by decide) interval44 interval45

private theorem product46Depth10 : rangeProduct 10 540501 23500 ∣ modulus ^ 23503 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 540501)
    (size := 23500) (left := 11750) (right := 11753)
    (by decide) interval46 interval47

theorem part11 : rangeProduct 11 517001 47000 ∣ modulus ^ 47003 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 517001)
    (size := 47000) (left := 23500) (right := 23503)
    (by decide) product44Depth10 product46Depth10

end SmallGoldbach.PilotPrimeProduct
