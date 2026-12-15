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

private theorem interval20 : rangeProduct 9 235001 11750 ∣ modulus ^ 11749 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval21 : rangeProduct 9 246751 11750 ∣ modulus ^ 11752 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval22 : rangeProduct 9 258501 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval23 : rangeProduct 9 270251 11750 ∣ modulus ^ 11753 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product20Depth10 : rangeProduct 10 235001 23500 ∣ modulus ^ 23501 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 235001)
    (size := 23500) (left := 11749) (right := 11752)
    (by decide) interval20 interval21

private theorem product22Depth10 : rangeProduct 10 258501 23500 ∣ modulus ^ 23503 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 258501)
    (size := 23500) (left := 11750) (right := 11753)
    (by decide) interval22 interval23

theorem part5 : rangeProduct 11 235001 47000 ∣ modulus ^ 47004 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 235001)
    (size := 47000) (left := 23501) (right := 23503)
    (by decide) product20Depth10 product22Depth10

end SmallGoldbach.PilotPrimeProduct
