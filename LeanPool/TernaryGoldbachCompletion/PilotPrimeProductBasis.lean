/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Power10Common
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part00
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part01
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part02
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part03
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part04
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part05
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part06
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part07
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part08
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part09
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part10
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part11
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part12
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part13
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part14
public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Part15

/-! # Prime-product divisibility through 752,000 -/

@[expose] public section

namespace SmallGoldbach.PilotPrimeProduct

private theorem product0Depth12 : rangeProduct 12 1 94000 ∣ modulus ^ 93991 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 11) (start := 1)
    (size := 94000) (left := 46991) (right := 47000)
    (by decide) part0 part1

private theorem product8Depth12 : rangeProduct 12 94001 94000 ∣ modulus ^ 94000 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 11) (start := 94001)
    (size := 94000) (left := 47002) (right := 46998)
    (by decide) part2 part3

private theorem product0Depth13 : rangeProduct 13 1 188000 ∣ modulus ^ 187991 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 12) (start := 1)
    (size := 188000) (left := 93991) (right := 94000)
    (by decide) product0Depth12 product8Depth12

private theorem product16Depth12 : rangeProduct 12 188001 94000 ∣ modulus ^ 94002 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 11) (start := 188001)
    (size := 94000) (left := 46998) (right := 47004)
    (by decide) part4 part5

private theorem product24Depth12 : rangeProduct 12 282001 94000 ∣ modulus ^ 93998 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 11) (start := 282001)
    (size := 94000) (left := 47001) (right := 46997)
    (by decide) part6 part7

private theorem product16Depth13 : rangeProduct 13 188001 188000 ∣ modulus ^ 188000 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 12) (start := 188001)
    (size := 188000) (left := 94002) (right := 93998)
    (by decide) product16Depth12 product24Depth12

private theorem product0Depth14 : rangeProduct 14 1 376000 ∣ modulus ^ 375991 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 13) (start := 1)
    (size := 376000) (left := 187991) (right := 188000)
    (by decide) product0Depth13 product16Depth13

private theorem product32Depth12 : rangeProduct 12 376001 94000 ∣ modulus ^ 93998 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 11) (start := 376001)
    (size := 94000) (left := 47000) (right := 46998)
    (by decide) part8 part9

private theorem product40Depth12 : rangeProduct 12 470001 94000 ∣ modulus ^ 94004 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 11) (start := 470001)
    (size := 94000) (left := 47001) (right := 47003)
    (by decide) part10 part11

private theorem product32Depth13 : rangeProduct 13 376001 188000 ∣ modulus ^ 188002 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 12) (start := 376001)
    (size := 188000) (left := 93998) (right := 94004)
    (by decide) product32Depth12 product40Depth12

private theorem product48Depth12 : rangeProduct 12 564001 94000 ∣ modulus ^ 94001 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 11) (start := 564001)
    (size := 94000) (left := 46998) (right := 47003)
    (by decide) part12 part13

private theorem product56Depth12 : rangeProduct 12 658001 94000 ∣ modulus ^ 93997 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 11) (start := 658001)
    (size := 94000) (left := 46997) (right := 47000)
    (by decide) part14 part15

private theorem product48Depth13 : rangeProduct 13 564001 188000 ∣ modulus ^ 187998 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 12) (start := 564001)
    (size := 188000) (left := 94001) (right := 93997)
    (by decide) product48Depth12 product56Depth12

private theorem product32Depth14 : rangeProduct 14 376001 376000 ∣ modulus ^ 376000 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 13) (start := 376001)
    (size := 376000) (left := 188002) (right := 187998)
    (by decide) product32Depth13 product48Depth13

private theorem product0Depth15 : rangeProduct 15 1 752000 ∣ modulus ^ 751991 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 14) (start := 1)
    (size := 752000) (left := 375991) (right := 376000)
    (by decide) product0Depth14 product32Depth14

/-- The factorial bound used to certify the primality of the Goldbach anchors. -/
theorem sound : Nat.factorial 752000 ∣ modulus ^ 752000 := by
  have h := product0Depth15
  rw [show rangeProduct 15 1 752000 = Nat.factorial 752000 from factorial_of_product 15 rfl] at h
  exact h.trans (pow_dvd_pow modulus (show 751991 ≤ 752000 by decide))

end SmallGoldbach.PilotPrimeProduct
