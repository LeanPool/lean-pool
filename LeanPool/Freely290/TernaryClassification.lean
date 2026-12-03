/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.TernaryData00
public import LeanPool.Freely290.TernaryData01
public import LeanPool.Freely290.TernaryData02
public import LeanPool.Freely290.TernaryData03
public import LeanPool.Freely290.TernaryData04
public import LeanPool.Freely290.TernaryData05
public import LeanPool.Freely290.TernaryData06
public import LeanPool.Freely290.TernaryData07
public import LeanPool.Freely290.TernaryData08
public import LeanPool.Freely290.TernaryData09
public import LeanPool.Freely290.TernaryData10
public import LeanPool.Freely290.TernaryData11
public import LeanPool.Freely290.TernaryData12
public import LeanPool.Freely290.TernaryData13
public import LeanPool.Freely290.TernaryData14
public import LeanPool.Freely290.TernaryData15
public import LeanPool.Freely290.TernaryData16
public import LeanPool.Freely290.TernaryData17

/-! Complete coverage and certified least missing values of the ternary layer. -/


@[expose] public section

namespace Freely290

/-- The data used to verify ternary truant certificates. -/
def ternaryTruantCertificates : List TernaryTruantCertificate :=
  ternaryCertificates00 ++ ternaryCertificates01 ++ ternaryCertificates02 ++
                                ternaryCertificates03 ++
                              ternaryCertificates04 ++
                            ternaryCertificates05 ++
                          ternaryCertificates06 ++
                        ternaryCertificates07 ++
                      ternaryCertificates08 ++
                    ternaryCertificates09 ++
                  ternaryCertificates10 ++
                ternaryCertificates11 ++
              ternaryCertificates12 ++
            ternaryCertificates13 ++
          ternaryCertificates14 ++
        ternaryCertificates15 ++
      ternaryCertificates16 ++
    ternaryCertificates17

theorem ternaryTruantCertificates_cover :
    ∀ c : TernaryCode, TernaryValid c → c ∈ ternaryTruantCertificates.map (·.code) := by
  decide +kernel

theorem validTernaryCode_has_critical_truant (c : ValidTernaryCode) :
    ∃ t ∈ critical, Truant (ternaryForm c.val) t :=
  ternary_truant_of_certificate_cover ternaryTruantCertificates
    ternaryTruantCertificates_cover c

end Freely290
