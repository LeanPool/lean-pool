/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568DataTest1
public import LeanPool.SunFourSquareCubic.A273568DataCheck0
public import LeanPool.SunFourSquareCubic.A273568DataCheck1
public import LeanPool.SunFourSquareCubic.A273568DataCheck2
public import LeanPool.SunFourSquareCubic.A273568DataCheck3

/-! # Certified square-sum coverage -/

@[expose] public section

namespace Sun273568.D

theorem collect (B R Z K a b c d : Nat)
    (e₁ : 0 ||| rows B R (K * 0 ^ 3) Z ||| rows B R (K * 1 ^ 3) Z = a)
    (e₂ : a ||| rows B R (K * 2 ^ 3) Z ||| rows B R (K * 3 ^ 3) Z = b)
    (e₃ : b ||| rows B R (K * 4 ^ 3) Z ||| rows B R (K * 5 ^ 3) Z = c)
    (e₄ : c ||| rows B R (K * 6 ^ 3) Z ||| rows B R (K * 7 ^ 3) Z = d) :
    d = make B R Z K 8 := by
  rw [← e₄,← e₃,← e₂,← e₁]
  rfl

theorem computed : packed7 = make 917504 554 501 2 8 :=
  collect 917504 554 501 2 packed1 packed3 packed5 packed7
    packed1_checked packed3_checked packed5_checked packed7_checked

end Sun273568.D
