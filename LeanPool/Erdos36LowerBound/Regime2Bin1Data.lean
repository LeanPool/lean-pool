/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Regime2Eval

/-!
# Coefficients for the middle Regime II bin
-/

@[expose] public section

open Erdos36.Regime2Eval

namespace Erdos36.Regime2Bin1Cert

/-- Sine coefficients for Regime II bin 1. -/
def bin1GamSin : List (Nat × Int) := [
  (1, Int.ofNat 503049529),
  (2, Int.negSucc 304739285),
  (3, Int.negSucc 20922564),
  (4, Int.ofNat 10725795),
  (5, Int.negSucc 8201925),
  (6, Int.ofNat 20300065),
  (7, Int.negSucc 348218142),
  (8, Int.negSucc 6581826),
  (9, Int.negSucc 8850951),
  (10, Int.negSucc 4076738),
  (11, Int.negSucc 3716169),
  (12, Int.ofNat 691200),
  (13, Int.negSucc 1051735)
]

/-- Frequency data for Regime II bin 1. -/
def bin1Freqs : List FreqItem := [
  ⟨false, Int.ofNat 12301254, Int.ofNat 65647063, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 15116928, Int.ofNat 30803823, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 25910345, Int.ofNat 4371081, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 47027900, Int.ofNat 282383, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 49843574, Int.ofNat 85532, Int.ofNat 0⟩,
  ⟨false, Int.ofNat 19027586, Int.ofNat 15528961, Int.negSucc 2147011224⟩,
  ⟨false, Int.ofNat 8547022, Int.ofNat 64440858, Int.negSucc 456084564⟩,
  ⟨false, Int.ofNat 21999687, Int.ofNat 5080214, Int.ofNat 65095303614⟩,
  ⟨false, Int.ofNat 32949530, Int.ofNat 573373, Int.negSucc 520991470⟩,
  ⟨false, Int.ofNat 33105956, Int.ofNat 846776, Int.negSucc 450628645⟩,
  ⟨false, Int.ofNat 39988715, Int.ofNat 433348, Int.ofNat 1850497335⟩,
  ⟨false, Int.ofNat 46871473, Int.ofNat 41406, Int.ofNat 10110422173⟩,
  ⟨false, Int.ofNat 47340752, Int.ofNat 65133, Int.negSucc 6496814549⟩,
  ⟨false, Int.ofNat 50000000, Int.ofNat 621, Int.negSucc 39754662639⟩,
  ⟨false, Int.ofNat 5731348, Int.ofNat 59146818, Int.ofNat 832733172⟩,
  ⟨false, Int.ofNat 5887774, Int.ofNat 278363642, Int.ofNat 1156959412⟩,
  ⟨false, Int.ofNat 8547022, Int.ofNat 67318975, Int.negSucc 547573713⟩,
  ⟨false, Int.ofNat 25910345, Int.ofNat 1562910, Int.negSucc 592315347⟩,
  ⟨false, Int.ofNat 32949530, Int.ofNat 1619587, Int.negSucc 121773676⟩,
  ⟨false, Int.ofNat 39832288, Int.ofNat 169910, Int.ofNat 696704348⟩,
  ⟨false, Int.ofNat 39988715, Int.ofNat 634855, Int.ofNat 925248668⟩,
  ⟨false, Int.ofNat 46715047, Int.ofNat 7774, Int.ofNat 2365699024⟩
]

/-- Fixed-point data for Regime II bin 1. -/
def bin1Data : BinData where
  muLoNum := Int.ofNat 149
  muLoDen := Int.ofNat 20000
  muHiNum := Int.ofNat 121
  muHiDen := Int.ofNat 3125
  c0Num := Int.ofNat 593821236
  c1Num := Int.ofNat 212915093
  c2Num := Int.negSucc 316487963
  gamSin := bin1GamSin
  freqs := bin1Freqs
  b2Int := Int.ofNat 474

/-- Certified numerator lower bound for Regime II bin 1. -/
def bin1NumLo : Int := Int.ofNat 26176009921
/-- Certified denominator upper bound for Regime II bin 1. -/
def bin1DenHi : Int := Int.ofNat 68777695040

end Erdos36.Regime2Bin1Cert
