/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part076At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part076At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part076At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part076At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part076At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part077At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part077At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part077At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part077At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part077At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part078At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part078At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part078At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part078At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part078At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part079At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part079At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part079At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part079At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part079At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk76 : RangeCertificate 60941636 1379 61760836 2462 :=
  RangeCertificate.append (rangeCertificate_of_walk witness76Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness76Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness76Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness76Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness76Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness76Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness76Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness76Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness76Part8) <|
  rangeCertificate_of_walk witness76Part9

theorem chunk77 : RangeCertificate 61760836 2462 62580036 1964 :=
  RangeCertificate.append (rangeCertificate_of_walk witness77Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness77Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness77Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness77Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness77Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness77Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness77Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness77Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness77Part8) <|
  rangeCertificate_of_walk witness77Part9

theorem chunk78 : RangeCertificate 62580036 1964 63399236 1141 :=
  RangeCertificate.append (rangeCertificate_of_walk witness78Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness78Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness78Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness78Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness78Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness78Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness78Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness78Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness78Part8) <|
  rangeCertificate_of_walk witness78Part9

theorem chunk79 : RangeCertificate 63399236 1141 64218436 904 :=
  RangeCertificate.append (rangeCertificate_of_walk witness79Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness79Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness79Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness79Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness79Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness79Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness79Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness79Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness79Part8) <|
  rangeCertificate_of_walk witness79Part9

end TernaryGoldbach.Prelim.MuSieve
