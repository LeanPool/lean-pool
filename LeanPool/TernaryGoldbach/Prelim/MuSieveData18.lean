/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part068At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part068At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part068At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part068At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part068At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part069At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part069At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part069At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part069At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part069At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part070At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part070At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part070At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part070At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part070At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part071At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part071At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part071At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part071At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part071At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk68 : RangeCertificate 54388036 729 55207236 1059 :=
  RangeCertificate.append (rangeCertificate_of_walk witness68Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness68Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness68Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness68Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness68Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness68Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness68Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness68Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness68Part8) <|
  rangeCertificate_of_walk witness68Part9

theorem chunk69 : RangeCertificate 55207236 1059 56026436 971 :=
  RangeCertificate.append (rangeCertificate_of_walk witness69Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness69Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness69Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness69Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness69Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness69Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness69Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness69Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness69Part8) <|
  rangeCertificate_of_walk witness69Part9

theorem chunk70 : RangeCertificate 56026436 971 56845636 131 :=
  RangeCertificate.append (rangeCertificate_of_walk witness70Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness70Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness70Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness70Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness70Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness70Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness70Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness70Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness70Part8) <|
  rangeCertificate_of_walk witness70Part9

theorem chunk71 : RangeCertificate 56845636 131 57664836 180 :=
  RangeCertificate.append (rangeCertificate_of_walk witness71Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness71Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness71Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness71Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness71Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness71Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness71Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness71Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness71Part8) <|
  rangeCertificate_of_walk witness71Part9

end TernaryGoldbach.Prelim.MuSieve
