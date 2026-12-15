/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part040At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part040At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part040At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part040At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part040At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part041At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part041At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part041At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part041At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part041At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part042At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part042At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part042At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part042At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part042At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part043At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part043At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part043At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part043At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part043At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk40 : RangeCertificate 31494553 (-999) 32313753 (-1385) :=
  RangeCertificate.append (rangeCertificate_of_walk witness40Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness40Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness40Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness40Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness40Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness40Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness40Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness40Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness40Part8) <|
  rangeCertificate_of_walk witness40Part9

theorem chunk41 : RangeCertificate 32313753 (-1385) 33132953 (-1402) :=
  RangeCertificate.append (rangeCertificate_of_walk witness41Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness41Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness41Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness41Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness41Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness41Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness41Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness41Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness41Part8) <|
  rangeCertificate_of_walk witness41Part9

theorem chunk42 : RangeCertificate 33132953 (-1402) 33952153 (-777) :=
  RangeCertificate.append (rangeCertificate_of_walk witness42Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness42Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness42Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness42Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness42Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness42Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness42Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness42Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness42Part8) <|
  rangeCertificate_of_walk witness42Part9

theorem chunk43 : RangeCertificate 33952153 (-777) 34771353 1533 :=
  RangeCertificate.append (rangeCertificate_of_walk witness43Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness43Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness43Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness43Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness43Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness43Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness43Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness43Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness43Part8) <|
  rangeCertificate_of_walk witness43Part9

end TernaryGoldbach.Prelim.MuSieve
