/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part000At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part000At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part000At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part000At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part000At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part001At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part001At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part001At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part001At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part001At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part002At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part002At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part002At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part002At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part002At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part003At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part003At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part003At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part003At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part003At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk0 : RangeCertificate 2160534 (-498) 2559778 358 :=
  RangeCertificate.append (rangeCertificate_of_walk witness0Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness0Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness0Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness0Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness0Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness0Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness0Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness0Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness0Part8) <|
  rangeCertificate_of_walk witness0Part9

theorem chunk1 : RangeCertificate 2559778 358 3084786 217 :=
  RangeCertificate.append (rangeCertificate_of_walk witness1Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness1Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness1Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness1Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness1Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness1Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness1Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness1Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness1Part8) <|
  rangeCertificate_of_walk witness1Part9

theorem chunk2 : RangeCertificate 3084786 217 3487438 (-260) :=
  RangeCertificate.append (rangeCertificate_of_walk witness2Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness2Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness2Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness2Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness2Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness2Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness2Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness2Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness2Part8) <|
  rangeCertificate_of_walk witness2Part9

theorem chunk3 : RangeCertificate 3487438 (-260) 4133656 304 :=
  RangeCertificate.append (rangeCertificate_of_walk witness3Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness3Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness3Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness3Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness3Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness3Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness3Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness3Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness3Part8) <|
  rangeCertificate_of_walk witness3Part9

end TernaryGoldbach.Prelim.MuSieve
