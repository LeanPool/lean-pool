/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part028At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part028At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part028At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part028At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part028At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part029At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part029At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part029At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part029At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part029At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part030At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part030At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part030At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part030At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part030At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part031At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part031At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part031At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part031At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part031At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk28 : RangeCertificate 21840093 (-161) 22659293 500 :=
  RangeCertificate.append (rangeCertificate_of_walk witness28Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness28Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness28Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness28Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness28Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness28Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness28Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness28Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness28Part8) <|
  rangeCertificate_of_walk witness28Part9

theorem chunk29 : RangeCertificate 22659293 500 23478493 175 :=
  RangeCertificate.append (rangeCertificate_of_walk witness29Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness29Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness29Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness29Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness29Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness29Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness29Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness29Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness29Part8) <|
  rangeCertificate_of_walk witness29Part9

theorem chunk30 : RangeCertificate 23478493 175 24297693 213 :=
  RangeCertificate.append (rangeCertificate_of_walk witness30Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness30Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness30Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness30Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness30Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness30Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness30Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness30Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness30Part8) <|
  rangeCertificate_of_walk witness30Part9

theorem chunk31 : RangeCertificate 24297693 213 25116893 451 :=
  RangeCertificate.append (rangeCertificate_of_walk witness31Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness31Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness31Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness31Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness31Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness31Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness31Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness31Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness31Part8) <|
  rangeCertificate_of_walk witness31Part9

end TernaryGoldbach.Prelim.MuSieve
