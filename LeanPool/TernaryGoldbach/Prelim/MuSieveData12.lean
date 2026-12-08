/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part044At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part044At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part044At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part044At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part044At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part045At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part045At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part045At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part045At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part045At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part046At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part046At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part046At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part046At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part046At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part047At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part047At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part047At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part047At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part047At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk44 : RangeCertificate 34771353 1533 35565272 2066 :=
  RangeCertificate.append (rangeCertificate_of_walk witness44Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness44Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness44Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness44Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness44Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness44Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness44Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness44Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness44Part8) <|
  rangeCertificate_of_walk witness44Part9

theorem chunk45 : RangeCertificate 35565272 2066 36375508 1285 :=
  RangeCertificate.append (rangeCertificate_of_walk witness45Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness45Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness45Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness45Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness45Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness45Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness45Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness45Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness45Part8) <|
  rangeCertificate_of_walk witness45Part9

theorem chunk46 : RangeCertificate 36375508 1285 37187033 1947 :=
  RangeCertificate.append (rangeCertificate_of_walk witness46Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness46Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness46Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness46Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness46Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness46Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness46Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness46Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness46Part8) <|
  rangeCertificate_of_walk witness46Part9

theorem chunk47 : RangeCertificate 37187033 1947 38004036 1867 :=
  RangeCertificate.append (rangeCertificate_of_walk witness47Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness47Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness47Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness47Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness47Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness47Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness47Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness47Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness47Part8) <|
  rangeCertificate_of_walk witness47Part9

end TernaryGoldbach.Prelim.MuSieve
