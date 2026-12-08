/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part032At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part032At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part032At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part032At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part032At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part033At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part033At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part033At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part033At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part033At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part034At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part034At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part034At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part034At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part034At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part035At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part035At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part035At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part035At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part035At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk32 : RangeCertificate 25116893 451 25936093 952 :=
  RangeCertificate.append (rangeCertificate_of_walk witness32Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness32Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness32Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness32Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness32Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness32Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness32Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness32Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness32Part8) <|
  rangeCertificate_of_walk witness32Part9

theorem chunk33 : RangeCertificate 25936093 952 26755293 687 :=
  RangeCertificate.append (rangeCertificate_of_walk witness33Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness33Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness33Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness33Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness33Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness33Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness33Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness33Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness33Part8) <|
  rangeCertificate_of_walk witness33Part9

theorem chunk34 : RangeCertificate 26755293 687 27574493 220 :=
  RangeCertificate.append (rangeCertificate_of_walk witness34Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness34Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness34Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness34Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness34Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness34Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness34Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness34Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness34Part8) <|
  rangeCertificate_of_walk witness34Part9

theorem chunk35 : RangeCertificate 27574493 220 28393693 (-482) :=
  RangeCertificate.append (rangeCertificate_of_walk witness35Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness35Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness35Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness35Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness35Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness35Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness35Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness35Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness35Part8) <|
  rangeCertificate_of_walk witness35Part9

end TernaryGoldbach.Prelim.MuSieve
