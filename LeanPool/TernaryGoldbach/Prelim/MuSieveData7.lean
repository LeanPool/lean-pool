/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part024At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part024At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part024At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part024At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part024At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part025At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part025At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part025At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part025At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part025At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part026At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part026At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part026At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part026At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part026At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part027At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part027At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part027At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part027At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part027At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk24 : RangeCertificate 18563293 (-160) 19382493 (-593) :=
  RangeCertificate.append (rangeCertificate_of_walk witness24Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness24Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness24Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness24Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness24Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness24Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness24Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness24Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness24Part8) <|
  rangeCertificate_of_walk witness24Part9

theorem chunk25 : RangeCertificate 19382493 (-593) 20201693 (-813) :=
  RangeCertificate.append (rangeCertificate_of_walk witness25Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness25Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness25Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness25Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness25Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness25Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness25Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness25Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness25Part8) <|
  rangeCertificate_of_walk witness25Part9

theorem chunk26 : RangeCertificate 20201693 (-813) 21020893 (-344) :=
  RangeCertificate.append (rangeCertificate_of_walk witness26Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness26Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness26Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness26Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness26Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness26Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness26Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness26Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness26Part8) <|
  rangeCertificate_of_walk witness26Part9

theorem chunk27 : RangeCertificate 21020893 (-344) 21840093 (-161) :=
  RangeCertificate.append (rangeCertificate_of_walk witness27Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness27Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness27Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness27Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness27Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness27Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness27Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness27Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness27Part8) <|
  rangeCertificate_of_walk witness27Part9

end TernaryGoldbach.Prelim.MuSieve
