/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part056At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part056At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part056At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part056At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part056At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part057At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part057At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part057At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part057At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part057At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part058At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part058At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part058At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part058At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part058At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part059At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part059At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part059At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part059At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part059At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk56 : RangeCertificate 44557636 421 45376836 (-1216) :=
  RangeCertificate.append (rangeCertificate_of_walk witness56Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness56Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness56Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness56Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness56Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness56Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness56Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness56Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness56Part8) <|
  rangeCertificate_of_walk witness56Part9

theorem chunk57 : RangeCertificate 45376836 (-1216) 46196036 (-1353) :=
  RangeCertificate.append (rangeCertificate_of_walk witness57Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness57Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness57Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness57Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness57Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness57Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness57Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness57Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness57Part8) <|
  rangeCertificate_of_walk witness57Part9

theorem chunk58 : RangeCertificate 46196036 (-1353) 47015236 (-768) :=
  RangeCertificate.append (rangeCertificate_of_walk witness58Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness58Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness58Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness58Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness58Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness58Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness58Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness58Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness58Part8) <|
  rangeCertificate_of_walk witness58Part9

theorem chunk59 : RangeCertificate 47015236 (-768) 47834436 (-876) :=
  RangeCertificate.append (rangeCertificate_of_walk witness59Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness59Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness59Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness59Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness59Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness59Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness59Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness59Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness59Part8) <|
  rangeCertificate_of_walk witness59Part9

end TernaryGoldbach.Prelim.MuSieve
