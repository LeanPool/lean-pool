/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part060At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part060At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part060At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part060At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part060At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part061At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part061At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part061At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part061At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part061At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part062At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part062At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part062At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part062At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part062At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part063At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part063At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part063At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part063At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part063At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk60 : RangeCertificate 47834436 (-876) 48653636 144 :=
  RangeCertificate.append (rangeCertificate_of_walk witness60Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness60Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness60Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness60Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness60Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness60Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness60Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness60Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness60Part8) <|
  rangeCertificate_of_walk witness60Part9

theorem chunk61 : RangeCertificate 48653636 144 49472836 (-194) :=
  RangeCertificate.append (rangeCertificate_of_walk witness61Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness61Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness61Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness61Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness61Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness61Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness61Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness61Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness61Part8) <|
  rangeCertificate_of_walk witness61Part9

theorem chunk62 : RangeCertificate 49472836 (-194) 50292036 (-630) :=
  RangeCertificate.append (rangeCertificate_of_walk witness62Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness62Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness62Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness62Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness62Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness62Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness62Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness62Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness62Part8) <|
  rangeCertificate_of_walk witness62Part9

theorem chunk63 : RangeCertificate 50292036 (-630) 51111236 (-808) :=
  RangeCertificate.append (rangeCertificate_of_walk witness63Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness63Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness63Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness63Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness63Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness63Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness63Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness63Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness63Part8) <|
  rangeCertificate_of_walk witness63Part9

end TernaryGoldbach.Prelim.MuSieve
