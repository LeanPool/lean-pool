/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part008At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part008At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part008At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part008At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part008At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part009At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part009At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part009At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part009At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part009At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part010At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part010At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part010At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part010At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part010At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part011At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part011At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part011At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part011At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part011At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk8 : RangeCertificate 6466754 931 7029704 (-326) :=
  RangeCertificate.append (rangeCertificate_of_walk witness8Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness8Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness8Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness8Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness8Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness8Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness8Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness8Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness8Part8) <|
  rangeCertificate_of_walk witness8Part9

theorem chunk9 : RangeCertificate 7029704 (-326) 7655882 (-228) :=
  RangeCertificate.append (rangeCertificate_of_walk witness9Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness9Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness9Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness9Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness9Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness9Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness9Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness9Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness9Part8) <|
  rangeCertificate_of_walk witness9Part9

theorem chunk10 : RangeCertificate 7655882 (-228) 8475082 199 :=
  RangeCertificate.append (rangeCertificate_of_walk witness10Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness10Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness10Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness10Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness10Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness10Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness10Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness10Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness10Part8) <|
  rangeCertificate_of_walk witness10Part9

theorem chunk11 : RangeCertificate 8475082 199 9238877 (-386) :=
  RangeCertificate.append (rangeCertificate_of_walk witness11Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness11Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness11Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness11Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness11Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness11Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness11Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness11Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness11Part8) <|
  rangeCertificate_of_walk witness11Part9

end TernaryGoldbach.Prelim.MuSieve
