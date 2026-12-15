/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part012At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part012At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part012At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part012At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part012At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part013At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part013At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part013At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part013At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part013At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part014At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part014At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part014At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part014At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part014At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part015At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part015At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part015At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part015At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part015At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk12 : RangeCertificate 9238877 (-386) 10007948 1043 :=
  RangeCertificate.append (rangeCertificate_of_walk witness12Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness12Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness12Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness12Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness12Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness12Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness12Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness12Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness12Part8) <|
  rangeCertificate_of_walk witness12Part9

theorem chunk13 : RangeCertificate 10007948 1043 10554112 800 :=
  RangeCertificate.append (rangeCertificate_of_walk witness13Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness13Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness13Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness13Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness13Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness13Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness13Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness13Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness13Part8) <|
  rangeCertificate_of_walk witness13Part9

theorem chunk14 : RangeCertificate 10554112 800 11365496 (-241) :=
  RangeCertificate.append (rangeCertificate_of_walk witness14Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness14Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness14Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness14Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness14Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness14Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness14Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness14Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness14Part8) <|
  rangeCertificate_of_walk witness14Part9

theorem chunk15 : RangeCertificate 11365496 (-241) 12184696 (-646) :=
  RangeCertificate.append (rangeCertificate_of_walk witness15Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness15Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness15Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness15Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness15Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness15Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness15Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness15Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness15Part8) <|
  rangeCertificate_of_walk witness15Part9

end TernaryGoldbach.Prelim.MuSieve
