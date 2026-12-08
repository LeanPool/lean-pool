/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part096At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part096At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part096At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part096At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part096At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part097At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part097At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part097At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part097At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part097At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part098At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part098At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part098At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part098At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part098At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part099At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part099At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part099At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part099At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part099At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk96 : RangeCertificate 77325636 (-2201) 78144836 (-437) :=
  RangeCertificate.append (rangeCertificate_of_walk witness96Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness96Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness96Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness96Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness96Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness96Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness96Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness96Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness96Part8) <|
  rangeCertificate_of_walk witness96Part9

theorem chunk97 : RangeCertificate 78144836 (-437) 78964036 40 :=
  RangeCertificate.append (rangeCertificate_of_walk witness97Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness97Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness97Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness97Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness97Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness97Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness97Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness97Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness97Part8) <|
  rangeCertificate_of_walk witness97Part9

theorem chunk98 : RangeCertificate 78964036 40 79783236 784 :=
  RangeCertificate.append (rangeCertificate_of_walk witness98Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness98Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness98Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness98Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness98Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness98Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness98Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness98Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness98Part8) <|
  rangeCertificate_of_walk witness98Part9

theorem chunk99 : RangeCertificate 79783236 784 80602436 745 :=
  RangeCertificate.append (rangeCertificate_of_walk witness99Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness99Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness99Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness99Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness99Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness99Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness99Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness99Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness99Part8) <|
  rangeCertificate_of_walk witness99Part9

end TernaryGoldbach.Prelim.MuSieve
