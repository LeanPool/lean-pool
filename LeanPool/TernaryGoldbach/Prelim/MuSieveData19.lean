/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part072At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part072At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part072At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part072At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part072At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part073At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part073At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part073At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part073At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part073At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part074At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part074At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part074At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part074At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part074At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part075At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part075At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part075At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part075At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part075At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk72 : RangeCertificate 57664836 180 58484036 385 :=
  RangeCertificate.append (rangeCertificate_of_walk witness72Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness72Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness72Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness72Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness72Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness72Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness72Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness72Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness72Part8) <|
  rangeCertificate_of_walk witness72Part9

theorem chunk73 : RangeCertificate 58484036 385 59303236 38 :=
  RangeCertificate.append (rangeCertificate_of_walk witness73Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness73Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness73Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness73Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness73Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness73Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness73Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness73Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness73Part8) <|
  rangeCertificate_of_walk witness73Part9

theorem chunk74 : RangeCertificate 59303236 38 60122436 1672 :=
  RangeCertificate.append (rangeCertificate_of_walk witness74Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness74Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness74Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness74Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness74Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness74Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness74Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness74Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness74Part8) <|
  rangeCertificate_of_walk witness74Part9

theorem chunk75 : RangeCertificate 60122436 1672 60941636 1379 :=
  RangeCertificate.append (rangeCertificate_of_walk witness75Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness75Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness75Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness75Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness75Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness75Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness75Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness75Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness75Part8) <|
  rangeCertificate_of_walk witness75Part9

end TernaryGoldbach.Prelim.MuSieve
