/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part104At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part104At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part104At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part104At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part104At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part105At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part105At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part105At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part105At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part105At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part106At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part106At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part106At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part106At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part106At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part107At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part107At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part107At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part107At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part107At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk104 : RangeCertificate 83879236 63 84698436 848 :=
  RangeCertificate.append (rangeCertificate_of_walk witness104Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness104Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness104Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness104Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness104Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness104Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness104Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness104Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness104Part8) <|
  rangeCertificate_of_walk witness104Part9

theorem chunk105 : RangeCertificate 84698436 848 85517636 1113 :=
  RangeCertificate.append (rangeCertificate_of_walk witness105Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness105Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness105Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness105Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness105Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness105Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness105Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness105Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness105Part8) <|
  rangeCertificate_of_walk witness105Part9

theorem chunk106 : RangeCertificate 85517636 1113 86336836 260 :=
  RangeCertificate.append (rangeCertificate_of_walk witness106Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness106Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness106Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness106Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness106Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness106Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness106Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness106Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness106Part8) <|
  rangeCertificate_of_walk witness106Part9

theorem chunk107 : RangeCertificate 86336836 260 87156036 600 :=
  RangeCertificate.append (rangeCertificate_of_walk witness107Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness107Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness107Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness107Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness107Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness107Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness107Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness107Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness107Part8) <|
  rangeCertificate_of_walk witness107Part9

end TernaryGoldbach.Prelim.MuSieve
