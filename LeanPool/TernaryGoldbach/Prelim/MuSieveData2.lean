/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part004At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part004At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part004At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part004At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part004At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part005At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part005At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part005At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part005At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part005At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part006At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part006At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part006At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part006At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part006At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part007At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part007At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part007At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part007At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part007At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk4 : RangeCertificate 4133656 304 4696573 (-59) :=
  RangeCertificate.append (rangeCertificate_of_walk witness4Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness4Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness4Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness4Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness4Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness4Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness4Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness4Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness4Part8) <|
  rangeCertificate_of_walk witness4Part9

theorem chunk5 : RangeCertificate 4696573 (-59) 5244876 (-606) :=
  RangeCertificate.append (rangeCertificate_of_walk witness5Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness5Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness5Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness5Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness5Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness5Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness5Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness5Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness5Part8) <|
  rangeCertificate_of_walk witness5Part9

theorem chunk6 : RangeCertificate 5244876 (-606) 5799245 462 :=
  RangeCertificate.append (rangeCertificate_of_walk witness6Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness6Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness6Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness6Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness6Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness6Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness6Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness6Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness6Part8) <|
  rangeCertificate_of_walk witness6Part9

theorem chunk7 : RangeCertificate 5799245 462 6466754 931 :=
  RangeCertificate.append (rangeCertificate_of_walk witness7Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness7Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness7Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness7Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness7Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness7Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness7Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness7Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness7Part8) <|
  rangeCertificate_of_walk witness7Part9

end TernaryGoldbach.Prelim.MuSieve
