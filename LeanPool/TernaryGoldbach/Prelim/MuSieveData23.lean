/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part088At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part088At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part088At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part088At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part088At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part089At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part089At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part089At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part089At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part089At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part090At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part090At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part090At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part090At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part090At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part091At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part091At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part091At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part091At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part091At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk88 : RangeCertificate 70772036 (-2211) 71591236 (-2399) :=
  RangeCertificate.append (rangeCertificate_of_walk witness88Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness88Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness88Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness88Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness88Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness88Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness88Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness88Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness88Part8) <|
  rangeCertificate_of_walk witness88Part9

theorem chunk89 : RangeCertificate 71591236 (-2399) 72410436 (-2877) :=
  RangeCertificate.append (rangeCertificate_of_walk witness89Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness89Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness89Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness89Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness89Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness89Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness89Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness89Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness89Part8) <|
  rangeCertificate_of_walk witness89Part9

theorem chunk90 : RangeCertificate 72410436 (-2877) 73229636 (-1974) :=
  RangeCertificate.append (rangeCertificate_of_walk witness90Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness90Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness90Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness90Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness90Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness90Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness90Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness90Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness90Part8) <|
  rangeCertificate_of_walk witness90Part9

theorem chunk91 : RangeCertificate 73229636 (-1974) 74048836 (-2360) :=
  RangeCertificate.append (rangeCertificate_of_walk witness91Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness91Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness91Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness91Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness91Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness91Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness91Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness91Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness91Part8) <|
  rangeCertificate_of_walk witness91Part9

end TernaryGoldbach.Prelim.MuSieve
