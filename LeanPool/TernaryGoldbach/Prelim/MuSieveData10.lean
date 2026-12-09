/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part036At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part036At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part036At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part036At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part036At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part037At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part037At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part037At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part037At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part037At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part038At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part038At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part038At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part038At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part038At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part039At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part039At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part039At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part039At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part039At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk36 : RangeCertificate 28393693 (-482) 29212893 141 :=
  RangeCertificate.append (rangeCertificate_of_walk witness36Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness36Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness36Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness36Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness36Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness36Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness36Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness36Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness36Part8) <|
  rangeCertificate_of_walk witness36Part9

theorem chunk37 : RangeCertificate 29212893 141 30032093 (-1267) :=
  RangeCertificate.append (rangeCertificate_of_walk witness37Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness37Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness37Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness37Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness37Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness37Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness37Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness37Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness37Part8) <|
  rangeCertificate_of_walk witness37Part9

theorem chunk38 : RangeCertificate 30032093 (-1267) 30802002 (-2407) :=
  RangeCertificate.append (rangeCertificate_of_walk witness38Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness38Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness38Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness38Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness38Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness38Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness38Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness38Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness38Part8) <|
  rangeCertificate_of_walk witness38Part9

theorem chunk39 : RangeCertificate 30802002 (-2407) 31494553 (-999) :=
  RangeCertificate.append (rangeCertificate_of_walk witness39Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness39Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness39Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness39Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness39Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness39Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness39Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness39Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness39Part8) <|
  rangeCertificate_of_walk witness39Part9

end TernaryGoldbach.Prelim.MuSieve
