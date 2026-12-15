/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part020At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part020At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part020At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part020At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part020At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part021At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part021At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part021At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part021At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part021At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part022At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part022At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part022At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part022At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part022At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part023At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part023At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part023At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part023At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part023At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk20 : RangeCertificate 15286493 532 16105693 838 :=
  RangeCertificate.append (rangeCertificate_of_walk witness20Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness20Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness20Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness20Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness20Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness20Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness20Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness20Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness20Part8) <|
  rangeCertificate_of_walk witness20Part9

theorem chunk21 : RangeCertificate 16105693 838 16924893 (-103) :=
  RangeCertificate.append (rangeCertificate_of_walk witness21Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness21Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness21Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness21Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness21Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness21Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness21Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness21Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness21Part8) <|
  rangeCertificate_of_walk witness21Part9

theorem chunk22 : RangeCertificate 16924893 (-103) 17744093 (-639) :=
  RangeCertificate.append (rangeCertificate_of_walk witness22Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness22Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness22Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness22Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness22Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness22Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness22Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness22Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness22Part8) <|
  rangeCertificate_of_walk witness22Part9

theorem chunk23 : RangeCertificate 17744093 (-639) 18563293 (-160) :=
  RangeCertificate.append (rangeCertificate_of_walk witness23Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness23Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness23Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness23Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness23Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness23Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness23Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness23Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness23Part8) <|
  rangeCertificate_of_walk witness23Part9

end TernaryGoldbach.Prelim.MuSieve
