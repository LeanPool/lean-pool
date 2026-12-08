/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part120At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part120At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part120At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part120At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part120At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part121At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part121At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part121At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part121At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part121At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part122At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part122At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part122At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part122At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part122At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part123At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part123At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part123At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part123At06

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk120 : RangeCertificate 96986436 1281 97805636 335 :=
  RangeCertificate.append (rangeCertificate_of_walk witness120Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness120Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness120Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness120Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness120Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness120Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness120Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness120Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness120Part8) <|
  rangeCertificate_of_walk witness120Part9

theorem chunk121 : RangeCertificate 97805636 335 98624836 (-84) :=
  RangeCertificate.append (rangeCertificate_of_walk witness121Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness121Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness121Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness121Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness121Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness121Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness121Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness121Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness121Part8) <|
  rangeCertificate_of_walk witness121Part9

theorem chunk122 : RangeCertificate 98624836 (-84) 99444036 1396 :=
  RangeCertificate.append (rangeCertificate_of_walk witness122Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness122Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness122Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness122Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness122Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness122Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness122Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness122Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness122Part8) <|
  rangeCertificate_of_walk witness122Part9

theorem chunk123 : RangeCertificate 99444036 1396 100001092 1951 :=
  RangeCertificate.append (rangeCertificate_of_walk witness123Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness123Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness123Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness123Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness123Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness123Part5) <|
  rangeCertificate_of_walk witness123Part6

end TernaryGoldbach.Prelim.MuSieve
