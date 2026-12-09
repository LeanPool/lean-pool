/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part084At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part084At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part084At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part084At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part084At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part085At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part085At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part085At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part085At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part085At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part086At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part086At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part086At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part086At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part086At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part087At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part087At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part087At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part087At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part087At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk84 : RangeCertificate 67495236 (-627) 68314436 (-368) :=
  RangeCertificate.append (rangeCertificate_of_walk witness84Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness84Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness84Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness84Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness84Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness84Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness84Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness84Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness84Part8) <|
  rangeCertificate_of_walk witness84Part9

theorem chunk85 : RangeCertificate 68314436 (-368) 69133636 (-644) :=
  RangeCertificate.append (rangeCertificate_of_walk witness85Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness85Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness85Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness85Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness85Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness85Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness85Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness85Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness85Part8) <|
  rangeCertificate_of_walk witness85Part9

theorem chunk86 : RangeCertificate 69133636 (-644) 69952836 (-1701) :=
  RangeCertificate.append (rangeCertificate_of_walk witness86Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness86Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness86Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness86Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness86Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness86Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness86Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness86Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness86Part8) <|
  rangeCertificate_of_walk witness86Part9

theorem chunk87 : RangeCertificate 69952836 (-1701) 70772036 (-2211) :=
  RangeCertificate.append (rangeCertificate_of_walk witness87Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness87Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness87Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness87Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness87Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness87Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness87Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness87Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness87Part8) <|
  rangeCertificate_of_walk witness87Part9

end TernaryGoldbach.Prelim.MuSieve
