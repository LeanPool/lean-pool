/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part108At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part108At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part108At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part108At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part108At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part109At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part109At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part109At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part109At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part109At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part110At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part110At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part110At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part110At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part110At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part111At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part111At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part111At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part111At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part111At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk108 : RangeCertificate 87156036 600 87975236 744 :=
  RangeCertificate.append (rangeCertificate_of_walk witness108Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness108Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness108Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness108Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness108Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness108Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness108Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness108Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness108Part8) <|
  rangeCertificate_of_walk witness108Part9

theorem chunk109 : RangeCertificate 87975236 744 88794436 (-43) :=
  RangeCertificate.append (rangeCertificate_of_walk witness109Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness109Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness109Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness109Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness109Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness109Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness109Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness109Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness109Part8) <|
  rangeCertificate_of_walk witness109Part9

theorem chunk110 : RangeCertificate 88794436 (-43) 89613636 985 :=
  RangeCertificate.append (rangeCertificate_of_walk witness110Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness110Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness110Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness110Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness110Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness110Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness110Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness110Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness110Part8) <|
  rangeCertificate_of_walk witness110Part9

theorem chunk111 : RangeCertificate 89613636 985 90432836 1857 :=
  RangeCertificate.append (rangeCertificate_of_walk witness111Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness111Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness111Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness111Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness111Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness111Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness111Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness111Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness111Part8) <|
  rangeCertificate_of_walk witness111Part9

end TernaryGoldbach.Prelim.MuSieve
