/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part116At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part116At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part116At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part116At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part116At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part117At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part117At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part117At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part117At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part117At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part118At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part118At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part118At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part118At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part118At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part119At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part119At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part119At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part119At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part119At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk116 : RangeCertificate 93709636 2525 94528836 1787 :=
  RangeCertificate.append (rangeCertificate_of_walk witness116Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness116Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness116Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness116Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness116Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness116Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness116Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness116Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness116Part8) <|
  rangeCertificate_of_walk witness116Part9

theorem chunk117 : RangeCertificate 94528836 1787 95348036 1270 :=
  RangeCertificate.append (rangeCertificate_of_walk witness117Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness117Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness117Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness117Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness117Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness117Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness117Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness117Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness117Part8) <|
  rangeCertificate_of_walk witness117Part9

theorem chunk118 : RangeCertificate 95348036 1270 96167236 995 :=
  RangeCertificate.append (rangeCertificate_of_walk witness118Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness118Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness118Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness118Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness118Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness118Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness118Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness118Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness118Part8) <|
  rangeCertificate_of_walk witness118Part9

theorem chunk119 : RangeCertificate 96167236 995 96986436 1281 :=
  RangeCertificate.append (rangeCertificate_of_walk witness119Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness119Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness119Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness119Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness119Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness119Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness119Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness119Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness119Part8) <|
  rangeCertificate_of_walk witness119Part9

end TernaryGoldbach.Prelim.MuSieve
