/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part064At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part064At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part064At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part064At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part064At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part065At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part065At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part065At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part065At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part065At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part066At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part066At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part066At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part066At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part066At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part067At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part067At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part067At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part067At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part067At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk64 : RangeCertificate 51111236 (-808) 51930436 (-1233) :=
  RangeCertificate.append (rangeCertificate_of_walk witness64Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness64Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness64Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness64Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness64Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness64Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness64Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness64Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness64Part8) <|
  rangeCertificate_of_walk witness64Part9

theorem chunk65 : RangeCertificate 51930436 (-1233) 52749636 (-833) :=
  RangeCertificate.append (rangeCertificate_of_walk witness65Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness65Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness65Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness65Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness65Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness65Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness65Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness65Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness65Part8) <|
  rangeCertificate_of_walk witness65Part9

theorem chunk66 : RangeCertificate 52749636 (-833) 53568836 (-272) :=
  RangeCertificate.append (rangeCertificate_of_walk witness66Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness66Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness66Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness66Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness66Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness66Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness66Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness66Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness66Part8) <|
  rangeCertificate_of_walk witness66Part9

theorem chunk67 : RangeCertificate 53568836 (-272) 54388036 729 :=
  RangeCertificate.append (rangeCertificate_of_walk witness67Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness67Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness67Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness67Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness67Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness67Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness67Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness67Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness67Part8) <|
  rangeCertificate_of_walk witness67Part9

end TernaryGoldbach.Prelim.MuSieve
