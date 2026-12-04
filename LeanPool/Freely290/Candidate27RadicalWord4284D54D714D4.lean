/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm054
public import LeanPool.Freely290.Candidate27NormalizedNorm714
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 4284 d54 d714 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 4284 d 54 d 714 d 4 criterion. -/
def candidate27RadicalWord4284D54D714D4Criterion :=
  ((packedCandidate27OrdinaryCriterion054.union packedCandidate27OrdinaryCriterion714
        (P := 4284) (by decide) (by decide)).union
    candidate27OrdinaryCriterion004 (P := 4284) (by decide) (by decide))
private def candidate27RadicalWord4284D54D714D4Part0 :=
  freelyPackedNat%[
      0x8040201008040201008040201008,
      0x0402010080402010080402010080402010080402010080402010080402010080,
      0x4020100804020100804020100804020100804020100804020100804020100804,
      0x0201008040201008040201008040201008040201008040201008040201008040,
      0x2010080402010080402010080402010080402010080402010080402010080402,
      0x0100804020100804020100804020100804020100804020100804020100804020,
      0x1008040201008040201008040201008040201008040201008040201008040201,
      0x0080402010080402010080402010080402010080402010080402010080402010,
      0x0804020100804020100804020100804020100804020100804020100804020100,
      0x8040201008040201008040201008040201008040201008040201008040201008,
      0x0402010080402010080402010080402010080402010080402010080402010080,
      0x4020100804020100804020100804020100804020100804020100804020100804,
      0x0201008040201008040201008040201008040201008040201008040201008040,
      0x2010080402010080402010080402010080402010080402010080402010080402,
      0x0100804020100804020100804020100804020100804020100804020100804020,
      0x1008040201008040201008040201008040201008040201008040201008040201,
      0x0080402010080402010080402010080402010080402010080402010080402010,
      0x0804020100804020100804020100804020100804020100804020100804020100,
      0x8040201008040201008040201008040201008040201008040201008040201008,
      0x0402010080402010080402010080402010080402010080402010080402010080,
      0x4020100804020100804020100804020100804020100804020100804020100804,
      0x0201008040201008040201008040201008040201008040201008040201008040,
      0x2010080402010080402010080402010080402010080402010080402010080402,
      0x0100804020100804020100804020100804020100804020100804020100804020,
      0x1008040201008040201008040201008040201008040201008040201008040201,
      0x0080402010080402010080402010080402010080402010080402010080402010,
      0x0804020100804020100804020100804020100804020100804020100804020100,
      0x8040201008040201008040201008040201008040201008040201008040201008,
      0x0402010080402010080402010080402010080402010080402010080402010080,
      0x4020100804020100804020100804020100804020100804020100804020100804,
      0x0201008040201008040201008040201008040201008040201008040201008040,
      0x2010080402010080402010080402010080402010080402010080402010080402,
      0x0100804020100804020100804020100804020100804020100804020100804020,
      0x1008040201008040201008040201008040201008040201008040201008040201
    ]
private theorem candidate27RadicalWord4284D54D714D4Part0Valid (r : Fin 8568) :
    candidate27RadicalWord4284D54D714D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion054.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord4284D54D714D4Part0) (small :=
      candidate27NormalizedNorm054Word) (width := 9) (limit := 8568) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm054Valid r.val
private def candidate27RadicalWord4284D54D714D4Part1 :=
  freelyPackedNat%[
      0x20004100a0420c000060920240940,
      0x00480c101028028104841224005124008008200840820a091000489283401000,
      0x20805021060000304901204a0002406080814014082420912002892004004100,
      0x4204105048800244941a00800104028108300001824809025000120304040a00,
      0xa04121048900144900200208021020828244001224a0d0040008201408418000,
      0x0c124048128000901820205005020908244800a2480100104010810414122000,
      0x9125068020004100a0420c00006092024094000480c101028028104841224005,
      0x124008008200840820a09100048928340100020805021060000304901204a000,
      0x24060808140140824209120028920040041004204105048800244941a0080010,
      0x4028108300001824809025000120304040a00a04121048900144900200208021,
      0x020828244001224a0d00400082014084180000c1240481280009018202050050,
      0x20908244800a24801001040108104141220009125068020004100a0420c00006,
      0x092024094000480c101028028104841224005124008008200840820a09100048,
      0x928340100020805021060000304901204a000240608081401408242091200289,
      0x20040041004204105048800244941a0080010402810830000182480902500012,
      0x0304040a00a04121048900144900200208021020828244001224a0d004000820,
      0x14084180000c124048128000901820205005020908244800a248010010401081,
      0x04141220009125068020004100a0420c00006092024094000480c10102802810,
      0x4841224005124008008200840820a09100048928340100020805021060000304,
      0x901204a000240608081401408242091200289200400410042041050488002449,
      0x41a00800104028108300001824809025000120304040a00a0412104890014490,
      0x0200208021020828244001224a0d00400082014084180000c124048128000901,
      0x820205005020908244800a24801001040108104141220009125068020004100a,
      0x0420c00006092024094000480c10102802810484122400512400800820084082,
      0x0a09100048928340100020805021060000304901204a00024060808140140824,
      0x209120028920040041004204105048800244941a008001040281083000018248,
      0x09025000120304040a00a04121048900144900200208021020828244001224a0,
      0xd00400082014084180000c124048128000901820205005020908244800a24801,
      0x001040108104141220009125068020004100a0420c00006092024094000480c1,
      0x01028028104841224005124008008200840820a0910004892834010002080502,
      0x1060000304901204a00024060808140140824209120028920040041004204105,
      0x048800244941a00800104028108300001824809025000120304040a00a041210,
      0x48900144900200208021020828244001224a0d00400082014084180000c12404,
      0x8128000901820205005020908244800a24801001040108104141220009125068
    ]
private theorem candidate27RadicalWord4284D54D714D4Part1Valid (r : Fin 8568) :
    candidate27RadicalWord4284D54D714D4Part1.testBit r.val =
      packedCandidate27OrdinaryCriterion714.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord4284D54D714D4Part1) (small :=
      candidate27NormalizedNorm714Word) (width := 357) (limit := 8568) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm714Valid r.val
private def candidate27RadicalWord4284D54D714D4Part2 :=
  freelyPackedNat%[
      0x999999999999999999999999999999,
      33 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord4284D54D714D4Part2Valid (r : Fin 8568) :
    candidate27RadicalWord4284D54D714D4Part2.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord4284D54D714D4Part2) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 8568) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 4284 d 54 d 714 d 4 doubled. -/
def candidate27RadicalWord4284D54D714D4Doubled :=
  freelyPackedNat%[
      0x9b99ddb99b9dbddb999f99f9bd99d9,
      0x9ddb9d9999f9bb999d9d9bbd99d9fdb99999bd9bd99b9bd9b999d99f9bd99999,
      0xf9b9d9b99f9b99b9d9d9b9db999fdbf99999d9bd99bdbd9bb99b99f9bd99d99d,
      0xdb9d99d9d9b99bdd9d9b999999ddbb9999bd9b999bd9d9bbd9999f9b9d9d9bd9,
      0xb9d9b99d9b999dd9d9b99b999f9bb99b9bddb99bbdbddb9d9999f9bd99d99d9b,
      0x9d9bd9d9bb99999d9bb9b9d9ddbb9999bddb99bbd9d9b999d99d9b9d9d9bf9b9,
      0x99bd9f9bb999d9d9b9db9d9d9bf99b9bd9bd999d9ddb999b99f9b9d9d9bfdb9d,
      0x9bd9d9b99b999d9bb9b999d9bd99b9bd9b999b99ddbb99f99d9b9d999bddb999,
      0xbd9f9b999d99d9bbdb999f9bb99b99d9bd999dbddb9d9d99d9bdd9d9bd9b9999,
      0xd9f9b99b999d9bbd9999fdb999b9bddbd9b99bddbb99d99d9bdd999bd9b999b9,
      0x9f9bb9bdd9d9bbdb9d9ddb999b99d9bd99999ddbbd9d99f9b999999f9b9d99d9,
      0xf9b99bdd9d9bbd9999d9bd99999ddbd9bb99d9bbd9f99f9b9d999bddb9d9999f,
      0x9bb9bd99d9b9d99d9d9bb99b99ddbd9bbd9ddbbd9999d9b999d99f9b999999d9,
      0xbb9bd99d9bb999d9f9bf9999bddb99b9dbd9bbd9f99d9bd99d99fdb999b99f9b,
      0xb99d99d9b9db9d9ddbd9999bddbd9b999d9b9d9b99d9b999999fdb999bd9d9bb,
      0x9b9d9d9b99b9d9f9bd99999ddb99b99bd9bb99b99f9bdd999bfdb9d99d9d9bb9,
      0x9d99d9b9999d9fdbd99b99d9b999b9bddb9d9b99d9bdd999bfdb999999d9b999,
      0x9d9d9bb99999fdbf99b99ddb99b9dbddb999f99f9bd99d99ddb9d9999f9bb999,
      0xd9d9bbd99d9fdb99999bd9bd99b9bd9b999d99f9bd99999f9b9d9b99f9b99b9d,
      0x9d9b9db999fdbf99999d9bd99bdbd9bb99b99f9bd99d99ddb9d99d9d9b99bdd9,
      0xd9b999999ddbb9999bd9b999bd9d9bbd9999f9b9d9d9bd9b9d9b99d9b999dd9d,
      0x9b99b999f9bb99b9bddb99bbdbddb9d9999f9bd99d99d9b9d9bd9d9bb99999d9,
      0xbb9b9d9ddbb9999bddb99bbd9d9b999d99d9b9d9d9bf9b999bd9f9bb999d9d9b,
      0x9db9d9d9bf99b9bd9bd999d9ddb999b99f9b9d9d9bfdb9d9bd9d9b99b999d9bb,
      0x9b999d9bd99b9bd9b999b99ddbb99f99d9b9d999bddb999bd9f9b999d99d9bbd,
      0xb999f9bb99b99d9bd999dbddb9d9d99d9bdd9d9bd9b9999d9f9b99b999d9bbd9,
      0x999fdb999b9bddbd9b99bddbb99d99d9bdd999bd9b999b99f9bb9bdd9d9bbdb9,
      0xd9ddb999b99d9bd99999ddbbd9d99f9b999999f9b9d99d9f9b99bdd9d9bbd999,
      0x9d9bd99999ddbd9bb99d9bbd9f99f9b9d999bddb9d9999f9bb9bd99d9b9d99d9,
      0xd9bb99b99ddbd9bbd9ddbbd9999d9b999d99f9b999999d9bb9bd99d9bb999d9f,
      0x9bf9999bddb99b9dbd9bbd9f99d9bd99d99fdb999b99f9bb99d99d9b9db9d9dd,
      0xbd9999bddbd9b999d9b9d9b99d9b999999fdb999bd9d9bb9b9d9d9b99b9d9f9b,
      0xd99999ddb99b99bd9bb99b99f9bdd999bfdb9d99d9d9bb99d99d9b9999d9fdbd,
      0x99b99d9b999b9bddb9d9b99d9bdd999bfdb999999d9b9999d9d9bb99999fdbf9
    ]
theorem candidate27RadicalWord4284D54D714D4Values (r : Fin 8568) :
    candidate27RadicalWord4284D54D714D4Doubled.testBit r.val =
      candidate27RadicalWord4284D54D714D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord4284D54D714D4Doubled =
          candidate27RadicalWord4284D54D714D4Part0 |||
              candidate27RadicalWord4284D54D714D4Part1 |||
            candidate27RadicalWord4284D54D714D4Part2
        by decide +kernel,
      Nat.testBit_or, Nat.testBit_or, candidate27RadicalWord4284D54D714D4Part0Valid r,
      candidate27RadicalWord4284D54D714D4Part1Valid r,
      candidate27RadicalWord4284D54D714D4Part2Valid r];
    rfl
private def candidate27RadicalWord4284D54D714D4Except4 :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
      16 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private theorem candidate27RadicalWord4284D54D714D4Except4Valid (r : Fin 4284) :
    candidate27RadicalWord4284D54D714D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord4284D54D714D4Except4) (small :=
      0xe) (width := 4) (limit := 4284) (by decide) (by decide +kernel)
      (by decide +kernel) r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
private def candidate27RadicalWord4284D54D714D4Except9 :=
  freelyPackedNat%[
      0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff,
      0x7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7,
      0xfbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7f,
      0xbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fb,
      0xfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbf,
      0xdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfd,
      0xfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdf,
      0xeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe,
      0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfef,
      0xf7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff,
      0x7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7,
      0xfbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7f,
      0xbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fb,
      0xfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbf,
      0xdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfd,
      0xfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdf,
      0xeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
    ]
private theorem candidate27RadicalWord4284D54D714D4Except9Valid (r : Fin 4284) :
    candidate27RadicalWord4284D54D714D4Except9.testBit r.val = decide (r.val % 9 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord4284D54D714D4Except9) (small :=
      0x1fe) (width := 9) (limit := 4284) (by decide) (by decide +kernel)
      (by decide +kernel) r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 9, (0x1fe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 9, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 4284 d 54 d 714 d 4 required. -/
def candidate27RadicalWord4284D54D714D4Required :=
  freelyPackedNat%[
      0xee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee,
      0x6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6,
      0xeaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6e,
      0xaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6ea,
      0xeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eae,
      0xceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaec,
      0xeeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaece,
      0xeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaecee,
      0xee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceee,
      0xe6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee,
      0x6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6,
      0xeaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6e,
      0xaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6ea,
      0xeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eae,
      0xceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaec,
      0xeeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaece,
      0xeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaeceeee6eaecee
    ]
theorem candidate27RadicalWord4284D54D714D4Guard (r : Fin 4284) :
    candidate27RadicalWord4284D54D714D4Required.testBit r.val =
      (decide (r.val % 4 ≠ 0) && decide (r.val % 9 ≠ 0)) :=
  by
  rw [show
      candidate27RadicalWord4284D54D714D4Required =
        candidate27RadicalWord4284D54D714D4Except4 &&&
          candidate27RadicalWord4284D54D714D4Except9
      by decide +kernel,
    Nat.testBit_and, candidate27RadicalWord4284D54D714D4Except4Valid r,
    candidate27RadicalWord4284D54D714D4Except9Valid r]

end Freely290
