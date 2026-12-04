/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm714
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 1428 d714 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 1428 d 714 d 4 criterion. -/
def candidate27RadicalWord1428D714D4Criterion :=
  (packedCandidate27OrdinaryCriterion714.union candidate27OrdinaryCriterion004 (P := 1428)
    (by decide) (by decide))
private def candidate27RadicalWord1428D714D4Part0 :=
  freelyPackedNat%[
      0x20004100a,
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
private theorem candidate27RadicalWord1428D714D4Part0Valid (r : Fin 2856) :
    candidate27RadicalWord1428D714D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion714.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1428D714D4Part0) (small :=
      candidate27NormalizedNorm714Word) (width := 357) (limit := 2856) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm714Valid r.val
private def candidate27RadicalWord1428D714D4Part1 :=
  freelyPackedNat%[
      0x9999999999,
      11 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord1428D714D4Part1Valid (r : Fin 2856) :
    candidate27RadicalWord1428D714D4Part1.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1428D714D4Part1) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 2856) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 1428 d 714 d 4 doubled. -/
def candidate27RadicalWord1428D714D4Doubled :=
  freelyPackedNat%[
      0x9b999d999b,
      0x9db9d9999f99b9bd99d999d99d9999b99b999d9d9bbd99d9bd999999b999d99b,
      0x9b999999d99b9bd99999b999d9b99f9999b9d999b9db999bd9f99999d99d99bd,
      0xb999b99b99b99d99d999db9d99d9d9999bdd9d9b9999999d9b9999b999999bd9,
      0x999bd9999b9b9d9d9b99b9d9b99d99999dd999b99b999b99b99b9bdd999bbdb9,
      0xd99d9999b99d99d999999d9bd9d99b99999999b9b9d99d9b9999bdd999bbd999,
      0x9999d999999d9d9bb99999bd9f99b999d999b9db9d9999f99b9bd99d999d99d9,
      0x999b99b999d9d9bbd99d9bd999999b999d99b9b999999d99b9bd99999b999d9b,
      0x99f9999b9d999b9db999bd9f99999d99d99bdb999b99b99b99d99d999db9d99d,
      0x9d9999bdd9d9b9999999d9b9999b999999bd9999bd9999b9b9d9d9b99b9d9b99,
      0xd99999dd999b99b999b99b99b9bdd999bbdb9d99d9999b99d99d999999d9bd9d,
      0x99b99999999b9b9d99d9b9999bdd999bbd9999999d999999d9d9bb99999bd9f9
    ]
theorem candidate27RadicalWord1428D714D4Values (r : Fin 2856) :
    candidate27RadicalWord1428D714D4Doubled.testBit r.val =
      candidate27RadicalWord1428D714D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord1428D714D4Doubled =
          candidate27RadicalWord1428D714D4Part0 ||| candidate27RadicalWord1428D714D4Part1
        by decide +kernel,
      Nat.testBit_or, candidate27RadicalWord1428D714D4Part0Valid r,
      candidate27RadicalWord1428D714D4Part1Valid r];
    rfl
private def candidate27RadicalWord1428D714D4Except4 :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
      5 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private theorem candidate27RadicalWord1428D714D4Except4Valid (r : Fin 1428) :
    candidate27RadicalWord1428D714D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord1428D714D4Except4) (small := 0xe)
      (width := 4) (limit := 1428) (by decide) (by decide +kernel) (by decide +kernel)
      r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 1428 d 714 d 4 required. -/
def candidate27RadicalWord1428D714D4Required :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
      5 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
theorem candidate27RadicalWord1428D714D4Guard (r : Fin 1428) :
    candidate27RadicalWord1428D714D4Required.testBit r.val = (decide (r.val % 4 ≠ 0)) :=
  by
  rw [show
      candidate27RadicalWord1428D714D4Required = candidate27RadicalWord1428D714D4Except4
      by decide +kernel,
    candidate27RadicalWord1428D714D4Except4Valid r]

end Freely290
