/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm1190
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 2380 d1190 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 2380 d 1190 d 4 criterion. -/
def candidate27RadicalWord2380D1190D4Criterion :=
  (packedCandidate27OrdinaryCriterion1190.union candidate27OrdinaryCriterion004 (P :=
    2380) (by decide) (by decide))
private def candidate27RadicalWord2380D1190D4Part0 :=
  freelyPackedNat%[
      0x2000610080000c20004011004218000080430,
      0x04200084008c0200401184001000200840000201082008822108010000000021,
      0x0804100041100400802200400080421800200003004211004000c20100001840,
      0x0080220084300001008600840010801180400802308002000401080000402104,
      0x0110442100200000000421008200082200801004400800100843000400006008,
      0x4220080018402000030800100440108600002010c01080021002300801004610,
      0x0040008021000008042080220884200400000000842010400104401002008801,
      0x00020108600080000c0108440100030804000061000200880210c00004021802,
      0x100042004601002008c200080010042000010084100441108400800000001084,
      0x02080020880200401100200040210c00100001802108802000610080000c2000,
      0x401100421800008043004200084008c020040118400100020084000020108200,
      0x8822108010000000021080410004110040080220040008042180020000300421,
      0x1004000c20100001840008022008430000100860084001080118040080230800,
      0x2000401080000402104011044210020000000042100820008220080100440080,
      0x01008430004000060084220080018402000030800100440108600002010c0108,
      0x0021002300801004610004000802100000804208022088420040000000084201,
      0x040010440100200880100020108600080000c010844010003080400006100020,
      0x0880210c00004021802100042004601002008c20008001004200001008410044,
      0x110840080000000108402080020880200401100200040210c001000018021088
    ]
private theorem candidate27RadicalWord2380D1190D4Part0Valid (r : Fin 4760) :
    candidate27RadicalWord2380D1190D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion1190.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord2380D1190D4Part0) (small :=
      candidate27NormalizedNorm1190Word) (width := 595) (limit := 4760) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm1190Valid r.val
private def candidate27RadicalWord2380D1190D4Part1 :=
  freelyPackedNat%[
      0x99999999999999999999999999999999999999,
      18 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord2380D1190D4Part1Valid (r : Fin 4760) :
    candidate27RadicalWord2380D1190D4Part1.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord2380D1190D4Part1) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 4760) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 2380 d 1190 d 4 doubled. -/
def candidate27RadicalWord2380D1190D4Doubled :=
  freelyPackedNat%[
      0x9b999f99999999db999d99999db99999999db9,
      0x9db9999d999d9b99d9999d999999b999d9999b9999b9999bb9999999999999b9,
      0x999d9999d9999d9999bb99d99999db9999b9999b99db9999d999db99999999d9,
      0x9999bb999db99999999f999d9999999999d9999bb9999b999d99999999d9b99d,
      0x9999ddb999b99999999db9999b9999bb9999999dd999999999db999d9999f999,
      0xdbb9999999d9b9999b9999999dd9999f9999b999d999999b999bb9999999df99,
      0x99d99999b99999999db999bb999db99d999999999db999d9999dd9999b999999,
      0x999b9999f99999999d9999dd99999b999d9999f9999b99999b99d9999d9b999b,
      0x9999db99df9999b999db999999999db99999999d999dd9999d9999999999999d,
      0x9b9999b9999b99d99999b999d9b99d9999999999b99999b999f99999999db999,
      0xd99999db99999999db99db9999d999d9b99d9999d999999b999d9999b9999b99,
      0x99bb9999999999999b9999d9999d9999d9999bb99d99999db9999b9999b99db9,
      0x999d999db99999999d99999bb999db99999999f999d9999999999d9999bb9999,
      0xb999d99999999d9b99d9999ddb999b99999999db9999b9999bb9999999dd9999,
      0x99999db999d9999f999dbb9999999d9b9999b9999999dd9999f9999b999d9999,
      0x99b999bb9999999df9999d99999b99999999db999bb999db99d999999999db99,
      0x9d9999dd9999b999999999b9999f99999999d9999dd99999b999d9999f9999b9,
      0x9999b99d9999d9b999b9999db99df9999b999db999999999db99999999d999dd,
      0x9999d9999999999999d9b9999b9999b99d99999b999d9b99d9999999999b9999
    ]
theorem candidate27RadicalWord2380D1190D4Values (r : Fin 4760) :
    candidate27RadicalWord2380D1190D4Doubled.testBit r.val =
      candidate27RadicalWord2380D1190D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord2380D1190D4Doubled =
          candidate27RadicalWord2380D1190D4Part0 |||
            candidate27RadicalWord2380D1190D4Part1
        by decide +kernel,
      Nat.testBit_or, candidate27RadicalWord2380D1190D4Part0Valid r,
      candidate27RadicalWord2380D1190D4Part1Valid r];
    rfl
private def candidate27RadicalWord2380D1190D4Except4 :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeee,
      9 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private theorem candidate27RadicalWord2380D1190D4Except4Valid (r : Fin 2380) :
    candidate27RadicalWord2380D1190D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord2380D1190D4Except4) (small := 0xe)
      (width := 4) (limit := 2380) (by decide) (by decide +kernel) (by decide +kernel)
      r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 2380 d 1190 d 4 required. -/
def candidate27RadicalWord2380D1190D4Required :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeee,
      9 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
theorem candidate27RadicalWord2380D1190D4Guard (r : Fin 2380) :
    candidate27RadicalWord2380D1190D4Required.testBit r.val = (decide (r.val % 4 ≠ 0)) :=
  by
  rw [show
      candidate27RadicalWord2380D1190D4Required = candidate27RadicalWord2380D1190D4Except4
      by decide +kernel,
    candidate27RadicalWord2380D1190D4Except4Valid r]

end Freely290
