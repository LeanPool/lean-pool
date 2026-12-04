/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27NormalizedNorm2130
public import LeanPool.Freely290.Candidate27NormalizedNorm004
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PeriodicWordWindow

/-! # Candidate 27 radical word 4260 d2130 d4

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 radical word 4260 d 2130 d 4 criterion. -/
def candidate27RadicalWord4260D2130D4Criterion :=
  (packedCandidate27OrdinaryCriterion2130.union candidate27OrdinaryCriterion004 (P :=
    4260) (by decide) (by decide))
private def candidate27RadicalWord4260D2130D4Part0 :=
  freelyPackedNat%[
      0x225a44b4092910d021,
      0xa04340921105020a04b4096010502580410886910d2248443488291052208043,
      0x0886112d224a04b08928124025a44948860125224844b0886012d020a0414892,
      0x112d02084490096912c220a04308820125024a04348921104224804948820124,
      0x021a4434086112d025804b0886112522180430096010422580410082912d225a,
      0x0494886810d021a04908828105025a04b0082812c020844348869124221a4414,
      0x882910402184430896912502584494092012d224a44300929124225844300968,
      0x105020a44908968104224804b48961105021844100928125021a449088211240,
      0x24a4410092010d221a0430896812c02584430892910c021804b0082112c02080,
      0x414896912d024a4434086810d02484414082812d025804140960104221a44348,
      0x92110d220a4414882010c221844b4892812c224a049009691252218049489211,
      0x2c221804b40828105224844b40821124025a44b0882810c22080494092810d22,
      0x484410892012522080490086910d021844b4096012c22184494886010c025804,
      0x108960104020a44b48968125221a04340868124220a0414096812c020a04b008,
      0x2110d221a44908869105220a4410086110c225a44940961125024804b4892910,
      0xc024a4490896110c025a04140829124225a0410892012d225844140861104024,
      0xa0494086912422084490092910402480434886810c225a04b0096110c224a443,
      0x0086012c020844b00820105225a44b4092910d021a04340921105020a04b4096,
      0x010502580410886910d22484434882910522080430886112d224a04b08928124,
      0x025a44948860125224844b0886012d020a0414892112d02084490096912c220a,
      0x04308820125024a04348921104224804948820124021a4434086112d025804b0,
      0x886112522180430096010422580410082912d225a0494886810d021a04908828,
      0x105025a04b0082812c020844348869124221a441488291040218443089691250,
      0x2584494092012d224a44300929124225844300968105020a4490896810422480,
      0x4b48961105021844100928125021a44908821124024a4410092010d221a04308,
      0x96812c02584430892910c021804b0082112c02080414896912d024a443408681,
      0x0d02484414082812d025804140960104221a4434892110d220a4414882010c22,
      0x1844b4892812c224a0490096912522180494892112c221804b40828105224844,
      0xb40821124025a44b0882810c22080494092810d2248441089201252208049008,
      0x6910d021844b4096012c22184494886010c025804108960104020a44b4896812,
      0x5221a04340868124220a0414096812c020a04b0082110d221a44908869105220,
      0xa4410086110c225a44940961125024804b4892910c024a4490896110c025a041,
      0x40829124225a0410892012d225844140861104024a0494086912422084490092,
      0x910402480434886810c225a04b0096110c224a4430086012c020844b00820105
    ]
private theorem candidate27RadicalWord4260D2130D4Part0Valid (r : Fin 8520) :
    candidate27RadicalWord4260D2130D4Part0.testBit r.val =
      packedCandidate27OrdinaryCriterion2130.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord4260D2130D4Part0) (small :=
      candidate27NormalizedNorm2130Word) (width := 1065) (limit := 8520) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm2130Valid r.val
private def candidate27RadicalWord4260D2130D4Part1 :=
  freelyPackedNat%[
      0x999999999999999999,
      33 × 0x9999999999999999999999999999999999999999999999999999999999999999
    ]
private theorem candidate27RadicalWord4260D2130D4Part1Valid (r : Fin 8520) :
    candidate27RadicalWord4260D2130D4Part1.testBit r.val =
      candidate27OrdinaryCriterion004.good (1369 * (r.val : ℤ)) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord4260D2130D4Part1) (small :=
      candidate27NormalizedNorm004Word) (width := 4) (limit := 8520) (by decide)
      (by decide +kernel) (by decide +kernel) r.val r.isLt]
  exact candidate27NormalizedNorm004Valid r.val
/-- The packed integer data used for candidate 27 radical word 4260 d 2130 d 4 doubled. -/
def candidate27RadicalWord4260D2130D4Doubled :=
  freelyPackedNat%[
      0xbbdbddbd99b999d9b9,
      0xb9dbd99b999d9b9b9dbd99f999d9bd99d9999f999dbbd9ddbd99b999dbb999db,
      0x999f99bdbbdb9db999b99bd9bdbdd9d99f99bdbbd9ddb999f99bd9b9b9d9d99b,
      0x99bd9b99dd9999f99bdbb9b9db999b99bd9bdb9dbd99b999dbbd99d9d99b99bd,
      0x9b9bddbd99f99bd9bd99db999f99bdbb999db999f999dbbd99d9999b99bdbbdb,
      0x9d9d99f999d9b9b9d9999b999d9bdb9db999b99bd9b99ddbd99f99bdbb9bdd9d,
      0x99b999d9b99ddb999f99bd9bd9dd9d99b99bdbbdbddb999b99bdbbd9ddb999f9,
      0x99d9b9bdd9999f999dbbd99dbd99f999d9b99dd9999b99bd9b9bdd9999b99bd9,
      0xbdbdd9999b999dbb9b9db999f99bd9bd9ddb999b999d9b999db999b99bd9b999,
      0xd9d99f99bd9bdbddbd99f999d9bd9dd9d99b99bd9bd99d9d99f999dbb9bddbd9,
      0x9b999dbb9bdd9d99b999dbb99ddbd99b99bdbbdb9d9999f99bdbb999d9d99b99,
      0xbdbb999dbd99b999dbbd9ddbd99b99bd9bdbddb999b999dbb999d9d99b999dbb,
      0xd9dd9999b99bdbb999d9999f999d9b99ddbd99f99bdbb99dd9d99f999d9bd99d,
      0x9999f999d9b9bddbd99f99bdbb9b9dbd99f99bdbb9b9d9d99f99bd9b9b9db999,
      0xb999dbb9bdd9999f999dbb9bdd9999f999dbbdbdd9d99f99bd9bd99dbd99b999,
      0xd9bdbdd9999f999d9bdb9d9d99b99bdbbdb9d9999b99bdbbd9dd9d99f999d9bd,
      0xb9d9d99f99bdbb99dd9999b999d9bd99dbd99f999dbbdb9db999f999dbbdbddb,
      0x999f99bd9b99ddb999b999dbbdbddbd99b999d9b9b9dbd99b999d9b9b9dbd99f,
      0x999d9bd99d9999f999dbbd9ddbd99b999dbb999db999f99bdbbdb9db999b99bd,
      0x9bdbdd9d99f99bdbbd9ddb999f99bd9b9b9d9d99b99bd9b99dd9999f99bdbb9b,
      0x9db999b99bd9bdb9dbd99b999dbbd99d9d99b99bd9b9bddbd99f99bd9bd99db9,
      0x99f99bdbb999db999f999dbbd99d9999b99bdbbdb9d9d99f999d9b9b9d9999b9,
      0x99d9bdb9db999b99bd9b99ddbd99f99bdbb9bdd9d99b999d9b99ddb999f99bd9,
      0xbd9dd9d99b99bdbbdbddb999b99bdbbd9ddb999f999d9b9bdd9999f999dbbd99,
      0xdbd99f999d9b99dd9999b99bd9b9bdd9999b99bd9bdbdd9999b999dbb9b9db99,
      0x9f99bd9bd9ddb999b999d9b999db999b99bd9b999d9d99f99bd9bdbddbd99f99,
      0x9d9bd9dd9d99b99bd9bd99d9d99f999dbb9bddbd99b999dbb9bdd9d99b999dbb,
      0x99ddbd99b99bdbbdb9d9999f99bdbb999d9d99b99bdbb999dbd99b999dbbd9dd,
      0xbd99b99bd9bdbddb999b999dbb999d9d99b999dbbd9dd9999b99bdbb999d9999,
      0xf999d9b99ddbd99f99bdbb99dd9d99f999d9bd99d9999f999d9b9bddbd99f99b,
      0xdbb9b9dbd99f99bdbb9b9d9d99f99bd9b9b9db999b999dbb9bdd9999f999dbb9,
      0xbdd9999f999dbbdbdd9d99f99bd9bd99dbd99b999d9bdbdd9999f999d9bdb9d9,
      0xd99b99bdbbdb9d9999b99bdbbd9dd9d99f999d9bdb9d9d99f99bdbb99dd9999b,
      0x999d9bd99dbd99f999dbbdb9db999f999dbbdbddb999f99bd9b99ddb999b999d
    ]
theorem candidate27RadicalWord4260D2130D4Values (r : Fin 8520) :
    candidate27RadicalWord4260D2130D4Doubled.testBit r.val =
      candidate27RadicalWord4260D2130D4Criterion.good (1369 * (r.val : ℤ)) :=
  by
  rw [show
        candidate27RadicalWord4260D2130D4Doubled =
          candidate27RadicalWord4260D2130D4Part0 |||
            candidate27RadicalWord4260D2130D4Part1
        by decide +kernel,
      Nat.testBit_or, candidate27RadicalWord4260D2130D4Part0Valid r,
      candidate27RadicalWord4260D2130D4Part1Valid r];
    rfl
private def candidate27RadicalWord4260D2130D4Except4 :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
      16 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
private theorem candidate27RadicalWord4260D2130D4Except4Valid (r : Fin 4260) :
    candidate27RadicalWord4260D2130D4Except4.testBit r.val = decide (r.val % 4 ≠ 0) :=
  by
  rw [periodicWordWindow (word := candidate27RadicalWord4260D2130D4Except4) (small := 0xe)
      (width := 4) (limit := 4260) (by decide) (by decide +kernel) (by decide +kernel)
      r.val r.isLt]
  exact
    (by decide +kernel : ∀ v : Fin 4, (0xe : ℕ).testBit v.val = decide (v.val ≠ 0))
      ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
/-- The packed integer data used for candidate 27 radical word 4260 d 2130 d 4 required. -/
def candidate27RadicalWord4260D2130D4Required :=
  freelyPackedNat%[
      0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,
      16 × 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
    ]
theorem candidate27RadicalWord4260D2130D4Guard (r : Fin 4260) :
    candidate27RadicalWord4260D2130D4Required.testBit r.val = (decide (r.val % 4 ≠ 0)) :=
  by
  rw [show
      candidate27RadicalWord4260D2130D4Required = candidate27RadicalWord4260D2130D4Except4
      by decide +kernel,
    candidate27RadicalWord4260D2130D4Except4Valid r]

end Freely290
