/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1Classes
public import LeanPool.Freely290.GroupedCosetColumnWitness
public import LeanPool.Freely290.TiledFiniteBool

/-! # Candidate 27 kernel grouped 17794 genus 1 column set 0

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 column set
0 base genus certificate.
-/
def candidate27KernelGrouped17794Genus1ColumnSet0Base : ℕ :=
  freelyPackedNat%[
      0xfe00000000fffe0000,
      0x000001fffe0000000000003834ff3e000000000007ffffff00000000000003ff
    ]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 column set
0 cols genus certificate.
-/
def candidate27KernelGrouped17794Genus1ColumnSet0Cols : List ℕ :=
  [0x400, 0x800,
    freelyPackedNat%[
        0x100000000,
        0x0000020000000000000000000000000000000000000000000000000000001000
      ],
    0x80000000000000000002000, 0x4000,
    freelyPackedNat%[
        0x200000000,
        0x0000040000000000000000000000000000000000000000000000000000008000
      ],
    0x400000000000100000000000000000010000, 0x800000000000200000000000000000020000,
    0x40000, freelyPackedNat%[
        0x400000000,
        0x0000080000000000000000000000000000000000000000000000000000080000
      ],
    0x100000, freelyPackedNat%[
        0x800000000,
        0x0000100000000000000000000000000000000000000000000000000000200000
      ],
    0x400000000000000000400000, 0x800000,
    0x200000000000000000000000000000000000000000000000000001000000, 0x2000000,
    freelyPackedNat%[
        0x1000000000,
        0x0000400000000000000000000000000000000000000000000000000004000000
      ],
    0x800000000000000000400100000000000000800000000000000008000000,
    0x40000000000003f8001000000000000000002000000000000000010000000,
    freelyPackedNat%[
        0x6000000000003,
        0x8000000000000000000000000000000000000000000000000000000020000000
      ],
    freelyPackedNat%[
        0x38000000000000,
        0x0010000000000000000000000000000000000000000000000000000040000000
      ],
    freelyPackedNat%[
        0x400000001c,
        0x0000000000000000000000000000000000000000000000000000000080000000
      ],
    freelyPackedNat%[
        0x80000000e0,
        0x0000000000000000000000000000000000000000000000000000000100000000
      ],
    freelyPackedNat%[
        0x1c0000000000000,
        0x0000000000000000000002000200000000000008000000000000000200000000
      ],
    freelyPackedNat%[
        0x10000000000,
        0x0080000000000000000000000000000000000000000000000000000400000000
      ],
    freelyPackedNat%[
        0x20000000000,
        0x0100000000000000000000000000000000000000000000000000000800000000
      ],
    freelyPackedNat%[
        0x40000000000,
        0x02000000000003f00000c0000000000000000020000000000000001000000000
      ],
    freelyPackedNat%[
        0x400000000000,
        0x040000000001fc00000004000000000000000040000000000000002000000000
      ],
    freelyPackedNat%[
        0x80000000000,
        0x0000000000000000000008000800000000000080000000000000004000000000
      ],
    freelyPackedNat%[
        0xe00000000000000,
        0x0800000000000000000000000000000000000000000000000000008000000000
      ],
    freelyPackedNat%[
        0x100000000000,
        0x0000000000060000000000004000000380000000000000000000010000000000
      ],
    0x1000000001f80000000100000000001c00000000000000000000020000000000,
    freelyPackedNat%[
        0x800000000700,
        0x0000000000000000000000000000000000000000000000000000040000000000
      ],
    freelyPackedNat%[
        0x3000000000003800,
        0x0000000000000000000000000000000000000000000000000000080000000000
      ],
    freelyPackedNat%[
        0x200000000000,
        0x2000000000000000000000000000000000000000000000000000100000000000
      ],
    freelyPackedNat%[
        0x1c000000000000000,
        0x4000000000000000000000000000000000000000000000000000200000000000
      ],
    0x1000000000000003c0080000000000001e001000000000001c00000000000,
    0x20000000000000040000100000000000e060000000000000e000000000000,
    freelyPackedNat%[
        0x2000000000,
        0x0008000000000007c00010000000000000f00004000000000070000000000000
      ],
    0x20000000000008000000020000000007001800000000000380000000000000,
    0x40000000000000000020040000000078000010000000001c00000000000000,
    freelyPackedNat%[
        0x100000001c000,
        0x000000000000000000020000800001e00000010000000000e000000000000000
      ]]
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 column set
0 c genus certificate.
-/
def candidate27KernelGrouped17794Genus1ColumnSet0C (i : Fin 42) : ℕ :=
  (#[freelyPackedNat%[
      0xfe00000000fffe0000,
      0x000001fffe0000000000003834ff3e000000000007ffffff00000000000007ff
    ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ff3e000000000007ffffff0000000000000bff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ff3e000000000007ffffff00000000000043ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ff3e000000000007ffffff00000000000403ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ff3e000000000007ffffff00000000001003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ff3e000000000007ffffff00000000008003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ff3e000000000007ffffff00000000020003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ff3e00000000000fffffff00000000000023ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ff3e000000000047ffffff00000000004003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000021fffe0000000000003834ff3e000000000007ffffff00000000010003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ff7e000000000017ffffff00000000000103ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000001fffe0000000000003834ffbe000000000027ffffff00000000000203ff
            ],
          freelyPackedNat%[
              0xfe00000001fffe0000,
              0x000003fffe0000000000003834ff3e000000000007ffffff00000000000013ff
            ],
          freelyPackedNat%[
              0xfe00000002fffe0000,
              0x000005fffe0000000000003834ff3e000000000007ffffff00000000000083ff
            ],
          freelyPackedNat%[
              0xfe00000004fffe0000,
              0x000009fffe0000000000003834ff3e000000000007ffffff00000000000803ff
            ],
          freelyPackedNat%[
              0xfe00000008fffe0000,
              0x000011fffe0000000000003834ff3e000000000007ffffff00000000002003ff
            ],
          freelyPackedNat%[
              0xfe00000010fffe0000,
              0x000041fffe0000000000003834ff3e000000000007ffffff00000000040003ff
            ],
          freelyPackedNat%[
              0xfe00000100fffe0000,
              0x008001fffe0000000000003834ff3e000000000007ffffff00000004000003ff
            ],
          freelyPackedNat%[
              0xfe00000200fffe0000,
              0x010001fffe0000000000003834ff3e000000000007ffffff00000008000003ff
            ],
          freelyPackedNat%[
              0xfe00002000fffe0000,
              0x200001fffe0000000000003834ff3e000000000007ffffff00001000000003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000081fffe0000000000007835ff3e000000000087ffffff00000000080003ff
            ],
          freelyPackedNat%[
              0xfe00000040fffe001c,
              0x000001fffe0000000000003834ff3e000000000007ffffff00000000800003ff
            ],
          freelyPackedNat%[
              0xfe00000080fffe00e0,
              0x000001fffe0000000000003834ff3e000000000007ffffff00000001000003ff
            ],
          freelyPackedNat%[
              0xfe00000800fffe0000,
              0x000001fffe000000000008383cff3e000000008007ffffff00000040000003ff
            ],
          freelyPackedNat%[
              0xfe00008000fffe0700,
              0x000001fffe0000000000003834ff3e000000000007ffffff00000400000003ff
            ],
          freelyPackedNat%[
              0xfe00380000fffe0000,
              0x001001fffe0000000000003834ff3e000000000007ffffff00000000400003ff
            ],
          freelyPackedNat%[
              0xfe0e000000fffe0000,
              0x080001fffe0000000000003834ff3e000000000007ffffff00000080000003ff
            ],
          freelyPackedNat%[
              0xffc0000000fffe0000,
              0x400001fffe0000000000003834ff3e000000000007ffffff00002000000003ff
            ],
          freelyPackedNat%[
              0xfe00060000fffe0003,
              0x800001fffe0000000000003834ff3e000000000007ffffff00000000200003ff
            ],
          freelyPackedNat%[
              0xfe30000000fffe3800,
              0x000001fffe0000000000003834ff3e000000000007ffffff00000800000003ff
            ],
          freelyPackedNat%[
              0xfe01c00000fffe0000,
              0x000001fffe0000000000023836ff3e000000000807ffffff00000002000003ff
            ],
          freelyPackedNat%[
              0xfe00001000fffe0000,
              0x000001fffe0600000000003874ff3e038000000007ffffff00000100000003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000201fffe0000000040003934ff3e00000e060007ffffff000e0000000003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000401fffe0000003f80013834ff3e000000000207ffffff00000000100003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x002001fffe0000080000003a34ff3e000700180007ffffff03800000000003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x004001fffe0000000000203c34ff3e007800001007ffffff1c000000000003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x100001fffff800000001003834ff3e1c0000000007ffffff00000200000003ff
            ],
          freelyPackedNat%[
              0xfe00000400fffe0000,
              0x020001fffe0003f00000c03834ff3e000000002007ffffff00000010000003ff
            ],
          freelyPackedNat%[
              0xfe00004000fffe0000,
              0x040001fffe01fc000000043834ff3e000000004007ffffff00000020000003ff
            ],
          freelyPackedNat%[
              0xfe00000000fffe0000,
              0x000101fffe000000003c00b834ff3e000001e00107ffffff0001c000000003ff
            ],
          freelyPackedNat%[
              0xfe00010000ffffc000,
              0x000001fffe00000000020038b4ff3fe00000010007ffffffe0000000000003ff
            ],
          freelyPackedNat%[
              0xfe00000020fffe0000,
              0x000801fffe000007c000103834ff3e0000f0000407ffffff00700000000003ff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 column set
0 v genus certificate.
-/
def candidate27KernelGrouped17794Genus1ColumnSet0V (i : Fin 42) : ℕ :=
  (#[0x400, 0x800,
          freelyPackedNat%[
              0x100000000,
              0x0000020000000000000000000000000000000000000000000000000000001000
            ],
          0x80000000000000000002000, 0x4000,
          freelyPackedNat%[
              0x200000000,
              0x0000040000000000000000000000000000000000000000000000000000008000
            ],
          0x400000000000100000000000000000010000, 0x800000000000200000000000000000020000,
          0x40000,
          freelyPackedNat%[
              0x400000000,
              0x0000080000000000000000000000000000000000000000000000000000080000
            ],
          0x100000,
          freelyPackedNat%[
              0x800000000,
              0x0000100000000000000000000000000000000000000000000000000000200000
            ],
          0x400000000000000000400000, 0x800000,
          0x200000000000000000000000000000000000000000000000000001000000, 0x2000000,
          freelyPackedNat%[
              0x1000000000,
              0x0000400000000000000000000000000000000000000000000000000004000000
            ],
          0x800000000000000000400100000000000000800000000000000008000000,
          0x40000000000003f8001000000000000000002000000000000000010000000,
          freelyPackedNat%[
              0x6000000000003,
              0x8000000000000000000000000000000000000000000000000000000020000000
            ],
          freelyPackedNat%[
              0x38000000000000,
              0x0010000000000000000000000000000000000000000000000000000040000000
            ],
          freelyPackedNat%[
              0x400000001c,
              0x0000000000000000000000000000000000000000000000000000000080000000
            ],
          freelyPackedNat%[
              0x80000000e0,
              0x0000000000000000000000000000000000000000000000000000000100000000
            ],
          freelyPackedNat%[
              0x1c0000000000000,
              0x0000000000000000000002000200000000000008000000000000000200000000
            ],
          freelyPackedNat%[
              0x10000000000,
              0x0080000000000000000000000000000000000000000000000000000400000000
            ],
          freelyPackedNat%[
              0x20000000000,
              0x0100000000000000000000000000000000000000000000000000000800000000
            ],
          freelyPackedNat%[
              0x40000000000,
              0x02000000000003f00000c0000000000000000020000000000000001000000000
            ],
          freelyPackedNat%[
              0x400000000000,
              0x040000000001fc00000004000000000000000040000000000000002000000000
            ],
          freelyPackedNat%[
              0x80000000000,
              0x0000000000000000000008000800000000000080000000000000004000000000
            ],
          freelyPackedNat%[
              0xe00000000000000,
              0x0800000000000000000000000000000000000000000000000000008000000000
            ],
          freelyPackedNat%[
              0x100000000000,
              0x0000000000060000000000004000000380000000000000000000010000000000
            ],
          0x1000000001f80000000100000000001c00000000000000000000020000000000,
          freelyPackedNat%[
              0x800000000700,
              0x0000000000000000000000000000000000000000000000000000040000000000
            ],
          freelyPackedNat%[
              0x3000000000003800,
              0x0000000000000000000000000000000000000000000000000000080000000000
            ],
          freelyPackedNat%[
              0x200000000000,
              0x2000000000000000000000000000000000000000000000000000100000000000
            ],
          freelyPackedNat%[
              0x1c000000000000000,
              0x4000000000000000000000000000000000000000000000000000200000000000
            ],
          0x1000000000000003c0080000000000001e001000000000001c00000000000,
          0x20000000000000040000100000000000e060000000000000e000000000000,
          freelyPackedNat%[
              0x2000000000,
              0x0008000000000007c00010000000000000f00004000000000070000000000000
            ],
          0x20000000000008000000020000000007001800000000000380000000000000,
          0x40000000000000000020040000000078000010000000001c00000000000000,
          freelyPackedNat%[
              0x100000001c000,
              0x000000000000000000020000800001e00000010000000000e000000000000000
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 column set
0 code genus certificate.
-/
def candidate27KernelGrouped17794Genus1ColumnSet0Code (i : Fin 42) : ℕ :=
  (#[0, 43, 172, 344, 430, 559, 645, 129, 516, 602, 258, 301, 86, 215, 387, 473, 688,
          1032, 1075, 1462, 731, 903, 946, 1204, 1376, 860, 1247, 1505, 817, 1419, 989,
          1290, 1591, 774, 1677, 1720, 1333, 1118, 1161, 1548, 1763, 1634] :
        Array (ℕ)).getD
    i.val 0

/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 column set
0 l genus certificate.
-/
def candidate27KernelGrouped17794Genus1ColumnSet0L (i : Fin 42) : Fin 42 :=
  ⟨(candidate27KernelGrouped17794Genus1ColumnSet0Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
/-- The residue or lattice data checked by the candidate 27 kernel grouped 17794 genus 1 column set
0 r genus certificate.
-/
def candidate27KernelGrouped17794Genus1ColumnSet0R (i : Fin 42) : Fin 42 :=
  ⟨candidate27KernelGrouped17794Genus1ColumnSet0Code i % 42, Nat.mod_lt _ (by decide)⟩
private def candidate27KernelGrouped17794Genus1ColumnSet0Test (i : Fin 42) :=
  groupedColumnPairCheck 1 (candidate27KernelGrouped17794Genus1ColumnSet0C i)
    (candidate27KernelGrouped17794Genus1ColumnSet0V
      (candidate27KernelGrouped17794Genus1ColumnSet0L i))
    (candidate27KernelGrouped17794Genus1ColumnSet0V
      (candidate27KernelGrouped17794Genus1ColumnSet0R i))
private theorem candidate27KernelGrouped17794Genus1ColumnSet0Tile0 :
    finiteBoolTile candidate27KernelGrouped17794Genus1ColumnSet0Test 5 0 = true := by
  decide +kernel
private theorem candidate27KernelGrouped17794Genus1ColumnSet0Tile1 :
    finiteBoolTile candidate27KernelGrouped17794Genus1ColumnSet0Test 5 32 = true := by
  decide +kernel

private theorem candidate27KernelGrouped17794Genus1ColumnSet0Valid :
    ∀ r : Fin 42, candidate27KernelGrouped17794Genus1ColumnSet0Test r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 5) (count := 2) (by decide)
  intro i
  fin_cases i
  · exact candidate27KernelGrouped17794Genus1ColumnSet0Tile0
  · exact candidate27KernelGrouped17794Genus1ColumnSet0Tile1

theorem candidate27KernelGrouped17794Genus1ColumnSet0Common :
    (candidate27KernelGrouped17794Genus1Factor41ClassesGroup 0).all
        (fun c ↦
          (candidate27KernelGrouped17794Genus1ColumnSet0Base &&& c) ==
            candidate27KernelGrouped17794Genus1ColumnSet0Base) =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped17794Genus1ColumnSet0Enough :
    (candidate27KernelGrouped17794Genus1Factor41ClassesGroup 0).all
        (fun c ↦
          decide
            (1 ≤
              groupedContainedColumns candidate27KernelGrouped17794Genus1ColumnSet0Cols
                c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    (candidate27KernelGrouped17794Genus1Factor41ClassesGroup 0)
    candidate27KernelGrouped17794Genus1ColumnSet0Cols
    candidate27KernelGrouped17794Genus1ColumnSet0C
    candidate27KernelGrouped17794Genus1ColumnSet0V (by decide +kernel) (by decide +kernel)
    candidate27KernelGrouped17794Genus1ColumnSet0L
    candidate27KernelGrouped17794Genus1ColumnSet0R
    candidate27KernelGrouped17794Genus1ColumnSet0Valid

end Freely290
