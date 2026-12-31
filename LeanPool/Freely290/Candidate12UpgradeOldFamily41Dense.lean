/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate12NaturalPrimeExample06Core
public import LeanPool.Freely290.Candidate12UpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.DenseSquarefreeInitial

/-! # Candidate 12 upgrade old family 41 dense

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

private def candidate12UpgradeOldFamily41DenseC : CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, 0, -1, 0, 0⟩

/-- Chunk 0 of the table `candidate12UpgradeOldFamily41DenseB`. -/
private def candidate12UpgradeOldFamily41DenseBChunk0 : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0x2a6aaaa2cea,
      0x2ea6aeeaa2ae22a8ecaeae86aecaa2aae4aaaa2a6eaa08e4aaa4eaeaaa2ac8ea,
      0x002a0aaa6a2eeaceaaa8e2eaeaeea62eaaaaa6a228eeaaeca2a46e22eaae20aa,
      0x60e6aaa2aeca8ae68a6aaaae4ea04282aaea2e4eaa6ae6a8ea2eea66a2ceaaa6
    ],
          freelyPackedNat%[
              0x2321f3841dc,
              0xfc82129067be941ebebc38d6f6987b3ecf4491dcba90282a0b0848b23662c2de,
              0x72fe18bcdfb4f6b4803211b009047d92969af6b887faf87eb15ac394f8381200,
              0x19f672facebcdd78153810922b14c1169edc2c345108d370983a7c94b01cab10
            ],
          freelyPackedNat%[
              0x1af65d378aa,
              0x0e6fcd6b8cbbf0e00c416402504544382618be198a89296a512848a32e6b2bfe,
              0x726f9b3effafdd0c66fcffca4a9f892c49c7804140cc70281b0b6a9d69194206,
              0x18e3bee2ec77da7e67dbf368d4a12d44781380044a0991687abedefb46e14000
            ],
          freelyPackedNat%[
              0x256abfb77f4,
              0xe3fa87db7ba95e73f3fdca952fbe70c6d92741e2fc3e8281ac96776d05840502,
              0x451390060801429710600080082c4b40098690902c4c70a15a0f6a8de9b8d226,
              0x89d7fefa7ef9dffeffe57ffefdb7fed9c7a46ffa317224870500000000000000
            ],
          freelyPackedNat%[
              0x3bd3ff33f7e,
              0xbffdfffbff16efcf877fffd7fdf9bff6fffbffef56b7effff73fbfdebbebfeed,
              0x37ac4bb9f2fead60ef9ef973f7d3b4bee679666bc3338e56a0f0852212062d99,
              0x6200010500000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x200000000000000000000000000000000000000000,
            0x8000200000000000000000000000000000000000000000000000000000000000,
            0x0000000000002000000000000000002000000000000000000000000000000000
          ],
          freelyPackedNat%[
              0x40000,
              0x0000000000000000000000000000000000000000000000000040000000100000,
              0x8000200000000000000000040000000000000000000000000000000000400000,
              0x0000000000002000000000000000002000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40100000,
              0x0000200000000000000000040000000000000000000000000400000000000040,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40000,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x6000244004,
          0x0404400440422000440002404004402000402404004040604040000044440000,
          0x4040024404002000406004040404000020064004040042004404004044404040,
          0x0000004000000200000044000044000400000200000440600040020440000040
        ],
          freelyPackedNat%[
              0x1000000008,
              0x800408040042a20041822120422442200040240c010801404008800000000120,
              0x000020040000208000000014880802802002000204004100010c004009504040,
              0x0800000023002080000000900002810201000000080800000040000001000000
            ],
          freelyPackedNat%[
              0x22100c4008,
              0x040448000008a000008000001001020802000804000000101000800104048010,
              0x00402005040000280020040c2c0c000000049004040810000402084000000000,
              0x0000000001800000080004000040000608000001020000000000000000000000
            ],
          freelyPackedNat%[
              0x8200084802,
              0x0000100000480008008201408204c00800000000010840000000000000040110,
              0x40403040040000880040040c0000020100000014000000804400000004400040,
              0x0000000000022000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4080040000,
              0x0000000000000000080000200000000000000000004000000040000040000000,
              0x8000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x444400460,
            0x6240044024044444004444042440040464244040660604042404446400204444,
            0x0424402040444444240442424060644644402440406404640040442400060004,
            0x4064442444444444044420444600446064644444406004046404644004466024
          ],
          freelyPackedNat%[
              0x10025800340,
              0x2a008388810441c4001448040d880d04ed84c1d2a8a222888da2412e0b106c48,
              0x01bc098ac1d4cd040904a30201806d480bc804e8a9b00c448240c184200a018e,
              0x03f6e10c0c0cc948a51a816801806480c0e44d0ec100819e81186cc004b68980
            ],
          freelyPackedNat%[
              0xd6342b2e0,
              0x523a25a988a11070b264408129923480e40040e110a0a208213061c838804280,
              0x158000aa317cc90489085b210240d97e196004a1e884a068ba40a00990a1b138,
              0xf0e020810401d0282150114815204880a04061acd0d1a318d0241029b0000000
            ],
          freelyPackedNat%[
              0x40010b040,
              0x001880e38101000080290005090a14020c0101216094a008852452803a006a44,
              0x129c0082a34040448d96822150725d401da9008839c724031890649da2a99826,
              0x91058608805c0502808f800602101209101b8000000000000000000000000000
            ],
          freelyPackedNat%[
              0x30904000490,
              0x5802200014a419b53000040200400910008c0210880104040a81001080001001,
              0x0003000000011213100000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x6a04668aaa,
            0xe2884804ec4aaa460a8222c8e0a08ea42a2420caa24ee62a644a882440ec222c,
            0x6aa4c26c84ca2ca864662e06ae286ac2a4c2680e8628c62a4c6a82ec0cc2ea44,
            0x8a280c682aa6460826a464e0a24aacac28a0c2a06aac082628c8268acc22a068
          ],
          freelyPackedNat%[
              0x1b2a848d204,
              0x64140b1494d20508031ca5285310c2c830502814e32c1e525030d10296189186,
              0x82d070061018484895a84898901c200207129c30b41051800a8c1ac0c0d0c352,
              0x00f27c88d3003404687601103a0e10b2152c11c20810005072d0a00409101000
            ],
          freelyPackedNat%[
              0x10002088380,
              0x011250048111011044000009020704082051d410000011100001400014112812,
              0x0801610300101140000302811100001000841000000100200204004005010000,
              0x013140109101008010100000004801202040100180854a000001000000000000
            ],
          freelyPackedNat%[
              0x10008000,
              0x0001002400410000400000080002000000000000210010000000002100100000,
              0x0810804001000000000100000020000110000800100001090100101000000000,
              0x0008000000000001000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40000001,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x40000000800,
            0x0000000000000000800000000000004000080000000020000000008000000002,
            0x0000040008000000000000040000800000000000004000000000000020000400,
            0x0480000000000000400008000000000000000000040000000200004000080400
          ],
          freelyPackedNat%[
              0x100000000000000000010000000000000000000000000000000000000000002,
              0x0000040000000000000000000000000000000100004000000000000000000000,
              0x0000001000000000000008000100000000000000040010000000010000000000
            ],
          freelyPackedNat%[
              0x10000000000000000001000000000000000000000000,
              0x0000040008000000000000000000000000000100000000000001000000000000,
              0x0400000000000000000000010000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40000000000,
              0x0000000000000000000000000000000100000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩⟩

/-- Chunk 1 of the table `candidate12UpgradeOldFamily41DenseB`. -/
private def candidate12UpgradeOldFamily41DenseBChunk1 : BitPlane.Words :=
  [freelyPackedNat%[
        0x2aaaaaaaaaa,
        3 × 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
      freelyPackedNat%[
          0x4cccccccccc,
          3 × 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
        ],
      freelyPackedNat%[
          0xf0f0f0f0f0,
          3 × 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
        ],
      freelyPackedNat%[
          0x700ff00ff00,
          3 × 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
        ],
      freelyPackedNat%[
          0xffff0000,
          3 × 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
        ],
      freelyPackedNat%[
          0x7ff00000000,
          3 × 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
        ],
      freelyPackedNat%[
          3 × 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
        ],
      freelyPackedNat%[
          3 × 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x7ffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x7ffffffffff,
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]]

private def candidate12UpgradeOldFamily41DenseB : BitPlane.InitialBatch :=
  ⟨candidate12UpgradeOldFamily41DenseBChunk0, candidate12UpgradeOldFamily41DenseBChunk1,
    freelyPackedNat%[
        0x3ffffffffff,
        3 × 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    []⟩
/-- The candidate 12 upgrade old family 41 dense index data used in the quadratic-form certificates.
-/
def candidate12UpgradeOldFamily41DenseIndex (j : Fin 1) : Fin 751 :=
  ⟨716 + j.val, by omega⟩
private def candidate12UpgradeOldFamily41DenseT (j : Fin 1) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    j.val 0
private theorem candidate12UpgradeOldFamily41DenseChecked :
    ∀ j : Fin 1,
      matrixSubformCheck
          (candidate12UpgradeOldTarget (candidate12UpgradeOldFamily41DenseIndex j))
          candidate12NaturalPrimeExample06Matrix (candidate12UpgradeOldFamily41DenseT j) =
        true :=
  by decide +kernel

theorem candidate12UpgradeOldFamily41Dense_universal_of_comp (j : Fin 1) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate12UpgradeOldTarget
            (candidate12UpgradeOldFamily41DenseIndex j)).toQuadraticForm') :
    Universal Q :=
  by
  apply
    universal_of_dense_squarefree_initial (A := candidate12NaturalPrimeExample06Matrix)
      (C := candidate12UpgradeOldFamily41DenseC) (by decide +kernel)
      candidate12UpgradeOldFamily41DenseB 810 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) _ hc (f.comp (candidate12UpgradeOldFamily41DenseT j).toLin')
      (splitPrime_subform_lift _ (candidate12UpgradeOldFamily41DenseChecked j) f hf)
  intro n hs hn
  exact
    primeRegularQuaternary_represents_squarefree_tail
      candidate12NaturalPrimeExample06Tail_checked hs hn

end Freely290
