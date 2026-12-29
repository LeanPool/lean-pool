/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate12NaturalPrimeExample07Core
public import LeanPool.Freely290.Candidate12UpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.DenseSquarefreeInitial

/-! # Candidate 12 upgrade old family 42 dense

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

private def candidate12UpgradeOldFamily42DenseC : CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -5, -1, -4, 0⟩

/-- Chunk 0 of the table `candidate12UpgradeOldFamily42DenseB`. -/
private def candidate12UpgradeOldFamily42DenseBChunk0 : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0xaec26e2eaacaeaa2eac42a6aaaa2cea,
      0x2ea6aeeaa2ae22a8ecaeae86aecaa2eae4aaaa2a6eaa08e4aaa4ea6aaa2ac8ea,
      0x002a0aaa622eeaceaaa8e2eeeaeea62eaaaaa6a228aeaaeca2a46e22caae24aa,
      0x60e6aaa2aeca8ae68a6aa2ae4ea04282aaea2e4eaa6ae6a8ea2eea26a2c6aaa6
    ],
          freelyPackedNat%[
              0xcf0f732fdeedcb6140832321f3849dc,
              0xfc82129067be941e3ebc28d6f6987b3ecf4c91dcba90282a0b0848b23662c2dc,
              0x72fe18bcd7b4f6b4803211b40904fd92969af6b887faf87eb15ac394d8381600,
              0x197672facebcdd78553810922a14c1169edc2c345108c3709a3a7cd4b014ab10
            ],
          freelyPackedNat%[
              0x3e6f970de3f374e5929f9af65d370aa,
              0x0f6fcd6b8cbbf0e00c416402504544782618be188a89096a512848232e6b2bfc,
              0x726f9b3ef7afdd0c66fcffca4a9f892c49c7804140cc70281b0a6a9d49194206,
              0x18e3bef2ec77da7e27dbf368d5a12d44781380044a09816878bedebb46e14000
            ],
          freelyPackedNat%[
              0xf72b7e0ef1faff57fc9fa56abfb7ff4,
              0xe2fa87db7ba95e73f3fdca952fbe7086d92741e3fc3e8281ac9677ed05840502,
              0x451390060001429710600080082c4b40098690902c0c70a15a0e6a8dc9b8d626,
              0x89d7feea7ef9dffeffe577fefcb7fed9c7a46ffa317224870500000000000000
            ],
          freelyPackedNat%[
              0xffffff2773b5e2d7fe5fbbd3ff3377e,
              0xbffdfffbff16efcf877fefd7fdf9bff6fff3ffee56b7effff73fbf5ebbebfeed,
              0x37ac4bb9f2fead60ef9ef977f7d334bee679666bc3338e56a0f0852212062999,
              0x6200010500000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x8002000000000000,
            0x0000000000000000000000200000000000000000000000000000000000000000,
            0x8000200000000000000000000000000000000000000000000000000020000000,
            0x0000000000002000000000000000002000000000000000000000000000000000
          ],
          freelyPackedNat%[
              0x4000000000010000000040000,
              0x0000000000000000000000000000000000000000000000000040000000100000,
              0x8000200008000000000000000000000000000000000000000000000020400000,
              0x0000000000002000000008000000002000000000000000000000000000080000
            ],
          freelyPackedNat%[
              0x10000000000000,
              0x0000000000000000000010000000000000000000000000000000000040100000,
              0x0000200000000000000000000000000000000000000000000400000000000040,
              0x0000000000000000000008000000000000000000000010000000000000000000
            ],
          freelyPackedNat%[
              0x40000,
              0x0000000000000000000010000000000000000000000000000000000000000000,
              0x0000000008000000000000000000000000000000000000000001000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x4004004204400402440006000244804,
          0x0404400440422000440002404004402000482404004040604040000044440000,
          0x4040024404002000406004000404800020064004044042004404004064404440,
          0x0000004000000200400044000044000400000200000440600040024440000040
        ],
          freelyPackedNat%[
              0x2000228600000204a001000000008,
              0x810408040042a20041822120422442200040240c010801404008800000000120,
              0x000020040800208000000010880802802002000204404100010c004029504440,
              0x0800000023002080000008900102810201000000080800000040000001080000
            ],
          freelyPackedNat%[
              0x410009508240040801a0022100c4808,
              0x040448000008a000008010001001020802080805000000101000800104048010,
              0x0040200504000028002004082c0c000000049004040810000402084000000000,
              0x000000000180000008000c000040000608000001020010000000000000000000
            ],
          freelyPackedNat%[
              0x4003180000400000008200084802,
              0x0000100000480008008211408204c00800080000010840000000000000040110,
              0x404030400c000088004004080000820100000014000000804401000024400040,
              0x0000000000022000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4004000908010004080040000,
              0x0000000000000000080000200000000000000000004000000040000040000000,
              0x8000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x640440440064064004440444400460,
            0x6240044024044444804444042440040464244040660604042404446400204446,
            0x0424442040444444240442464060644644402440402404640040442400060004,
            0x44e4442444444444044420444600446064644444446004046604640004466424
          ],
          freelyPackedNat%[
              0x9488300c78885044980010025800340,
              0x2a008388810441c4801448040d880d04ed84c1d2a8a202888da241ae0b106c4a,
              0x01bc0d8ac1d4cd040904a30201806d480bc805e8a9b00c448240c184000a018e,
              0x03f6e11c0c0cc948a51a816800806480c0e44d0ec500819e81186d8004b68980
            ],
          freelyPackedNat%[
              0xac3b208002f50a5924180d6342b2e0,
              0x523a25a988a11070b264408129923480e40040e010a082082130614838804282,
              0x158004aa317cc90489085b250240597e196005a1e884a068ba40a00990a1b138,
              0xf4e020810401d0282150114914204880a04061acd0d1a318d2241029b0000000
            ],
          freelyPackedNat%[
              0x2140400a200559012c040010b040,
              0x001880e38101000000290005090a14030c01012060948008852452003a006a46,
              0x129c0082a34040448d96822150725d401da90088398724031890649d82a99826,
              0x91058618805c0502808f800602101209101b8000000000000000000000000000
            ],
          freelyPackedNat%[
              0xa8c08008181d90a00a4030904000490,
              0x5802200014a419b5300004020040091000840210880124040a81009080001001,
              0x0003000000011213100000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x422cc8e2c6260e6620aac6a046682aa,
            0xe2884804ec4aaa460a8222c8e0a08ee42a2420caa24ee62a644a88a440ec222c,
            0x6aa4c66c8cca2ca864662e06ae286ac2a4c2680e8668c62a4c6a82ec0cc2ee44,
            0x8e280c682aa6460866a46ce0a24aacac28a0c2a06eac082628c826cacc2aa468
          ],
          freelyPackedNat%[
              0x9012921274493aa50609b2a848da04,
              0x65140b1494d20508831cb5285310c2c830582814e32c1e525030d10296189186,
              0x82d074061018484895a84898901ca00207129d30b45051800a8c1ac0e0d0c352,
              0x00f27c88d3003404287609103b0e10b2152c11c20c10105072d0a10409101000
            ],
          freelyPackedNat%[
              0x1010a51008020420253010002088380,
              0x001250048111011044001009020704082051d411000011100001400014112812,
              0x0801650308101140000302811100001000841100000100200205004005010000,
              0x053140109101008010100001004801202040100180854a000001000000000000
            ],
          freelyPackedNat%[
              0x1000100842001000a040010008000,
              0x0001002400410000400000080002000100000000210010000000002100100000,
              0x0810804001000000000100000020000110000800100001090100101000000000,
              0x0008000000000001000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x8000000000000000040000001,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x400000000000000040000000800,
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

/-- Chunk 1 of the table `candidate12UpgradeOldFamily42DenseB`. -/
private def candidate12UpgradeOldFamily42DenseBChunk1 : BitPlane.Words :=
  [freelyPackedNat%[
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
        3 × 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
      freelyPackedNat%[
          0xccccccccccccccccccccccccccccccc,
          3 × 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
        ],
      freelyPackedNat%[
          0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
          3 × 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
        ],
      freelyPackedNat%[
          0xf00ff00ff00ff00ff00ff00ff00ff00,
          3 × 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
        ],
      freelyPackedNat%[
          0xfff0000ffff0000ffff0000ffff0000,
          3 × 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
        ],
      freelyPackedNat%[
          0xfffffff00000000ffffffff00000000,
          3 × 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
        ],
      freelyPackedNat%[
          0xfffffffffffffff0000000000000000,
          3 × 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
        ],
      freelyPackedNat%[
          3 × 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
        ],
      freelyPackedNat%[
          0xfffffffffffffffffffffffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
      freelyPackedNat%[
          0xfffffffffffffffffffffffffffffff,
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]]

private def candidate12UpgradeOldFamily42DenseB : BitPlane.InitialBatch :=
  ⟨candidate12UpgradeOldFamily42DenseBChunk0, candidate12UpgradeOldFamily42DenseBChunk1,
    freelyPackedNat%[
        0x7ffffffffffffffffffffffffffffff,
        3 × 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    []⟩
/-- The candidate 12 upgrade old family 42 dense index data used in the quadratic-form certificates.
-/
def candidate12UpgradeOldFamily42DenseIndex (j : Fin 16) : Fin 751 :=
  ⟨717 + j.val, by omega⟩
private def candidate12UpgradeOldFamily42DenseT (j : Fin 16) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]],
          ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, -1], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]],
          ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
          ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 1], ![0, 0, 0, -1]],
          ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 1], ![0, 0, 0, 1]],
          ![![1, 0, 0, -1], ![0, 1, 0, -1], ![0, 0, 1, 1], ![0, 0, 0, -1]],
          ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 1], ![0, 0, 0, 1]],
          ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, -1], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    j.val 0
private theorem candidate12UpgradeOldFamily42DenseChecked :
    ∀ j : Fin 16,
      matrixSubformCheck
          (candidate12UpgradeOldTarget (candidate12UpgradeOldFamily42DenseIndex j))
          candidate12NaturalPrimeExample07Matrix (candidate12UpgradeOldFamily42DenseT j) =
        true :=
  by decide +kernel

theorem candidate12UpgradeOldFamily42Dense_universal_of_comp (j : Fin 16) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate12UpgradeOldTarget
            (candidate12UpgradeOldFamily42DenseIndex j)).toQuadraticForm') :
    Universal Q :=
  by
  apply
    universal_of_dense_squarefree_initial (A := candidate12NaturalPrimeExample07Matrix)
      (C := candidate12UpgradeOldFamily42DenseC) (by decide +kernel)
      candidate12UpgradeOldFamily42DenseB 891 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) _ hc (f.comp (candidate12UpgradeOldFamily42DenseT j).toLin')
      (splitPrime_subform_lift _ (candidate12UpgradeOldFamily42DenseChecked j) f hf)
  intro n hs hn
  exact
    primeRegularQuaternary_represents_squarefree_tail
      candidate12NaturalPrimeExample07Tail_checked hs hn

end Freely290
