/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate12NaturalPrimeExample04Core
public import LeanPool.Freely290.Candidate12UpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.DenseSquarefreeInitial

/-! # Candidate 12 upgrade old family 39 dense

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

private def candidate12UpgradeOldFamily39DenseC : CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -1, -1, -4, 1⟩
private def candidate12UpgradeOldFamily39DenseB : BitPlane.InitialBatch :=
  ⟨⟨⟨[freelyPackedNat%[
      0xeae4aaaa2a6eaa28e4aaa4eaeaaa2ac8ea,
      0x002a0eaa6a2eeaceaaa8e2eaeaee262eaaaaa6a228aeaaeca2a46e22eaae20aa,
      0x64e6aaa2aeca8ae6ca6aaaae4ea04282aaea2e4eae6ae6a8ea2eea26a2ceaea6
    ],
          freelyPackedNat%[
              0x17ecf4491dcba90282a0b0848323662c2dc,
              0x72fe1cbcdfb4f6b4803211b00904fd92969af7b887baf87eb15ac394f8381200,
              0x197672facebcdd78153810922a14c1169edc2c345508d3709a3a7d94b01cab10
            ],
          freelyPackedNat%[
              0x382618be188a89296a512848232e6b2bfe,
              0x726f9f3effafdd0c66fcffca4a9f092c49c7814140cc70281b0b6a9d49194606,
              0x1ce3bef2ec77da7e67dbf369d4a12d44781380044a0991687abedefb46e14000
            ],
          freelyPackedNat%[
              0xc7d92741e2fc3e8281ac96776d05840500,
              0x451390060801429710600080082c4b40098690902c4c70a15a0f6a8de9b8d626,
              0x89d7fefa7ef9dffeffe57ffefdb7fed9c7a46ffa317224870500000000000000
            ],
          freelyPackedNat%[
              0x1f6fffbffef56b7effff73fbfdebbebfeef,
              0x37ac4bb9f2fead60ef9ef977f7d3b4bee679666bc3338e56a0f0852212062999,
              0x6200010500000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x8000200000000000000000000000000000000000000000000000000000000000,
            0x0000000000002000000000000000002000000000000000000000000000000000
          ],
          freelyPackedNat%[
              0x40000000100000,
              0x8000200000000000000000000000000000000000000000000000000000400000,
              0x0000000000002000000000000000002000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40100000,
              0x0000200000000000000000000000000000000000000000000400000000000040,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x2000482404004040604040000044440000,
          0x4040024404002000406004000404800020064004040042004404004044404040,
          0x0000004000000200000044000044000400000200000440600040020440000040
        ],
          freelyPackedNat%[
              0x200048240c010801404008800000000120,
              0x000020040000208000000010880802802002000204004100010c004009504040,
              0x0800000023002080000000900002810201000000080800000040000001000000
            ],
          freelyPackedNat%[
              0x802000804000000101000800104048010,
              0x00402005040000280020040c2c0c000000049004040810000402084000000000,
              0x0000000001800000080004000040000608000001020000000000000000000000
            ],
          freelyPackedNat%[
              0x800000000010840000000000000040110,
              0x4040304004000088004004080000020100000014000000804400000004400040,
              0x0000000000022000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4000000040000040000000,
              0x8000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x46424404066060404240444e400204446,
            0x0424402048444444240442424060644644402440402404640040442420060004,
            0x40e44424444444440444284446004460646444444060040466046400044e6024
          ],
          freelyPackedNat%[
              0x104ed84c1d2a8a202888da2412e0b106c4a,
              0x01bc0d8ac9d4cd040904a30201806d480bc804e8a9b00c448240c184000a018e,
              0x07f6e11c0c0cc948e51a816800806480c0e44d0ec500919e81186c8004be8d80
            ],
          freelyPackedNat%[
              0x80e40040e010a082082130614838804280,
              0x158004aa397cc90489085b210240597e196005a1e884a068ba41a009b0a1b538,
              0xf06020810401d0286150114814204880a04061acd4d1b318d0241129b0000000
            ],
          freelyPackedNat%[
              0x420c01012060948008852452003a006a44,
              0x129c0482ab4040448d96822150725d401da90188398724031891649da2a99c26,
              0x95858608805c0502808f880702101209101b8000000000000000000000000000
            ],
          freelyPackedNat%[
              0x11100840210880104040a81009080001001,
              0x0003000000011213100000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0xa42a2420caa24ee62a644a882440ec222c,
            0x6aa4c26c84ca2ca864662e06ae28eac2a4c2680e8668c62a4c6a82ec0cc2ee44,
            0x8a280c682aa6460826a464e0a24aacac28a0c2a06aac082628c826cacc22a068
          ],
          freelyPackedNat%[
              0x8830582814e32c1e525030d18296189184,
              0x82d070061018484895a84898901c200207129c30b45051800a8c1ac0c0d0c352,
              0x00727c88d3003404687601103b0e10b2152c11c20810005070d0a00409101000
            ],
          freelyPackedNat%[
              0x82051d411000011100001400014112810,
              0x0801610300101140000302811100001000841000000100200204004005010000,
              0x013140009101008010100000004801202040100180854a000001000000000000
            ],
          freelyPackedNat%[
              0x210010000000002100100000,
              0x0810804001000000000100000020000110000800100001090100101000000000,
              0x0008000000000001000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x4000080000000020000000008000000002,
            0x0000040008000000000000040000800000000000004000000000000020000400,
            0x0480000000000000400008000000000000000000040000000200004000080400
          ],
          freelyPackedNat%[
              0x2,
              0x0000040000000000000000000000000000000100004000000000000000000000,
              0x0000001000000000000008000100000000000000040010000000010000000000
            ],
          freelyPackedNat%[
              0x1000000000000000000000000,
              0x0000040008000000000000000000000000000100000000000001000000000000,
              0x0400000000000000000000010000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x100000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩⟩,
    [freelyPackedNat%[
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
        2 × 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
      freelyPackedNat%[
          0xcccccccccccccccccccccccccccccccccc,
          2 × 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
        ],
      freelyPackedNat%[
          0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
          2 × 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
        ],
      freelyPackedNat%[
          0x100ff00ff00ff00ff00ff00ff00ff00ff00,
          2 × 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
        ],
      freelyPackedNat%[
          0xffff0000ffff0000ffff0000ffff0000,
          2 × 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
        ],
      freelyPackedNat%[
          0xffffffff00000000ffffffff00000000,
          2 × 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
        ],
      freelyPackedNat%[
          0xffffffffffffffff0000000000000000,
          2 × 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
        ],
      freelyPackedNat%[
          0x1ff00000000000000000000000000000000,
          2 × 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
        ],
      freelyPackedNat%[
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x1ffffffffffffffffffffffffffffffffff,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0xffffffffffffffffffffffffffffffffff,
        2 × 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    []⟩
/-- The candidate 12 upgrade old family 39 dense index data used in the quadratic-form certificates.
-/
def candidate12UpgradeOldFamily39DenseIndex (j : Fin 4) : Fin 751 :=
  ⟨710 + j.val, by omega⟩
private def candidate12UpgradeOldFamily39DenseT (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    j.val 0
private theorem candidate12UpgradeOldFamily39DenseChecked :
    ∀ j : Fin 4,
      matrixSubformCheck
          (candidate12UpgradeOldTarget (candidate12UpgradeOldFamily39DenseIndex j))
          candidate12NaturalPrimeExample04Matrix (candidate12UpgradeOldFamily39DenseT j) =
        true :=
  by decide +kernel

theorem candidate12UpgradeOldFamily39Dense_universal_of_comp (j : Fin 4) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate12UpgradeOldTarget
            (candidate12UpgradeOldFamily39DenseIndex j)).toQuadraticForm') :
    Universal Q :=
  by
  apply
    universal_of_dense_squarefree_initial (A := candidate12NaturalPrimeExample04Matrix)
      (C := candidate12UpgradeOldFamily39DenseC) (by decide +kernel)
      candidate12UpgradeOldFamily39DenseB 648 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) _ hc (f.comp (candidate12UpgradeOldFamily39DenseT j).toLin')
      (splitPrime_subform_lift _ (candidate12UpgradeOldFamily39DenseChecked j) f hf)
  intro n hs hn
  exact
    primeRegularQuaternary_represents_squarefree_tail
      candidate12NaturalPrimeExample04Tail_checked hs hn

end Freely290
