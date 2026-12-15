/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate12NaturalPrimeExample03Core
public import LeanPool.Freely290.Candidate12UpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.DenseSquarefreeInitial

/-! # Candidate 12 upgrade old family 38 dense

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

private def candidate12UpgradeOldFamily38DenseC : CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -1, -1, -1, 6⟩
private def candidate12UpgradeOldFamily38DenseB : BitPlane.InitialBatch :=
  ⟨⟨⟨[freelyPackedNat%[
      0xa4ea6aaa2ac8ea,
      0x002a0aaa622eeaceaaa8e2eeeaeea62eaaaaa6a228eeaaeca2a46e22caae24aa,
      0x6066aaa2aeca8ae68a6aa2ae4ea04282aaea2e4eaa6ae6a8ea2eea66a2c6aaa6
    ],
          freelyPackedNat%[
              0x848323662c2de,
              0x72fe18bcd7b4f6b4803211b409047d92969af6b887baf87eb15ac394d8381200,
              0x197672facebcdd78153810922b14c1169edc2c345108c370983a7cd4b014ab10
            ],
          freelyPackedNat%[
              0x2848a32e6b2bfe,
              0x726f9b3ef7afdd0c66fcffce4a9f892c49c78041408c70281b0a6a9d49194206,
              0x1863bee2ec77da7e67dbf368d5a12d44781380044a0981687abedebb46e14000
            ],
          freelyPackedNat%[
              0x9677ed05840502,
              0x451390060001429710600084082c4b40098690902c4c70a15a0e6a8dc9b8d226,
              0x8957fefa7ef9dffeffe577fefcb7fed9c7a46ffa317224870500000000000000
            ],
          freelyPackedNat%[
              0x3fbf5ebbebfeed,
              0x37ac4bb9f2fead60ef9ef973f7d3b4bee679666bc3338e56a0f0852212062d99,
              0x6280010500000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x8000200000000000000000000000000000000000000000000000000000000000,
            0x0000000000002000000000000000002000000000000000000000000000000000
          ],
          freelyPackedNat%[
              0x40000000100000,
              0x8000200000000000000000000000000000000000000000000000000020400000,
              0x0000000000002000000000000000002000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40100000,
              0x0000200000000000000000000000000000000000000000000400000000000040,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x40008044440000,
          0x4040024404002000406004000404000020064004040042004404004064404040,
          0x0000004000000200000044000044000400000200000440600040020440000040
        ],
          freelyPackedNat%[
              0x8808000000120,
              0x000020040000208000000014880802802002000204004100010c004029504040,
              0x0800000023002080000000900002810201000000080800000040000001000000
            ],
          freelyPackedNat%[
              0x800104048010,
              0x00402005040000280020040c2c0c000000049004040810000402084000000000,
              0x0000000001800000080004000040000608000001020000000000000000000000
            ],
          freelyPackedNat%[
              0x8000040110,
              0x4040304004000088004004080000020100000014000000804400000024400040,
              0x0000000000022000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40000040000000,
              0x8000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x4446400204446,
            0x0424402048444444240442424060e44644402440402404640040442400060004,
            0x40e44424444444440444284446004460646444444060040466046400044e6024
          ],
          freelyPackedNat%[
              0xa2412e0b106c4a,
              0x01bc098ac1d4cd040904a3020180ed480bc804e8a9b00c448240c184000a058e,
              0x0376e11c0c0cc948a51a896800806480c0e44d0ec100919e81186c8004b68980
            ],
          freelyPackedNat%[
              0x30614838804282,
              0x158000aa397cc90489085b210240d97e196004a1e8c4a068ba41a00990a1b538,
              0xf0e020810401d0282150114814204880a04061acd0d1a318d2241069b0000000
            ],
          freelyPackedNat%[
              0x2452003a006a46,
              0x129c0082a34040448d96822150725d401da9008839c724031890649d82a99826,
              0x91058618805c0502c08f800603101209101b8000000000000000000000000000
            ],
          freelyPackedNat%[
              0x81001080001001,
              0x0003000000011213100000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x2,
          0x0000000000000000000000000000800000000000000000000000000000000400,
          0x0000000000000000000000000000000000000000000000000200000000000000
        ],
          freelyPackedNat%[
              0x2,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000001000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x4a882440ec222c,
            0x6aa4c26c8cca2ca864662e02ae286ac2a4c2680e8628c62a4c6a82ec0cc2ea44,
            0x8a280c682aa6460826a46ce0a24aacac28a0c2a06aac082628c8268acc2aa068
          ],
          freelyPackedNat%[
              0x30d10296189184,
              0x82d070061018484895a84898901c200207129c30b41051800a8c1ac0e0d0c352,
              0x00727c88d3003404287609103a0e10b2152c11c20810105070d0a00409101000
            ],
          freelyPackedNat%[
              0x1400014112810,
              0x0801610308101140000302811100001000841000000100200205004005010000,
              0x013140009101008010100000004801202040100180854a000001000000000000
            ],
          freelyPackedNat%[
              0x2100100000,
              0x0810804001000000000100000020000110000800100001090100101000000000,
              0x0008000000000001000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x8000000002,
            0x0000040008000000000000040000800000000000004000000000000020000400,
            0x0480000000000000400008000000000000000000040000000200004000080400
          ],
          freelyPackedNat%[
              0x2,
              0x0000040000000000000000000000000000000100004000000000000000000000,
              0x0000001000000000000008000100000000000000040010000000010000000000
            ],
          freelyPackedNat%[
              0x40008000000000000000000000000000100000000000001000000000000,
              0x0400000000000000000000010000000000000000000000000000000000000000
            ]]⟩⟩,
    [freelyPackedNat%[
        0xaaaaaaaaaaaaaa,
        2 × 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
      freelyPackedNat%[
          0xcccccccccccccc,
          2 × 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
        ],
      freelyPackedNat%[
          0xf0f0f0f0f0f0f0,
          2 × 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
        ],
      freelyPackedNat%[
          0xff00ff00ff00,
          2 × 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
        ],
      freelyPackedNat%[
          0xff0000ffff0000,
          2 × 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
        ],
      freelyPackedNat%[
          0xffffff00000000,
          2 × 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
        ],
      freelyPackedNat%[
          2 × 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
        ],
      freelyPackedNat%[
          2 × 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
        ],
      freelyPackedNat%[
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
      freelyPackedNat%[
          0xffffffffffffff,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x7fffffffffffff,
        2 × 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    []⟩
/-- The candidate 12 upgrade old family 38 dense index data used in the quadratic-form certificates.
-/
def candidate12UpgradeOldFamily38DenseIndex (j : Fin 4) : Fin 751 :=
  ⟨706 + j.val, by omega⟩
private def candidate12UpgradeOldFamily38DenseT (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    j.val 0
private theorem candidate12UpgradeOldFamily38DenseChecked :
    ∀ j : Fin 4,
      matrixSubformCheck
          (candidate12UpgradeOldTarget (candidate12UpgradeOldFamily38DenseIndex j))
          candidate12NaturalPrimeExample03Matrix (candidate12UpgradeOldFamily38DenseT j) =
        true :=
  by decide +kernel

theorem candidate12UpgradeOldFamily38Dense_universal_of_comp (j : Fin 4) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate12UpgradeOldTarget
            (candidate12UpgradeOldFamily38DenseIndex j)).toQuadraticForm') :
    Universal Q :=
  by
  apply
    universal_of_dense_squarefree_initial (A := candidate12NaturalPrimeExample03Matrix)
      (C := candidate12UpgradeOldFamily38DenseC) (by decide +kernel)
      candidate12UpgradeOldFamily38DenseB 567 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) _ hc (f.comp (candidate12UpgradeOldFamily38DenseT j).toLin')
      (splitPrime_subform_lift _ (candidate12UpgradeOldFamily38DenseChecked j) f hf)
  intro n hs hn
  exact
    primeRegularQuaternary_represents_squarefree_tail
      candidate12NaturalPrimeExample03Tail_checked hs hn

end Freely290
