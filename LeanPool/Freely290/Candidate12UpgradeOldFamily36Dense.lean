/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate12NaturalPrimeExample01Core
public import LeanPool.Freely290.Candidate12UpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.DenseSquarefreeInitial

/-! # Candidate 12 upgrade old family 36 dense

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

private def candidate12UpgradeOldFamily36DenseC : CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -3, -1, -2, 7⟩
private def candidate12UpgradeOldFamily36DenseB : BitPlane.InitialBatch :=
  ⟨⟨⟨[freelyPackedNat%[
      0x2e262eaaaaa6a228aeaaeca2a46e22eaae20aa,
      0x60e6aaa2aeca8ae68a6aaaae4ea04282aaea2e4eaa6ae6a8ea2eea26a2ceaaa6
    ],
          freelyPackedNat%[
              0x4fd92969af6b887baf87eb15ac394f8381200,
              0x19f672facebcdd78153810922a14c1169edc2c345108d370983a7c94b01cab10
            ],
          freelyPackedNat%[
              0x1f092c49c7804140cc70281b0b6a9d49194206,
              0x18e3bee2ec77da7e67dbf368d4a12d44781380044a0991687abedefb46e14000
            ],
          freelyPackedNat%[
              0x2c4b40098690902c4c70a15a0f6a8dc9b8d626,
              0x89d7fefa7ef9dffeffe57ffefdb7fed9c7a46ffa317224870500000000000000
            ],
          freelyPackedNat%[
              0x13b4bee679666bc3338e56a0f0852212062999,
              0x6200010500000000000000000000000000000000000000000000000000000000
            ]],
        [0x2000000000000000002000000000000000000000000000000000,
          0x4000000000000000002000000000000000002000000000000000000000000000000000,
          freelyPackedNat%[
              0x400000000000040,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x4000020064004040042004404004064404040,
          0x0000004000000200000044000044000400000200000440600040020440000040
        ],
          freelyPackedNat%[
              0x802802002000204004100010c004009504040,
              0x0800000023002080000000900002810201000000080800000040000001000000
            ],
          freelyPackedNat%[
              0xc000000049004040810000402084000000000,
              0x0000000001800000080004000040000608000001020000000000000000000000
            ],
          freelyPackedNat%[
              0x20100000014000000804400000024400040,
              0x0000000000022000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x20e44644402440402404640040442400060004,
            0x44e44424444444440444284446004460646444444460040464046400044e6424
          ],
          freelyPackedNat%[
              0xed480bc805e8a9b00c448240c184000a018e,
              0x0376e10c0c0cc948a51a896800806480c0e44d0ec500919e83186d8004b68980
            ],
          freelyPackedNat%[
              0x597e196005a1e884a068ba41a00990a1b538,
              0xf46020910401d0282150114914204880a04061acd0d1a318d0241029b0000000
            ],
          freelyPackedNat%[
              0x32dd401da90088398724031890649d82a99c26,
              0x91058608805c0502808f800602101209101b8000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x800000000000000000000000000000000400,
          0x0080000000000000000008000000000000000000000000000000000000080000
        ],
          0x8000000000000000000000010000000000000000000,
          freelyPackedNat%[
              0x1000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x286ac2a4c2680e8628c62a4c6a82ec0cc2ea44,
            0x8a280c682aa6460826a464e0a24aacac28a0c2a06aac08262ac8268acc22a068
          ],
          freelyPackedNat%[
              0x1c200207129c30b41051800a8c1ac0e0d0c352,
              0x00727c98d3003404287601103a0e10b2152c11c20810005070d0a00409101000
            ],
          freelyPackedNat%[
              0x1000841000000100200204004005010000,
              0x013140009101008010100000004801202040100180854a000001000000000000
            ],
          freelyPackedNat%[
              0x20000110000800100001090100101000000000,
              0x0008000000000001000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x800000000000004000000000000020000400,
            0x0480000000000000400008000000000000000000040000000200004000080400
          ],
          freelyPackedNat%[
              0x100004000000000000000000000,
              0x0000001000000000000008000100000000000000040010000000010000000000
            ],
          freelyPackedNat%[
              0x100000000000001000000000000,
              0x0400000000000000000000010000000000000000000000000000000000000000
            ]]⟩⟩,
    [freelyPackedNat%[
        0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
      freelyPackedNat%[
          0xccccccccccccccccccccccccccccccccccccc,
          0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
        ],
      freelyPackedNat%[
          0x30f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
          0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
        ],
      freelyPackedNat%[
          0xff00ff00ff00ff00ff00ff00ff00ff00ff00,
          0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
        ],
      freelyPackedNat%[
          0x3f0000ffff0000ffff0000ffff0000ffff0000,
          0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
        ],
      freelyPackedNat%[
          0xffffffff00000000ffffffff00000000,
          0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
        ],
      freelyPackedNat%[
          0xffffffffffffffff0000000000000000,
          0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
        ],
      freelyPackedNat%[
          0x3fffff00000000000000000000000000000000,
          0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x3fffffffffffffffffffffffffffffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x1fffffffffffffffffffffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    []⟩
/-- The candidate 12 upgrade old family 36 dense index data used in the quadratic-form certificates.
-/
def candidate12UpgradeOldFamily36DenseIndex (j : Fin 10) : Fin 751 :=
  ⟨688 + j.val, by omega⟩
private def candidate12UpgradeOldFamily36DenseT (j : Fin 10) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -3], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    j.val 0
private theorem candidate12UpgradeOldFamily36DenseChecked :
    ∀ j : Fin 10,
      matrixSubformCheck
          (candidate12UpgradeOldTarget (candidate12UpgradeOldFamily36DenseIndex j))
          candidate12NaturalPrimeExample01Matrix (candidate12UpgradeOldFamily36DenseT j) =
        true :=
  by decide +kernel

theorem candidate12UpgradeOldFamily36Dense_universal_of_comp (j : Fin 10) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate12UpgradeOldTarget
            (candidate12UpgradeOldFamily36DenseIndex j)).toQuadraticForm') :
    Universal Q :=
  by
  apply
    universal_of_dense_squarefree_initial (A := candidate12NaturalPrimeExample01Matrix)
      (C := candidate12UpgradeOldFamily36DenseC) (by decide +kernel)
      candidate12UpgradeOldFamily36DenseB 405 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) _ hc (f.comp (candidate12UpgradeOldFamily36DenseT j).toLin')
      (splitPrime_subform_lift _ (candidate12UpgradeOldFamily36DenseChecked j) f hf)
  intro n hs hn
  exact
    primeRegularQuaternary_represents_squarefree_tail
      candidate12NaturalPrimeExample01Tail_checked hs hn

end Freely290
