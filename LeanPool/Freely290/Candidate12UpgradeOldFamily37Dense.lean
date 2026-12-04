/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate12NaturalPrimeExample02Core
public import LeanPool.Freely290.Candidate12UpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.DenseSquarefreeInitial

/-! # Candidate 12 upgrade old family 37 dense

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

private def candidate12UpgradeOldFamily37DenseC : CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -4, -1, -2, 2⟩
private def candidate12UpgradeOldFamily37DenseB : BitPlane.InitialBatch :=
  ⟨⟨⟨[freelyPackedNat%[
      0x2a6a2eeaceaaa8e2eaeaeea62eaaaaa6a228aeaaeca2a46e22eaae20aa,
      0x60e6aaa2aeca8ae68a6aaaae4ea04282aaea2e4eaa6ae6a8ea2eea26a2ceaaa6
    ],
          freelyPackedNat%[
              0x3cd7b4f6b4803211b00904fd92969af6b887baf87eb15ac394d8381600,
              0x197672facebcdd78153818922a14c1169edc2c345108d370983a7c94b014ab10
            ],
          freelyPackedNat%[
              0x3effafdd0c66fcffca4a9f892c49c7804140cc70281b0b6a9d49194606,
              0x18e3bee2ec77da7e67dbf368d4a12d44781380044a0981687abedefb46e14000
            ],
          freelyPackedNat%[
              0x60001429710600084082c4b40098690902c4c70a15a0e6a8de9b8d626,
              0x89d7fefa7ef9dffeffe577fefdb7fed9c7a46ffa317224870500000000000000
            ],
          freelyPackedNat%[
              0x39f2fead60ef9ef973f7d334bee679666bc3338e56a0f0852212062999,
              0x6200010500000000000000000000000000000000000000000000000000000000
            ]],
        [0x2000000000000000002000000000000000000000000000000000,
          0x4000000000000000002000000000000000002000000000000000000000000000000000,
          freelyPackedNat%[
              0x400000000000040,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x4404002000406004000404000020064004040042004404004044404040,
          0x0000004000000200000044000044000400000200000440600040020440000040
        ],
          freelyPackedNat%[
              0x40000208000000010880882802002000204004100010c004029504040,
              0x0800000023002080000000900002810201000000080800000040000001000000
            ],
          freelyPackedNat%[
              0x504000028002004082c0c000000049004040810000402084020000000,
              0x0000000001800000080004000040000608000001020000000000000000000000
            ],
          freelyPackedNat%[
              0x4004000088004004080000820100000014000000804400000004400040,
              0x0000000000022000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x2048444444240442464060644644402440406404640040442400060404,
            0x40644424444444444444284446004460646444444060040464046440044e6024
          ],
          freelyPackedNat%[
              0xac1d4cd040904a30601806d480bc804e8a9f00c448240c184000a018e,
              0x03f6e10c0c0cc948a51a896801806480c0e44d0ec100919e83186c8004b68980
            ],
          freelyPackedNat%[
              0x2a397cc90489085b250240597e196004a1e884a068ba41a00990a1b138,
              0xf06020910401d0282150114814204880a04061acd0d1a318d0241029b0000000
            ],
          freelyPackedNat%[
              0x2a34040448d96822550725d401da90088398724031890649d82a99826,
              0x91058608805c0502808f800602101209101b8000000000000000000000000000
            ],
          freelyPackedNat%[
              0x11213100000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x6c8cca2ca864662e06ae28eac2a4c2680e8628c62a4c6a82ec2cc2ee44,
            0x8a280c682aa6460826a46ce0a24aacac28a0c2a06aac08262ac8268acc2aa068
          ],
          freelyPackedNat%[
              0x61018484895a8489c901c200207129c30b41051800a8c1ac0c0d0c352,
              0x00f27c98d3003404287609103a0e10b2152c11c20810105070d0a00409101000
            ],
          freelyPackedNat%[
              0x308101140000302811100001000841000000100200205004005010000,
              0x013140009101008010100000004801202040100180854a000001000000000000
            ],
          freelyPackedNat%[
              0x4001000000000100000020000110000800100001090100101000000000,
              0x0008000000000001000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x8000000000000040000800000000000004000000000000020000400,
            0x0480000000000000400008000000000000000000040000000200004000080400
          ],
          freelyPackedNat%[
              0x100004000000000000000000000,
              0x0000001000000000000008000100000000000000040010000000010000000000
            ],
          freelyPackedNat%[
              0x8000000000000000000000000000100000000000001000000000000,
              0x0400000000000000000000010000000000000000000000000000000000000000
            ]]⟩⟩,
    [freelyPackedNat%[
        0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
      freelyPackedNat%[
          0x4ccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
          0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
        ],
      freelyPackedNat%[
          0x70f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
          0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
        ],
      freelyPackedNat%[
          0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
          0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
        ],
      freelyPackedNat%[
          0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
          0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
        ],
      freelyPackedNat%[
          0x7f00000000ffffffff00000000ffffffff00000000ffffffff00000000,
          0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
        ],
      freelyPackedNat%[
          0x7fffffffff0000000000000000ffffffffffffffff0000000000000000,
          0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
        ],
      freelyPackedNat%[
          0x7fffffffffffffffffffffffff00000000000000000000000000000000,
          0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    []⟩
/-- The candidate 12 upgrade old family 37 dense index data used in the quadratic-form certificates.
-/
def candidate12UpgradeOldFamily37DenseIndex (j : Fin 8) : Fin 751 :=
  ⟨698 + j.val, by omega⟩
private def candidate12UpgradeOldFamily37DenseT (j : Fin 8) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]],
          ![![1, 0, 0, -2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, -1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    j.val 0
private theorem candidate12UpgradeOldFamily37DenseChecked :
    ∀ j : Fin 8,
      matrixSubformCheck
          (candidate12UpgradeOldTarget (candidate12UpgradeOldFamily37DenseIndex j))
          candidate12NaturalPrimeExample02Matrix (candidate12UpgradeOldFamily37DenseT j) =
        true :=
  by decide +kernel

theorem candidate12UpgradeOldFamily37Dense_universal_of_comp (j : Fin 8) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate12UpgradeOldTarget
            (candidate12UpgradeOldFamily37DenseIndex j)).toQuadraticForm') :
    Universal Q :=
  by
  apply
    universal_of_dense_squarefree_initial (A := candidate12NaturalPrimeExample02Matrix)
      (C := candidate12UpgradeOldFamily37DenseC) (by decide +kernel)
      candidate12UpgradeOldFamily37DenseB 486 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) _ hc (f.comp (candidate12UpgradeOldFamily37DenseT j).toLin')
      (splitPrime_subform_lift _ (candidate12UpgradeOldFamily37DenseChecked j) f hf)
  intro n hs hn
  exact
    primeRegularQuaternary_represents_squarefree_tail
      candidate12NaturalPrimeExample02Tail_checked hs hn

end Freely290
