/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate12NaturalPrimeExample05Core
public import LeanPool.Freely290.Candidate12UpgradeTargets
public import LeanPool.Freely290.SplitPrimeSubform
public import LeanPool.Freely290.DenseSquarefreeInitial

/-! # Candidate 12 upgrade old family 40 dense

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

private def candidate12UpgradeOldFamily40DenseC : CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -2, -1, -1, 1⟩
private def candidate12UpgradeOldFamily40DenseB : BitPlane.InitialBatch :=
  ⟨⟨⟨[freelyPackedNat%[
      0x2ae22a8ecaeae86aecaa2aae4aaaa2a6eaa28e4aaa4ea6aaa2ac8ea,
      0x002a0aaa622eeaceaaa8e2eaeaeea62eaaaaa6a228aeaaeca2a46e22eaae20aa,
      0x60e6aaa2aeca8ae68a6aa2ae4ea04282aaea2e4eaa6ae6a8ea2eea26a2c6aaa6
    ],
          freelyPackedNat%[
              0x3be941ebebc28d6f6987b7ecf4c91dcba90282a0b0848323662c2dc,
              0x72fe18bcd7b4f6b4803211b00904fd92969af6b887faf87eb15ac394d8381200,
              0x197672facebcdd78553810922a14c1169edc2c345108c3709a3a7cd4b014ab10
            ],
          freelyPackedNat%[
              0xbbf0e00c416402504544782610be188a89296a512848232e6b2bfc,
              0x726f9b3ef7afdd0c66fcffce4a9f892c49c7804140cc70281b0a6a9d69194606,
              0x1863bef2ec77da7e27dbf368d5a12d44781380044a09816878bedebb46e14000
            ],
          freelyPackedNat%[
              0x3a95e73f3fdca952fbe70c6d92741e3fc3e8281ac96776d05840502,
              0x451390060001429710600080082c4b40098690902c0c70a15a0e6a8de9b8d626,
              0x89d7feea7ef9dffeffe577fefcb7fed9c7a46ffa317224870500000000000000
            ],
          freelyPackedNat%[
              0x316efcf877fefd7fdf9bfb6fffbffee56b7effff73fbf5ebbebfeed,
              0x37ac4bb9f2fead60ef9ef977f7d334bee679666bc3338e56a0f0852212062999,
              0x6200010500000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x200000000000000000000000000000008000000000,
            0x8000200000000000000000000000000000000000000000000000000000000000,
            0x0000000000002000000000000000002000000000000000000000000000000000
          ],
          freelyPackedNat%[
              0x40000000100000,
              0x8000200000000000000000000000000000000000000000000000000000400000,
              0x0000000000002000000000000000002000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x8040100000,
              0x0000200000000000000000000000000000000000000000000400000000000040,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x422000440002404004402000482404004040604040008044440000,
          0x4040024404002000406004000404000020064004040042004404004064404040,
          0x0000004000000200000044000044000400000200000440600040020440000040
        ],
          freelyPackedNat%[
              0x42a20041822120422442600048240c010801404008800000000120,
              0x000020040000208000000010880802802002000204004100010c004029504040,
              0x0800000023002080000000900002810201000000080800000040000001000000
            ],
          freelyPackedNat%[
              0x8a000008000001001020802000804000000101000800104048010,
              0x0040200504000028002004082c0c000000049004040810000402084000000000,
              0x0000000001800000080004000040000608000001020000000000000000000000
            ],
          freelyPackedNat%[
              0x480008008201408204c04800000000010840000000000000040110,
              0x4040304004000088004004080000020100000014000000804400000004400040,
              0x0000000000022000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x80000200000000000000000004000000040008040000000,
              0x8000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x44444804444042440040464244040660624042404446400204446,
            0x0424402040444444240442424060e44644402440402404640040442400060004,
            0x40e4442444444444044420444600446064644444406004046604640004466024
          ],
          freelyPackedNat%[
              0x10441c4001448040d880d04ed84c1d2a8a202888da2412e0b106c4a,
              0x01bc098ac1d4cd040904a3020180ed480bc804e8a9b00c448240c184000a058e,
              0x03f6e11c0c0cc948a51a816800806480c0e44d0ec100819e81186c8004b68980
            ],
          freelyPackedNat%[
              0xa11070b264408129923480e40040e010a082082130614838804282,
              0x158000aa317cc90489085b250240d97e196004a1e8c4a068ba40a00990a1b138,
              0xf06020810401d0282150114814204880a04061acd0d1a318d2241069b0000000
            ],
          freelyPackedNat%[
              0x101000000290005090a14020c01012060948008852452003a006a46,
              0x129c0082a34040448d9682215072dd401da9008839c724031890649d82a99c26,
              0x91058618805c0502808f800603101209101b8000000000000000000000000000
            ],
          freelyPackedNat%[
              0xa419b5300004020040091000840211880104040a81001080001001,
              0x0003000000011213100000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x4aaa460a8222c8e0a08ea42a2420caa24ee62a644a88a440ec222e,
            0x6aa4c26c84ca2ca864662e06ae28eac2a4c2680e8628c62a4c6a82ec2cc2ea44,
            0x8a280c682aa6460866a464e0a24aacac28a0c2a06aac08262ac8268acc22a068
          ],
          freelyPackedNat%[
              0xd20508031ca5285310c2c830502814e32c1e525030d10296189186,
              0x82d070061018484895a84898901c200207129c30b41051800a8c1ac0c0d0c752,
              0x00f27c98d3003404687601103a0e10b2152c11c20810005070d0a00409101000
            ],
          freelyPackedNat%[
              0x111011044000009020704082059d410000011100001400014112810,
              0x0801610300101140000302811100001000841000000100200204004005010000,
              0x01b140009101008010100000004801202040100180854a000001000000000000
            ],
          freelyPackedNat%[
              0x410000400000080002000000000000210010000000002100100000,
              0x0810804001000000000100000020000110000800100001090100101000000000,
              0x0008000000000001000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x800000000000004000080000000020000000008000000002,
            0x0000040000000000000000040000800000000000004000000000000020000400,
            0x0480000000000000400000000000000000000000040000000200004000000400
          ],
          freelyPackedNat%[
              0x2,
              0x0000040000000000000000000000000000000100004000000000000000000000,
              0x0000001000000000000000000100000000000000040000000000010000000000
            ],
          freelyPackedNat%[
              0x1000000000000000000000000,
              0x0000040000000000000000000000000000000100000000000000000000000000,
              0x0400000000000000000000010000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x100000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩⟩,
    [freelyPackedNat%[
        0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
        2 × 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
      freelyPackedNat%[
          0xcccccccccccccccccccccccccccccccccccccccccccccccccccccc,
          2 × 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
        ],
      freelyPackedNat%[
          0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
          2 × 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
        ],
      freelyPackedNat%[
          0x300ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
          2 × 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
        ],
      freelyPackedNat%[
          0x3ff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
          2 × 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
        ],
      freelyPackedNat%[
          0xffffffff00000000ffffffff00000000ffffffff00000000,
          2 × 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
        ],
      freelyPackedNat%[
          0x3ffffff0000000000000000ffffffffffffffff0000000000000000,
          2 × 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
        ],
      freelyPackedNat%[
          0x3ffffffffffffffffffffff00000000000000000000000000000000,
          2 × 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
        ],
      freelyPackedNat%[
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffff,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffff,
        2 × 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    [⟨0x80000, [true, true, false, false, true]⟩,
      ⟨0x10000000000000000000, [false, false, true, true, false, false, true]⟩,
      ⟨0x8000000000000000000000000000000000000000000,
        [true, true, false, true, false, true, false, true]⟩,
      ⟨freelyPackedNat%[
          0x1000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
        [false, false, false, false, true, true, false, false, true]⟩,
      ⟨freelyPackedNat%[
          0x8000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
        [true, true, false, true, true, false, true, true, true]⟩,
      ⟨freelyPackedNat%[
          0x10000000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ],
        [false, false, true, true, false, true, false, true, false, true]⟩]⟩
/-- The candidate 12 upgrade old family 40 dense index data used in the quadratic-form certificates.
-/
def candidate12UpgradeOldFamily40DenseIndex (j : Fin 2) : Fin 751 :=
  ⟨714 + j.val, by omega⟩
private def candidate12UpgradeOldFamily40DenseT (j : Fin 2) : Matrix (Fin 4) (Fin 4) ℤ :=
  (#[![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
          ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]] :
        Array (Matrix (Fin 4) (Fin 4) ℤ)).getD
    j.val 0
private theorem candidate12UpgradeOldFamily40DenseChecked :
    ∀ j : Fin 2,
      matrixSubformCheck
          (candidate12UpgradeOldTarget (candidate12UpgradeOldFamily40DenseIndex j))
          candidate12NaturalPrimeExample05Matrix (candidate12UpgradeOldFamily40DenseT j) =
        true :=
  by decide +kernel

theorem candidate12UpgradeOldFamily40Dense_universal_of_comp (j : Fin 2) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate12UpgradeOldTarget
            (candidate12UpgradeOldFamily40DenseIndex j)).toQuadraticForm') :
    Universal Q :=
  by
  apply
    universal_of_dense_squarefree_initial (A := candidate12NaturalPrimeExample05Matrix)
      (C := candidate12UpgradeOldFamily40DenseC) (by decide +kernel)
      candidate12UpgradeOldFamily40DenseB 729 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) _ hc (f.comp (candidate12UpgradeOldFamily40DenseT j).toLin')
      (splitPrime_subform_lift _ (candidate12UpgradeOldFamily40DenseChecked j) f hf)
  intro n hs hn
  exact
    primeRegularQuaternary_represents_squarefree_tail
      candidate12NaturalPrimeExample05Tail_checked hs hn

end Freely290
