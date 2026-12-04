/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.GeneratedCandidate12RemainingNeighbor09Residues
public import LeanPool.Freely290.DenseSquarefreeInitial

/-! # Candidate 12 remaining neighbor 09 window

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

private def candidate12RemainingNeighbor09WindowC : CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -4, -1, -5, 2⟩
private def candidate12RemainingNeighbor09WindowB : BitPlane.InitialBatch :=
  ⟨⟨⟨[freelyPackedNat%[
      0x200292006808028028400ae4002802880488002a0a2,
      0x0208420808222282081808008020880002220282820200080000000000000000
    ],
          freelyPackedNat%[
              0x30212200029028001005be200015a480005380a090,
              0x279802400020209008001a108024092000020042000200400000000000000000
            ],
          freelyPackedNat%[
              0x200100504080010600000911a000041408004410800,
              0x8004000000000000106000000000000214014001400000000000000000000000
            ],
          freelyPackedNat%[
              0x40000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x10a0288680022828802a20000282a12020208284004,
            0x186288a0b2188508a28064ca284822008808ac082d042ab2c88868c51808ab0e
          ],
          freelyPackedNat%[
              0x84608784064841102c000019808023a3000105001,
              0x00028c30005c9c08230485081e1026006898300c2c203496ecda79c61e21f3e0
            ],
          freelyPackedNat%[
              0x1094088f14063c0112b984000a468000a0120000148,
              0x400000074080406000030000418140c90104003010d8810112258620e1d60400
            ],
          freelyPackedNat%[
              0x848050003108000400000000010000000400000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x10e04301030400404141602011184c005a24c02,
          0x50ca301452100a401a16c08006402c8e05000000041840600200004000880044
        ],
          freelyPackedNat%[
              0x10520001038290405820622809085c080aac203,
              0x51a2a00d10290820883290080540958485100090000850c00080000000000000
            ],
          freelyPackedNat%[
              0x103400221a804100d02238a8101602402902010008,
              0x0a00040000024001000000000000002000004200000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x1834840c00148020220800040c06840080000501054,
            0x0400414204c4859c05002c61500240405080a46021868414503add377562e190
          ],
          freelyPackedNat%[
              0x18a4850488109020020000001814800080020101184,
              0x000001828980801804800971b80140504000904bb1a20804d1290f3ec0310000
            ],
          freelyPackedNat%[
              0x1e1886010006c02000918400048200c380208002100,
              0x04100a20000024024040000200140201224b08044a41020b0c00000000000000
            ],
          freelyPackedNat%[
              0x2040200010402009002400000040000001440040000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x120a044001a082022880c92f82a028824a0af621208,
            0xa0a21164024820300a20a241a4804824300804020120804020100f7fbe4023f8
          ],
          freelyPackedNat%[
              0x120b0442012883422901c92d82a028974e083601208,
              0x30a2114402ec20380a24a24124804824300804020120804020100fffffbfd800
            ],
          freelyPackedNat%[
              0x13081412210180d4205039d4630c57a810b1099ccf7,
              0x4b5dee9b6d13dbc7f5db5dbe5b7fb7dbcff7fbfdfedf7fbfdfeff00000000000
            ],
          freelyPackedNat%[
              0x2cf4ebadde567c29d62e04001c528040a1440042100,
              0x0400000080000400000000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x40000040000000000040000000,
          0x0000082200808008400000600000008000004000000000000000000000080000
        ],
          freelyPackedNat%[
              0x40000000000000000000000000000000000000,
              0x0000082200808008400000600000408042010000000000000000000000000000
            ],
          freelyPackedNat%[
              0x9180040084000300228101044,
              0x0010018041440004000040008400810400000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x1e68c8a88640dc68c20c0c80a852c04c88c02848802,
            0x098c240800214a80804a8a9c030e203a08c4bcad79ea90a80f6f806fb0b78780
          ],
          freelyPackedNat%[
              0x18dc61255016a40180220080a000404c0880285a802,
              0x0f8c240880234a81987a9a9c036e3c1899f6bd7ebff5af17f0100e8040400000
            ],
          freelyPackedNat%[
              0x3fffbbdfbffffbff7b6c767b5f7bbfb0f75956a47b9,
              0xf063d2553e183172278525037891024120080000000000000000000000000000
            ]]⟩⟩,
    [freelyPackedNat%[
        0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
      freelyPackedNat%[
          0xcccccccccccccccccccccccccccccccccccccccccc,
          0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
        ],
      freelyPackedNat%[
          0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
          0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
        ],
      freelyPackedNat%[
          0x300ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
          0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
        ],
      freelyPackedNat%[
          0xffff0000ffff0000ffff0000ffff0000ffff0000,
          0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
        ],
      freelyPackedNat%[
          0x3ff00000000ffffffff00000000ffffffff00000000,
          0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
        ],
      freelyPackedNat%[
          0xffffffffffffffff0000000000000000,
          0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
        ],
      freelyPackedNat%[
          0x3ffffffffff00000000000000000000000000000000,
          0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x3ffffffffffffffffffffffffffffffffffffffffff,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x1ffffffffffffffffffffffffffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    []⟩

theorem candidate12RemainingNeighbor09Window_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12RemainingNeighbor09Matrix.toQuadraticForm') :
    Universal Q :=
  universal_of_dense_squarefree_initial (A := candidate12RemainingNeighbor09Matrix) (C :=
    candidate12RemainingNeighbor09WindowC) (by decide +kernel)
    candidate12RemainingNeighbor09WindowB 425 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (fun _ hs hn ↦ candidate12RemainingNeighbor09Tail.represents_squarefree_tail hs hn) hc
    f hf

end Freely290
