/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.GeneratedCandidate22Natural53Residues
public import LeanPool.Freely290.BitPlaneSquarefreeRows

/-! # Candidate 22 natural 53 packed

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private def candidate22Natural53PackedTail :=
  candidate22Natural53Tail.toPeriodicShiftTail

private def candidate22Natural53PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 7, 0, -2, 0, -2, -1, -1⟩

private def candidate22Natural53PackedStep : List Bool :=
  [false, false, true, false, false, false, true, true]

private def candidate22Natural53PackedB000 : BitPlane.InitialBatch :=
  ⟨⟨⟨[freelyPackedNat%[
      0x2bdb66c98b4104796d6e3bfeeaa200000000004aae86e646600031,
      0xba03d7ab0923333c08cccc4c52f917a6c4ccccdcb7ac66618c8cfffffbff7e84
    ],
          freelyPackedNat%[
              0x2de15264bc3f543dcaf442e4a4455555551551226867ca1d751418,
              0xad930c1b4e617b65292d22baa72a33ee61e96c058ffd4c0c1a86f5c88b56bc92
            ],
          freelyPackedNat%[
              0x31261be8e38efd3d25de542ae71227aa1d91021178db9a90669c22,
              0xf54c01fdc820692483adefe280f5727b4c13eac91fcac65063a2281453daa002
            ],
          freelyPackedNat%[
              0x1f083b02b1043fac78f69beee29546062524993a8a3786fa400294,
              0x11b41b94c3e42ad06a58a84be0735542b8a0aaa033ed50552a283eadab8f7422
            ],
          freelyPackedNat%[
              0x9a5dcd0a02f27f8657e04e0000aaea68a0c8000ae34641041c03,
              0xe0161fc0dc028008000203cc04fc206c0200000083500003c0003093fb236200
            ],
          freelyPackedNat%[
              0x26680000b0fcd8007a80380000027aa1f9300001afc9900138000,
              0x1414167f200000000000000904ad5a8000000000dc00000000001894d8d88000
            ],
          freelyPackedNat%[
              0x2edfcfff4f00000000000000000d8110000000025000000000002,
              0xcbe9e00000000000000003b6fb00000000000000000000000000436000000000
            ]],
        [freelyPackedNat%[
            0x1100800000000000000000000000000,
            0x0000000000100000040000000000000000000000000000000040000004000108
          ],
          freelyPackedNat%[
              0x40040400000000004140,
              0x0000000000080000000000000000000000000100000001000010000004000100
            ],
          freelyPackedNat%[
              0x8008208000000000806140,
              0x0000000000000400000000000000000000000000000000000000000000000008
            ],
          freelyPackedNat%[
              0x40040000000000080000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          0x20000000000000000000000000000000000000000000000000000000000000000000]⟩,
      ⟨[freelyPackedNat%[
          0x18100418b01005002900000000000000000000004844200000001,
          0x020144800800000000040000ad06484800000000b58000018000000000000000
        ],
          freelyPackedNat%[
              0x18100617b078810829000000000000000000000159c0320000002,
              0x0240048080000000000000002d26484800000000010000038000000000000000
            ],
          freelyPackedNat%[
              0x800121d9260000028420000000000000000000008c4030000001,
              0x034040c4c000000000000000a88208880000000090c000010000000000000000
            ],
          freelyPackedNat%[
              0x1808144508440c000040000000000000000000014184220000001,
              0x03010080c80000000000000801e0004000000000050000008000000000000000
            ],
          freelyPackedNat%[
              0x1010040068850001000000000000000000000009c4000000003,
              0x02c0048000000000000000000884480000000000008000020000000000000000
            ],
          freelyPackedNat%[
              0x8101200b01200000000000000000000000000010000000000001,
              0x0000000000000000000000080442000000000000200000000000000000000000
            ],
          freelyPackedNat%[
              0x10000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x3e5a6688004004297801cfffffffffffffffffffea02a447fffffc,
            0xb802932b01ffffff3ffbffb30000a011f7ffffef022dfff80fffffffffff7fbf
          ],
          freelyPackedNat%[
              0xa6c181200180204300119a67910c5d4cc14d40a42238808cdccc4,
              0xf810130917f3153316b21c601200820048bb8e420025a19856083b0fe4c39820
            ],
          freelyPackedNat%[
              0x3662688a00080701500a4820058ab4da791e92216a4384c66c4008,
              0x040c02110415de009788c8100200831109c4331040150040080836cd96b24d00
            ],
          freelyPackedNat%[
              0x363812040006080142856550600c6140a129c400230804154828,
              0x60048830028800a2a82000c210190100a00a002a40181504008204290d08a288
            ],
          freelyPackedNat%[
              0x42008204400222014102798000c1948c14d4000a431480167300,
              0x342e102a100000000000034150090130000000004a20000400003f06e0c31800
            ],
          freelyPackedNat%[
              0xa641000081000000000000000374cf248000000002000080000,
              0x3c12090000000000000000710010a400000000000000000000004c9b06240000
            ],
          freelyPackedNat%[
              0x1002000000000000000000000100000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000800000000000
            ]]⟩,
      ⟨[0x10000000000000000000000000000000000000000000000000000000000000],
        [freelyPackedNat%[
            0x2373cdb3b5c8a3cc7b6e000000000000000000035bd2f68000001,
            0xbca5735de5000000c004029c6f9d6b7b00000000fcf600039001000000000000
          ],
          freelyPackedNat%[
              0xe48810484a071c2184802aaa88c66a66726664c8242d094a6d7ee,
              0x424284a296a169263681a503024216848d9685b403092cb4287a55555555d508
            ],
          freelyPackedNat%[
              0x2000000000000000000002baad0b9919989999810000000086f7e0,
              0x000000000010068300801000000000000020000a0000010000008aa28aaa2aa8
            ],
          freelyPackedNat%[
              0x145500046424742460000000000190800,
              0x0000000000080000000000000000000000000000000000000000455974555500
            ],
          freelyPackedNat%[
              0x10000020e42064200000000000002000,
              0x0000000000000000000000000000000000000000000000000000100c21000000
            ],
          0x200000000000]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x3ffffffffffffffc7fff00000000000000000003ffffff8000003,
            0xffffffffff000000c00403ffffffffff08000030fffe0007f001000000008040
          ]]⟩⟩,
    [freelyPackedNat%[
        0x2bffffffffffffffe8000bfffaaa00000000004abffffffe600033,
        0xffffffffff33333ccccccc0000000000ccccccccfffe6667fcccffffffffffcc
      ],
      freelyPackedNat%[
          0x3c000000000000003fffffffffffffffffffffffc0000007ffffff,
          0xfffffffffffffffffffffffffffffffffffffffffffffff80fffffffffffffff
        ],
      freelyPackedNat%[
          0xd555555555555554d5552aaaccd55555555556ceaaaaaad355569,
          0x5555555555696965a5a5a55555555555a5a5a5a555552d2d5a5a55555555555a
        ],
      freelyPackedNat%[
          0xe66666666666666766660cccf0f99999999998f3333333026667e,
          0x6666666666817e85fa05fa666666666605fa05fa99982fd6605f9999999999a0
        ],
      freelyPackedNat%[
          0xc7878787878787878787cf0f00fe1e1e1e1e1f003c3c3c038787f,
          0x8787878787fe8005fffa00787878787805fffa00e1e02ff87fa01e1e1e1e1e00
        ],
      freelyPackedNat%[
          0xf807f807f807f807f807f00fff1fe01fe01fe003c03fc003f807c,
          0x07f807f807fffffa000003807f807f8005ffffff01ffd0078000e01fe01fe000
        ],
      freelyPackedNat%[
          0x32aad5552aaad555055522aa50015554aaab55002aa955556aaad6,
          0xad5552aaad555555555555552aaad55550aaaaaaab555552aaaaaab5554aaaaa
        ],
      freelyPackedNat%[
          0x3e6633331999ccccfb331d99cfff33339998ccffd998ccca866602,
          0x633331999c000000000003331999cccc00aaaaaa98cd55566aaa6673333999aa
        ],
      freelyPackedNat%[
          0x34b5a5a52d2969685a5a2d29001a5a52d2d690012d2969554b4ab,
          0x4a5a5ad2d6aaaaaaaaaaaa5a52d29696aa0000002d6800034000b4a5a5ad2d00
        ],
      freelyPackedNat%[
          0x739c639ce318e70639c31ce001c639ce318e001ce318e018c703,
          0x8c639ce3180000000000039c631ce71800000000ce7000038000c739c631ce00
        ],
      freelyPackedNat%[
          0x383e07c1f03e0f8003e001f0001f83e0fc1f00020fc1f0000f803,
          0xf07c1f03e0000000000003e07c1f07e0000000000f8000040000f83e07c1f000
        ],
      freelyPackedNat%[
          0x3fc007fe003ff0007c003e00001ffc00ffe000000ffe0001f0003,
          0xff801ffc00000000000003ff801ff80000000000f00000000000ffc007fe0000
        ],
      freelyPackedNat%[
          0x7ffffc0000000000000001fffff00000003f000000000003,
          0xffffe00000000000000003ffffe0000000000000000000000000fffff8000000
        ],
      freelyPackedNat%[
          0x3ffff800000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x1ffffffffffffffc3fff1fff800ffffffffff801ffffffaafffd5,
        0xffffffffff555555555555ffffffffff555555557ffeaaabf5557fffffffffd5
      ],
    []⟩

private theorem candidate22Natural53PackedB000_checked :
    candidate22Natural53PackedB000.check candidate22Natural53PackedCoeff
        candidate22Natural53PackedStep =
      true :=
  by decide +kernel

private def candidate22Natural53PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate22Natural53PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate22Natural53PackedWhich (r : Fin 196) : Fin 1 :=
  (if r.val < 98 then
    (if r.val < 49 then
      (if r.val < 24 then
        (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
              Array (Fin 1)).getD
          r.val 0
      else
        (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
              Array (Fin 1)).getD
          (r.val - 24) 0)
    else
      (if r.val < 73 then
        (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
              Array (Fin 1)).getD
          (r.val - 49) 0
      else
        (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
              Array (Fin 1)).getD
          (r.val - 73) 0))
  else
    (if r.val < 147 then
      (if r.val < 122 then
        (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
              Array (Fin 1)).getD
          (r.val - 98) 0
      else
        (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
              Array (Fin 1)).getD
          (r.val - 122) 0)
    else
      (if r.val < 171 then
        (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
              Array (Fin 1)).getD
          (r.val - 147) 0
      else
        (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
              Array (Fin 1)).getD
          (r.val - 171) 0)))

private def candidate22Natural53PackedStart (r : Fin 196) : ℕ :=
  (if r.val < 98 then
    (if r.val < 49 then
      (if r.val < 24 then
        (#[0, 0, 0, 2, 4, 4, 4, 6, 48, 48, 48, 50, 52, 52, 52, 54, 56, 56, 56, 58, 60, 60,
                67, 69] :
              Array (ℕ)).getD
          r.val 0
      else
        (#[71, 71, 71, 73, 75, 75, 75, 77, 79, 79, 79, 81, 96, 96, 96, 98, 100, 100, 100,
                102, 104, 104, 104, 106, 108] :
              Array (ℕ)).getD
          (r.val - 24) 0)
    else
      (if r.val < 73 then
        (#[108, 108, 110, 112, 112, 112, 114, 116, 116, 116, 118, 120, 120, 120, 122, 124,
                124, 124, 126, 128, 128, 128, 170, 172] :
              Array (ℕ)).getD
          (r.val - 49) 0
      else
        (#[172, 172, 174, 176, 176, 176, 178, 180, 180, 180, 182, 184, 184, 184, 186, 188,
                188, 188, 190, 192, 192, 192, 194, 196, 196] :
              Array (ℕ)).getD
          (r.val - 73) 0))
  else
    (if r.val < 147 then
      (if r.val < 122 then
        (#[196, 196, 198, 198, 198, 200, 202, 202, 202, 204, 206, 206, 206, 208, 210, 210,
                210, 212, 214, 214, 214, 216, 258, 258] :
              Array (ℕ)).getD
          (r.val - 98) 0
      else
        (#[258, 260, 262, 262, 262, 277, 279, 279, 279, 281, 283, 283, 310, 311, 312, 312,
                312, 313, 314, 314, 314, 315, 316, 316, 316] :
              Array (ℕ)).getD
          (r.val - 122) 0)
    else
      (if r.val < 171 then
        (#[317, 317, 317, 317, 318, 319, 319, 319, 361, 362, 362, 362, 363, 364, 364, 364,
                365, 366, 366, 366, 367, 368, 368, 368] :
              Array (ℕ)).getD
          (r.val - 147) 0
      else
        (#[369, 370, 370, 370, 371, 386, 386, 386, 387, 388, 388, 388, 403, 404, 404, 404,
                405, 406, 406, 466, 467, 468, 468, 468, 469] :
              Array (ℕ)).getD
          (r.val - 171) 0)))

private theorem candidate22Natural53PackedChecks :
    ∀ j,
      (candidate22Natural53PackedBatches j).check candidate22Natural53PackedCoeff
          candidate22Natural53PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate22Natural53PackedB000_checked

private def candidate22Natural53PackedRow (r : Fin 196) : Prop :=
  BitPlane.rangeCheck 1 196 (candidate22Natural53PackedTail.cost r) r.val
        (candidate22Natural53PackedStart r)
        (candidate22Natural53PackedBatches (candidate22Natural53PackedWhich r)).edges
        (candidate22Natural53PackedBatches (candidate22Natural53PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 196)

private instance (r : Fin 196) : Decidable (candidate22Natural53PackedRow r) := by
  unfold candidate22Natural53PackedRow; infer_instance

private theorem candidate22Natural53PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 196, candidate22Natural53PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural53PackedRows001 :
    ∀ t : Fin 128,
      ∀ h : 128 + t.val < 196, candidate22Natural53PackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural53PackedCover (r : Fin 196) :
    candidate22Natural53PackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 196,
          candidate22Natural53PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate22Natural53PackedRows000
    · exact candidate22Natural53PackedRows001
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate22Natural53Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate22Natural53Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate22Natural53PackedTail.universal_of_bitplane_sf_rows_comp
      candidate22Natural53PackedCoeff (by decide +kernel)
      candidate22Natural53PackedBatches candidate22Natural53PackedStep (by decide)
      candidate22Natural53PackedChecks candidate22Natural53PackedWhich
      candidate22Natural53PackedStart candidate22Natural53PackedCover _ hc f hf
  have noEx : ∀ j, (candidate22Natural53PackedBatches j).exceptions = [] := by
    decide +kernel
  intro j e he
  rw [noEx j] at he
  contradiction

end Freely290
