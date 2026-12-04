/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate32GlobalShift433Tail
public import LeanPool.Freely290.BitPlaneAdmissibleExceptions

/-! # Candidate 32 global shift 433 packed

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section
namespace Freely290

private def candidate32GlobalShift433PackedTail :=
  candidate32GlobalShift433Tail

private def candidate32GlobalShift433PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 13, 0, 0, -1, -1, -3, 2⟩

private def candidate32GlobalShift433PackedStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate32GlobalShift433PackedB000 : BitPlane.InitialBatch :=
  ⟨⟨⟨[freelyPackedNat%[
      0x1c004201b1203dd0a54273fd58a5649bb2f,
      0x9e67fbd5944406fef15ea01990989589d90fff33740d89cfdd54987f31dacaba,
      0x828c484441c2ee6213230034232ecf76735a7dd2a2a2bdc9f77dd7cc4c0f75bf
    ],
          freelyPackedNat%[
              0x3b88ca8b5eeb980c7d3390ec306315588e2,
              0x866a2d4377a2a42f3bdc3e6dcdfd4c04789256de6e62cf2136273763d4e5491d,
              0x66aa1ae26b22ca8a94f9983ebc84e55fd12e49b8a90b18a20b4f884be62df0f8
            ],
          freelyPackedNat%[
              0x7b1363e02d038639c95123950a6f9e2dc,
              0xc7bfe7973355fa4b53d0b46116bfd3349ad0a56809d0242ed8c066b425c58a06,
              0xaf207f3b3bb078637897bd53a36c94d91c43142a3c96b188282f0c13eceb6d96
            ],
          freelyPackedNat%[
              0x6b6a37c63c15da6a188f1851c33f1f89b1,
              0xc4b1c232121e030d6240c8045e6546b8eb38c2712c41b0da7f4cc739460518a7,
              0x480672a175519c9d65b5414a9388e8de3e73184633c8a30ccb5d4e49d4c1ac0c
            ],
          freelyPackedNat%[
              0x22d99c2023fc22184630b778218c0202aac,
              0x1801af484114fc308c0316782525dd01040318841063d20a7791004218259308,
              0x34f98220648200dc4f010f7d4411000f808420003f2044302b6010499a09fea0
            ],
          freelyPackedNat%[
              0x2a36b5e980000000001080000000005000,
              0x0006000000e0000000001c7d785a000000000000019c00150000000000da0000,
              0x77fbdd9c0000005d2a1ef0800000062000000009c00000011400009400060000
            ]],
        []⟩,
      ⟨[freelyPackedNat%[
          0x13300a040000000000000000404000100,
          0x180802008108000002001a800800004000280000000044020000102008000002,
          0x44400480080c44002000a2000000020020042800100080043000000180c200a2
        ],
          freelyPackedNat%[
              0x123008040002200080000020001800000,
              0x1808000029080000020012000800004004080000000040020000700848000006,
              0x44400480080c1400200082000010000000240020000000040000080180c00000
            ],
          freelyPackedNat%[
              0x23000040000000800840020021800100,
              0x104002008108000001200a88080800c000000020000444422020282000040104,
              0x44040040410844401101000000000208242228000000000020020005408200a2
            ],
          freelyPackedNat%[
              0x11202802000000001080080404004000,
              0x004000082000028000300808180001c0002000000000440220a8080000040040,
              0x44080040410010200300a000200002002000000232a080001002000040000800
            ],
          freelyPackedNat%[
              0x23000040000000000840000000000100,
              0x0000000001080000000018000000100000000000000008000000000000000400,
              0x40c00c4008000040210102000000000000000002000000002000000800000000
            ],
          freelyPackedNat%[
              0x100000000000000000000000000000000,
              0x0000000000000000000002800000000000000000000000000000000000000000,
              0x0004000000000020102000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x1fec8df44adfc1cfa57c228019102771001,
            0x0690a89116b3f914fcc2a57667e76e3749523fc835f3322c0800838326c04018,
            0xb933b33bb6300a9dccdc5dcbdb2f3020025991dd4d5d05728020973233380000
          ],
          freelyPackedNat%[
              0x31640800080d4002232863c15600251b223,
              0x8381289142140017e083404462836025429371c428a2000d080105c480c80a91,
              0x2101023194208289840440094b0f056103d194c40c4026a0c524402232095100
            ],
          freelyPackedNat%[
              0x24c411113122804864a515752a521c2046,
              0x2204014744d3c4600c06c006a3c2a40f63408042432113154242041002936820,
              0x0122520524508a9184080d160621485280c095410c5010000a491052172d8010
            ],
          freelyPackedNat%[
              0x1ba04175439291509004107e0800001940b,
              0x0084515402b4f101004801610791403088400403a1898180c040800180381880,
              0x1b01c01e0061001604000142802009859800018d4c5c0200cb2c80200d05a018
            ],
          freelyPackedNat%[
              0x20402160000000000062800000001ae50,
              0x0001fca0020300000000041547a4aa000000000000622008880000000020e000,
              0x3112032392000001040a0c20000009d04000000400000001c01000e220085340
            ],
          freelyPackedNat%[
              0x14c8480000000000000000000000000000,
              0x0000000000000000000001028000000000000000000000000000000000000000,
              0x0800200000000082c0c000000000000000000000000000000000000000000000
            ]]⟩,
      ⟨[freelyPackedNat%[
          0x40000000000000000000000000000000000000000040000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
          freelyPackedNat%[
              0x200000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x2a3b7333f73302387a87ae80affad9955d1,
            0x7de82ebbe9c8c6d553215ba999399dd96aa62ab8a8ccedde2aab7a22f9653557,
            0x4eceeccccdcd54723f7393b635f4c2a8ae2f78a3b3b3c74cb8a22acdccca8ae2
          ],
          freelyPackedNat%[
              0x210002010128008002406800405984214,
              0x218080002000000041450880000101008024808620808402a421480000904040,
              0x0208084084000000140000140204c802008000a2908214800208888448012008
            ],
          freelyPackedNat%[
              0x1001000004000810020000000002000400,
              0x0000001008000800000000801001008800400000000000008000800000010000,
              0x0000400000010020250002140000000000000000008000000080002040080000
            ],
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000020000000000000000000000000000000000000,
              0x0000000080000001004000000000000000000000000000000080000000008000
            ],
          0x200000000000000000000000000000000000000000000000000000000000000]⟩,
      ⟨[],
        [freelyPackedNat%[
            0x8000000000000000200000000000,
            0x0002000000040000081000100080040004080004020100000400040800000000,
            0x0000100000000000000020010000000100810200000000800000000000000000
          ]]⟩⟩,
    [freelyPackedNat%[
        0x3c00000000003fe0ffc1fffffe0ffc1ffff,
        0xff07fffffc00003ff07fe00000000001ff83ff07fe00001ffffff07fe0ffffff,
        0x800000000003ff000000000007fe0ffffff83ff00000ffc1ffffff00000fffff
      ],
      freelyPackedNat%[
          0x3fffffffffffc3ff07fe00003ff07fe0000,
          0x1ff800007fffffc1ff83fffffffffffe0ffc1ff83fffffe00001ff83ff00000f,
          0xfffffffffffc1ffffffffffff83ff00000ffc1ffffff07fe00001ffffff00000
        ],
      freelyPackedNat%[
          0x2aaaaaaaaaaaaab5aa94aaaaab5aa955555,
          0x55aaaaaaaaaaaa955ad5555555555554aad6aa52aaaaaaaaaaaaa52ab5555555,
          0x2aaaaaaaaaa955aaaaaaaaaaad54aaaaaaad6aaaaaaa556aaaaaaaaaaaaaaaaa
        ],
      freelyPackedNat%[
          0x3333333333333339cce6cccccc633199999,
          0x99cccccccccccce66319999999999998cce7339cccccccccccccc63339999999,
          0xccccccccccce6633333333333198ccccccce73333333998ccccccccccccccccc
        ],
      freelyPackedNat%[
          0x1569696969695694a5ada5a5a5296b54b4b,
          0x4b5da5a5a65a5a52d6b4ab4b4b4b4b4a5a5296b5a45a5a45a5a5ad696bb4b4b4,
          0xa5a5a5a5a5a52d69696969696b4a55a5a5a529669696b4a45a5a5aa5a5aa5a5a
        ],
      freelyPackedNat%[
          0x1a4db24db24d98c6310936c90842319926d,
          0x8d6ec936b76c935a94a52d926d926d929ce73bdef76c9376c93739ce5226d929,
          0x36c936c936ca564db24db24db5ad66c936318c44db242108936c8cc936cc936c
        ],
      freelyPackedNat%[
          0x36db692496db75ad6b5a925b5ad694b4924,
          0xa425a49212da490842109b4924b6db484a5296b5ad25b6d25b6d6b5ad6924b6b,
          0x125b6da4925ad22496db692494a52da49294a52db69294a5b6da5a5b6da5b6da
        ],
      freelyPackedNat%[
          0x18924db6db6d9ad6b5acdb6dad6b5ac6db6,
          0xd6b136db58936dad6b5acd924924926d6318c421084924849248421084249242,
          0x5b6db6c9249084b6db6db249210846c924210846db242108db6c8c6db6c6db6c
        ],
      freelyPackedNat%[
          0x20e38e38e38e2318c630e38e318c63071c7,
          0x18c1c71c60e38e318c630e1c71c71c718c6318c63071c7071c718c631838e38c,
          0x1c71c70e38e31838e38e3c71c631870e38c631871c38c630e38f1071c7071c70
        ],
      freelyPackedNat%[
          0x303f03f03f00000000103f0000000181f8,
          0x000607e00303f0000000101f81f81f80000000000181f8181f80000000c0fc00,
          0x607e07f03f0000c0fc0fc07e0000080fc00000081fc0000103f00081f8081f80
        ],
      freelyPackedNat%[
          0x3fc003ffc0000000001fc000000001fe00,
          0x0007f80003fc000000001fe001ffe0000000000001fe001fe000000000ff0000,
          0x7f8007ffc00000ff000fff8000000ff00000000fe0000001fc0000fe000fe000
        ],
      freelyPackedNat%[
          0x3ffffc0000000000000000000000000000,
          0x000000000000000000001ffffe00000000000000000000000000000000000000,
          0x7ffff800000000fffff000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x1dffffffffffddef7bdeffffdef7bdeffff,
        0xef7bffffbdffffdef7bdeffffffffffef7bdef7bdeffffeffffef7bdef7ffff7,
        0xbffffffffffdef7ffffffffffbdef7ffff7bdef7ffff7bdeffffef7ffff7ffff
      ],
    [⟨0x100000000000000000000000000000000000000000000000000,
        [true, true, true, false, true]⟩]⟩

private theorem candidate32GlobalShift433PackedB000_checked :
    candidate32GlobalShift433PackedB000.check candidate32GlobalShift433PackedCoeff
        candidate32GlobalShift433PackedStep =
      true :=
  by decide +kernel

private def candidate32GlobalShift433PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate32GlobalShift433PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate32GlobalShift433PackedWhich (r : Fin 84) : Fin 1 :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
            Array (Fin 1)).getD
        r.val 0
    else
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
            Array (Fin 1)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
            Array (Fin 1)).getD
        (r.val - 42) 0
    else
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
            Array (Fin 1)).getD
        (r.val - 63) 0))

private def candidate32GlobalShift433PackedStart (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 20, 40, 45, 45, 65, 70, 75, 75, 80, 100, 105, 105, 110, 115, 120, 120, 140,
              145, 150] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[150, 155, 200, 205, 205, 210, 255, 260, 260, 280, 285, 290, 290, 295, 300, 305,
              305, 325, 345, 350, 350] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[355, 360, 365, 365, 370, 375, 380, 380, 385, 429, 434, 434, 439, 444, 449, 449,
              454, 474, 479, 479, 499] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[504, 509, 509, 529, 534, 539, 539, 544, 549, 554, 554, 573, 578, 583, 583, 588,
              593, 598, 598, 602, 646] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private theorem candidate32GlobalShift433PackedChecks :
    ∀ j,
      (candidate32GlobalShift433PackedBatches j).check
          candidate32GlobalShift433PackedCoeff candidate32GlobalShift433PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate32GlobalShift433PackedB000_checked

private def candidate32GlobalShift433PackedRow (r : Fin 84) : Prop :=
  BitPlane.rangeCheck 1 84 (candidate32GlobalShift433PackedTail.cost r) r.val
        (candidate32GlobalShift433PackedStart r)
        (candidate32GlobalShift433PackedBatches
            (candidate32GlobalShift433PackedWhich r)).edges
        (candidate32GlobalShift433PackedBatches
            (candidate32GlobalShift433PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 84)

private instance (r : Fin 84) : Decidable (candidate32GlobalShift433PackedRow r) := by
  unfold candidate32GlobalShift433PackedRow; infer_instance

private theorem candidate32GlobalShift433PackedRows000 :
    ∀ t : Fin 128,
      ∀ h : 0 + t.val < 84, candidate32GlobalShift433PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate32GlobalShift433PackedCover (r : Fin 84) :
    candidate32GlobalShift433PackedRow r :=
  by
  let b : Fin 1 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 1,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 84,
          candidate32GlobalShift433PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate32GlobalShift433PackedRows000
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate32GlobalShift433Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate32GlobalShift433Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate32GlobalShift433PackedTail.universal_of_bitplane_sf_rows_comp
      candidate32GlobalShift433PackedCoeff (by decide +kernel)
      candidate32GlobalShift433PackedBatches candidate32GlobalShift433PackedStep
      (by decide) candidate32GlobalShift433PackedChecks
      candidate32GlobalShift433PackedWhich candidate32GlobalShift433PackedStart
      candidate32GlobalShift433PackedCover _ hc f hf
  have admissible :
    ∀ j, (candidate32GlobalShift433PackedBatches j).admissibleExceptions = true := by
    decide +kernel
  intro j e he
  exact BitPlane.InitialBatch.admissibleExceptions_sound (admissible j) he

end Freely290
