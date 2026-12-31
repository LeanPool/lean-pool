/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.NineteenShiftMaskBlocks

public import LeanPool.Freely290.NineteenMultipleNaturalUniversal
public import LeanPool.Freely290.BalancedFiniteBool
public import LeanPool.Freely290.NineteenMultiplePackedInitial

/-! # Candidate 12 orthogonal 57 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 57 bundled matrix. -/
def candidate12Orthogonal57BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, 0], ![0, 2, -1, -3], ![0, 0, 3, 1], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 57 bundled unit masks.
-/
def candidate12Orthogonal57BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x80000480080400⟩, ⟨2, 0x400000000000000000000⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 57 bundled unit. -/
def candidate12Orthogonal57BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal57BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 57 bundled multiple masks.
-/
def candidate12Orthogonal57BundledMultipleMasks : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[
          0x604e4c2ac884680,
          0x0ae2604e4c2a888068208a2604c4c2ac8846820ae0204e4c2ac8842820ac2600,
          0xe4c28c8846820aa2404c0c2ac8846820ae2204e4c2ac8846820ae2600e4c2888,
          0x846820ae2604e0c0ac8846820ae2604a4c2ac8842820ac2604e482a88846820a,
          0xe2404e4c2ac8844820ae2604e4c2ac8842800ac2604e4c2ac88068208e2404e4,
          0xc0ac8846820ae0604a4c2ac8846820ae2604e482ac8846820aa2604c4c0ac884,
          0x4820ae2204a4c2ac8846800ae2600e4828c88068208e2604e0c2ac8844820ae0
        ]⟩,
    ⟨1,
      freelyPackedNat%[
          0x888000002222046,
          0x04088880000022260404400888000002222044400a8080000022220444428888,
          0x00000222204444008880000022220444408c0800000222204444080880000022,
          0x2204044088800402022220444008888400002222044442888800000222204044,
          0x0888800000222200440088880000022220460428088000002226044440888000,
          0x0202222044440a88800000222204444080880000022220444400880000202222,
          0x0044408c0840000222204604088880000022220444408888040002222004440a
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x20082400048020,
          0x8000020082404048020804402028240004802080040200824000480208000000,
          0x08240004802080040200c2400048020800402008040004802080048200824040,
          0x4802480040200824000480208004020082000048020800400008240004800480,
          0x0402008240000822080040200804000480208004800082400048020800402008,
          0x2400048020800402008000004802080008200824000480008044020282400008,
          0x2208004020082000048020800402008240004c00080040200824000080208004
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x2000040000800,
          0x4000002000040000800020000200004000080004000020000400008000000026,
          0x0000600008000000002200000000800000008200004000080000000060000600,
          0x00800000000a0000400008000000002000440000c00000002200004400000000,
          0x000020000000008000400002000040000c004000022000040000800020000200,
          0x000000080000000020000400008000000002000040000000000000a000040000,
          0x8000000082000440000800000000200006000000002000020000400008000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x800000000000000000000000000000000000000000,
          0x0000000000000048000000000000000000000000200000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000080000,
          0x0020000000004004000000000000000000000000000000000000000000020800,
          0x0000000000000000040200000000000000000040000008000008000000000000,
          0x0000000000000000000000000000000400000080000000000000000402400000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x40000800000000,
          0x2000040000000000000200000000080000000020000400008000004002000040,
          0x0008000000002000000000800000000200004000080000000020000400000000,
          0x0000020000400008000000002000040000800000000200004000000000000020,
          0x0004000084000000020000400008000000002000040000800000000200004000,
          0x0840000000200004000080000000020000400008000000002000000000800000,
          0x0402000040000800000000200004400080000000020000400008000000002000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x4000000800000000000004000000000000000000000000000000000000000,
          0x0000000000000000200000000000000000000000000000000000000000008000,
          0x0000000000000000000000000000000000000000000000000000480000002000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000040000000000000200000040000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x800000000000000004000,
          0x0000000000000000000000040000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000020000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000040,
          0x0000000000000000000000400000000000000002000000000000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x4000000000000000000000,
          5 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000000,
          4 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨14,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000000,
          5 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨16,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 57 bundled multiple. -/
def candidate12Orthogonal57BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal57BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 57 bundled tail. -/
def candidate12Orthogonal57BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12Orthogonal57BundledMatrix
    where
  coefficient := 165
  change := ![![1, 0, 0, -9], ![0, 1, 0, 16], ![0, 0, 1, -2], ![0, 0, 0, 19]]
  change_checked := by decide +kernel
  unitRows := candidate12Orthogonal57BundledUnit
  multipleRows := candidate12Orthogonal57BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 165 candidate12Orthogonal57BundledUnitMasks (by decide +kernel)
      (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 165 candidate12Orthogonal57BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12Orthogonal57BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, 0, -1, -3, 1⟩

private def candidate12Orthogonal57BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0x145080002800a9800422,
      0x1381a0000801102886df6ff27101c04020560beedefbf65bc44f594920827120
    ],
        freelyPackedNat%[
            0xa19ecd3ebb3b831bfdae,
            0x56549011ff6f44c560a0d657672e157b0a9ea3714021b6bc886b6460195a5a52
          ],
        freelyPackedNat%[
            0x2a4e8b425bd128a8dfb7,
            0x678d20f964c601fd7044eab6e3cebe0bd4b1983e929b80605465b800edc12962
          ],
        freelyPackedNat%[
            0xbf24c069ac68aba60ce4,
            0xf350c1e2c0fd2cd077203004c282bf21d5b8a1dfcef5cc00a90fe3a9219c5614
          ],
        freelyPackedNat%[
            0xc2f91d4380702ae36e4c,
            0x2a109af7ff41446e879c011794245085cf401c03dedc0fffc02edc09d2007560
          ],
        freelyPackedNat%[
            0x75bff13f41ae50400450,
            0x8a10d37f9fb8310003fbfae8002fc66a2001bfdc21000bbe3d400028fbff8000
          ],
        freelyPackedNat%[
            0xf7d5ee5cefd7fbaf92ab,
            0x558d240000000000000000000000000000000000000000000000000000000000
          ]],
      [0x800000000004000000000000290000000000000,
        freelyPackedNat%[
            0x80000004000000,
            0x0000000000008200000000000010000000004000000000000010000600000000
          ],
        freelyPackedNat%[
            0x80000000000000,
            0x0002000000008000000000000000000000004000000000000200001200000008
          ],
        freelyPackedNat%[
            0x80000004000000,
            0x0022000000008000000000000800000000004000000000000290000400000000
          ],
        freelyPackedNat%[
            0x80000004000000,
            0x0020000000000000000000000010000000000000000000000000000000000000
          ]]⟩,
    ⟨[freelyPackedNat%[
        0x8f4a3fb19e790554ed55,
        0x0e625894782e9e5d48004000001ab95190b2000000000000000000360c20a898
      ],
        freelyPackedNat%[
            0x7422632127104104145,
            0x0400589430249c0c40041a00160a91118000a0024400c480020500140c20a818
          ],
        freelyPackedNat%[
            0x86083aa28e200000a900,
            0x0a60189000229a1904040d00300aa84188a02022c06b0240a483011604002010
          ],
        freelyPackedNat%[
            0x88420483861100508855,
            0x0a4050846006841104004400201829100800e022c4220541009900000c200008
          ],
        freelyPackedNat%[
            0x824a1d200e0901146d40,
            0x0822408060028a00040505000800391010000020100004418090002004000880
          ],
        freelyPackedNat%[
            0xa1323002800506114,
            0x0062080000000000000000000010000000004000000000000000001600000000
          ],
        freelyPackedNat%[
            0x8000080100004000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x70a5c04c6186faab12aa,
          0xf09da74b87d161a230000000002546ae674c00000010000000000009f3df5766
        ],
        freelyPackedNat%[
            0x80042104920000a2,
            0x5100824904c1410090a280050020002003040b990000003448603400024b5402
          ],
        freelyPackedNat%[
            0x4015c044410418011200,
            0x41958541051141009340a001c0850404650406010114181818000280a2984222
          ],
        freelyPackedNat%[
            0x1580404102fa290282,
            0xa015034903114080810880b08120400600491e0d280020321960de0030040044
          ],
        freelyPackedNat%[
            0x40b180400182d0aa1008,
            0xa1052041821160820200a05140200424420016912800000c10202009e1415700
          ],
        freelyPackedNat%[
            0x400400484000a20910a2,
            0xb090830800400000006200000001008000010000000000004000000000000000
          ],
        freelyPackedNat%[
            0x200000200000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩,
    ⟨[0x0, 0x1000000000000000000000],
      [freelyPackedNat%[
          0xeb3d46dd43f71669f8d9,
          0xed3e4fcb96daef96fdb09b2f96f20fbed609bd13e5c699b6bd6da6b6df6d86de
        ],
        freelyPackedNat%[
            0x77e74f7adafb24bb556f,
            0xb65dfd92fb34bcef6759adf8fb4ed7dfe4dad877bfeb2acf25b6eb9cfdb6cb7c
          ],
        freelyPackedNat%[
            0x84298002c0049140222,
            0x00c290042149001008ca00d42109604001e402e80a2044114810100200021000
          ],
        freelyPackedNat%[
            0x10002005000080008c00,
            0x0000000000800220000400020020000000000380000000000200000100402000
          ],
        0x8000000000000040000000000000000000000000000000000000200000100000000]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x100002000000000000,
          0x0100002000000000800040000000000008000000001000000000004000000001
        ]]⟩⟩

private def candidate12Orthogonal57BundledUnitPackedN : Words :=
  [0x7ffffffffc000000001ffffffffffffffffffc000000000,
    freelyPackedNat%[
        0xffffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    freelyPackedNat%[
        0x55555555555555555555,
        0x555555555555555555555555555555555555555555555aaaaaaaaaaaaaaaaaaa
      ],
    freelyPackedNat%[
        0x66666666666666666666,
        0x6666666666666666619999999999999999999999999993333333333333333333
      ],
    freelyPackedNat%[
        0x2d2d2d2d2d2d2d2d2d2d,
        0x2d2d2d2d2d2d2d2d2b4b4b4b4b74b4b4b4b4b4b4b4b4b9696969695696969696
      ],
    freelyPackedNat%[
        0xb649b649b649b649b649,
        0xb649b649b649b649b26d926d9266d926d92726d926d92db24db24da4db24db24
      ],
    freelyPackedNat%[
        0x92db6d2492db6d2492db,
        0x6d2492db6d2492db6924b6db492db4924b6d6db4924b6496db692492496db692
      ],
    freelyPackedNat%[
        0xdb6db649249249b6db6d,
        0xb649249249b6db6db24924926db6d9249249b6d9249246db6db2491b6db6db24
      ],
    freelyPackedNat%[
        0x1c71c78e38e38e38e38e,
        0x3871c71c71c71c71c38e38e38e38e1c71c71c71e38e3871c71c38e1c71c71c38
      ],
    freelyPackedNat%[
        0x1f81f80fc0fc0fc0fc0f,
        0xc07e07e07e07e07e03f03f03f03f01f81f81f81fc0fc07e07e03f01f81f81fc0
      ],
    freelyPackedNat%[
        0x1ffe000fff000fff000f,
        0xff8007ff8007ff8004003ffc000001ffe000001fff0008007ffc002001ffe000
      ],
    freelyPackedNat%[
        0x1ffffff000000ffffff0,
        0x000007fffff8000007ffc000003ffe000001ffe000000fff8000003ffe000000
      ],
    freelyPackedNat%[
        0xe000000000000fffffff,
        0xfffff80000000000000000000000000000000000000000000000000000000000
      ],
    freelyPackedNat%[
        0xfffffffffffff0000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ]]

private def candidate12Orthogonal57BundledUnitPackedE : ℕ :=
  freelyPackedNat%[
      0x7fffffffffffffffffff,
      0xfffffffffffffffffbffffffffdffffffffefffffffff7ffffffffdfffffffff
    ]

private def candidate12Orthogonal57BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12Orthogonal57BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 38, 38, 38, 38, 38, 38, 38, 38, 76] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 76, 113, 113, 113, 150, 150, 150, 150,
              150, 150, 150] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150, 187, 187,
              187, 187, 187, 187, 187] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187,
              187, 187, 187, 187, 336] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12Orthogonal57BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12Orthogonal57BundledTail.unitCost r) r.val
        (candidate12Orthogonal57BundledUnitPackedOffset r)
        candidate12Orthogonal57BundledUnitPackedE
        candidate12Orthogonal57BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12Orthogonal57BundledUnitPackedRow r) := by
  unfold candidate12Orthogonal57BundledUnitPackedRow; infer_instance

private theorem candidate12Orthogonal57BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84, candidate12Orthogonal57BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12Orthogonal57BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledUnitPackedCover (r : Fin 84) :
    candidate12Orthogonal57BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12Orthogonal57BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal57BundledUnitPackedRow00
    · exact candidate12Orthogonal57BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal57BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal57BundledTail.unitCost ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal57BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal57BundledUnitPackedCoeff) (s :=
      1) (P := 84) (by decide) candidate12Orthogonal57BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12Orthogonal57BundledUnitPackedOffset (v :=
      candidate12Orthogonal57BundledUnitPackedV) (target :=
      candidate12Orthogonal57BundledUnitPackedN) (edge :=
      candidate12Orthogonal57BundledUnitPackedE) (step :=
      candidate12Orthogonal57BundledUnitPackedS) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) candidate12Orthogonal57BundledUnitPackedCover n hn
      hg hb

open BitPlane

private def candidate12Orthogonal57BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, 0, -1, -3, 1⟩

/-- Chunk 0 of the table `candidate12Orthogonal57BundledMultiplePackedV`. -/
private def candidate12Orthogonal57BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0x381,
      0xc14622273801071fa5d86b0bc16ff8bbcc7088008430387743fa182e86b874f9,
      0xec77b1b20df1cec01fe425f37db34ed061c4791a0c3559d3713a9856f26dd871
    ],
        freelyPackedNat%[
            0xc15,
            0xe0248070c9f301bb64d5e48b6a890b9e304a7bfba237b04a2c38526646de9138,
            0x608ba3a5b8aa8f89a1fcf79daed8810f8b09c81dc5e80ee8baaff432dc8e835d
          ],
        freelyPackedNat%[
            0xadf,
            0x73142d93d6dff12984202babf1cb2b7e26fa809e00bdddb4868f76a9309e5758,
            0x71218be1798e86ee8dba9ab650855cf96951221aef6c42adecf2842739391436
          ],
        freelyPackedNat%[
            0x11,
            0x55c6220170bf2ef6901e679a5a4f626b9b1707c738b0444c77e3e63ba974195c,
            0xf45980dd61a48e229b24aa09c8961676c2c000170a9ff0a64dc33d401d760278
          ],
        freelyPackedNat%[
            0x55b,
            0x39a03c759ad2e254d01e1521de33d0fce917bbeb21bf7e7706eeff9ded4ce3ab,
            0xf9079e1655880bcddd06f35e661c0988c00a061effe7f7315022701035ff8dc0
          ],
        freelyPackedNat%[
            0x641,
            0x532e9e977191dd892ca9a69c82b610081b871ce72d27884fcc73a474ccb8ee73,
            0x4dd8f32a8e97591851180468411c0984c00882047bfeeffea5ad093fc6105060
          ],
        freelyPackedNat%[
            0x638,
            0x0e38b12133b0d229d0842f2891b500529b33caff953fda4edefee5bddde6faf7,
            0xa4bb45e9bb39d7e1afe6f9169ce1f7fe23957d81680860400038200808000040
          ],
        freelyPackedNat%[
            0x354,
            0x6fd087c5df5cfff4edf7b68ef0d9fa95e67e4b939798138188b1094910d80084,
            0x0802248220220501019904411101010600010600cc0c4260024c30100c105020
          ],
        freelyPackedNat%[
            0x8a1,
            0x9c30b81003630003000003302800006000017093880024300300120223000108,
            0x100408044040002e002000806206000800420000000000000070000000000000
          ],
        freelyPackedNat%[
            0x13c700000000000000000800000000000007bf68000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [0x10200000000000000000020000002000,
        freelyPackedNat%[
            0x400000000000020000400000040000000000000000000000000000010000,
            0x0000000000000000000000000000000000200000000000000000008000000000
          ],
        freelyPackedNat%[
            0x20000400000000000000000000000000000000000000000,
            0x0200000000002000000000000000000010000020000000000000020000000000
          ],
        freelyPackedNat%[
            0x800000000000000400000000000000000400000000000000000000000,
            0x0000000000000000000000000000000014000000000000000000028000002000
          ],
        0x2000000000000000000010000020000000000000000000000000,
        freelyPackedNat%[
            0x800000000000000400000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x400000000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000200000000000000000000000000000
          ],
        freelyPackedNat%[
            0x400000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 1 of the table `candidate12Orthogonal57BundledMultiplePackedV`. -/
private def candidate12Orthogonal57BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0x300,
        0x20000122a091a248028c000001249918010000000034102a4008080202840c00,
        0xcc6100100080a94013400a61802001002030041200110c41bd04b04030008044
      ],
        freelyPackedNat%[
            0x306,
            0x004804200880a240020c00421c000c022182000472a200204009010002210400,
            0x8e21020001c8a028134108400900000b9c208453900108019804b64020008040
          ],
        freelyPackedNat%[
            0x500,
            0x004005008810a208038c04c2154804000502010072422242202c092010030400,
            0xc92002100046082424404208882000081408842044100081100024c821c00000
          ],
        freelyPackedNat%[
            0x200,
            0x200845020081024c008040020d600c0a0000000410d0020a4004082200a70c04,
            0x4241c210004e204c21100a680120490200208472d4110040a804a08000800240
          ],
        freelyPackedNat%[
            0x206,
            0x2008412888911208020c00400404041221820014604608026005000010840400,
            0xa14030100000801422400248000009089808841280010801100484c800002040
          ],
        freelyPackedNat%[
            0x106,
            0x0008410a009100080300008000240102000001106000000a0029800000820400,
            0x4960b21000860904101000200120000408000461040000400000300000000040
          ],
        freelyPackedNat%[
            0x406,
            0x000804222080800800084080010011082080000420d000282001880000010000,
            0x0200000000000008001000010020000600000001000000000000000800000040
          ],
        freelyPackedNat%[
            0x800800000000040801400040000020010300000020000000002000000,
            0x000000000004202000010000000000010c200001800000000000000000000000
          ],
        freelyPackedNat%[
            0x8400000000000000004400000000000000004400000000000000000000000,
            0x0000000000000010000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x41,
          0xc0000081036e453004438000c08320e18a7800000008c0959fd0341105587151,
          0x100e01cf061050800802358216d034c04184530c0aa0f330026a01214e270520
        ],
        freelyPackedNat%[
            0x8f0,
            0x1122bad4014e0c3094328b2082134024d034d0680501c5801fd0720909007252,
            0x000e050d501140028080840210c310d0028029802b84202e425b00260c075d3a
          ],
        freelyPackedNat%[
            0x8a0,
            0x9da282d5460845000062b129000360809820ba408409c0009b421094c8102023,
            0x1088014e30104280c00a3182221400104140538c2102c024020a000002355900
          ],
        freelyPackedNat%[
            0x8a0,
            0x4fa52854562a44108c23b004e00222c5101046e00801001504c23005c44092bb,
            0x0094082a1c00500200ae2406360c04e04242080c01a2c32402d2000244130c28
          ],
        freelyPackedNat%[
            0xb1,
            0x16859894400005227030331ce2014004d8056609090885808bd246d44c404320,
            0x00860c867a201281002c8414441ba01002822004032c5026023a001504084020
          ],
        freelyPackedNat%[
            0xa0,
            0x0a13a001554c04a01441810182130040801006210d0840808850061c64000100,
            0x1084000212010401080a04002258a00040420208000000084210401008105000
          ],
        freelyPackedNat%[
            0x841,
            0xc0a230c00744083080420001020322019a35c4c8040980011280428101101008,
            0x1006004744000000402804000001000000010200000040000220000000001020
          ],
        freelyPackedNat%[
            0x18,
            0x1030a00002280001d00008000000000000203481010000010100004000180000,
            0x0000000000000080000080000000008000000000200820000008001008000000
          ],
        freelyPackedNat%[
            0xb00000000200020000010000000000000126e0000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0xc0000000000000000000000000000000004c000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 2 of the table `candidate12Orthogonal57BundledMultiplePackedV`. -/
private def candidate12Orthogonal57BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x1048040600000000000000000000100000008800840000010000002006000000,
        0x0400000200000004000020400000000200000000000000400000000000001000
      ],
        freelyPackedNat%[
            0x26,
            0x102884361002c0000080004016801014104a9068760080030201432081400001,
            0x140800035040082e800080c13000200086100a01200100040210810000221008
          ],
        freelyPackedNat%[
            0x8,
            0x0040000000000000000000000000000000002800800000000000000006000000,
            0x0000000000000000000020000000000200000000000000400000000000000000
          ]],
      [freelyPackedNat%[
          0x1,
          0xc3073a40037d0423a6401b3cc01b6901883001000000450011c4000c0018022a,
          0x000684000c1160800864031004570c904024108800362011400a001400190820
        ],
        freelyPackedNat%[
            0x810,
            0x200000808aa129001321e001880d0c48248441040197003c8422100008210050,
            0xc21032840189240000410500000048890820805099100309584104014c00a012
          ],
        freelyPackedNat%[
            0x8900008002000320210640100200102000402110820403c080a000100021000,
            0x0000b0402020321000180420c020000010600000000023220100000000004000
          ],
        freelyPackedNat%[
            0x1fc0030001010000000000200000000000040001004000000001000,
            0x0000000000002000000002000000000000000000000050020000020020000000
          ],
        freelyPackedNat%[
            0x10010000000000000000000000000004000000000000,
            0x0000000000000000000002000040000000000000000050000800020000000000
          ],
        freelyPackedNat%[
            0x4000200020000000010000000000000000000040001000000000000000,
            0x0000000000000000000000000000000010000000000000000000000000004000
          ],
        freelyPackedNat%[
            0x2000000020000000000000000000000000000000004000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

private def candidate12Orthogonal57BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12Orthogonal57BundledMultiplePackedVChunk0,
   candidate12Orthogonal57BundledMultiplePackedVChunk1,
   candidate12Orthogonal57BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0xfff,
          0xffffffbffc03ffcffdee8ffefffffefdffffffffffffbfc3eff9ffffffffefff,
          0xffff4fffffffcffffffff9ffffbff7ffefffffffffff8cfdf7fffdffdfff9fff
        ]]⟩⟩

private def candidate12Orthogonal57BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0x3c1,
      0xe00001e3b803e74c05def003c1e7b8fbcf780000003cb8c3cffe3c1387fc6dd1,
      0xfc7fb1ff07f0cfc01fc239e3ffb07fc071f47f1e0eb18cf3b77ebb63de67e575
    ],
    freelyPackedNat%[
        0xcfe,
        0x1fffffde5ffc1cbfff377fff3ede5f86f4bfffffffe37ffc33ffe3efffe39bef,
        0xa397ff28f97ff63fe5fdf71c7bcfda3f9f7be8e5ff4f7b8fecff7e9eb1fd7efb
      ],
    freelyPackedNat%[
        0xa6b,
        0x755555690ea94de9569255566bb30aada22aaaaaab7592aa996b76d512aadd7a,
        0xd522a58aaddd5d5548a8a5572eaab5553a254ab6ab6aad5529d4532a352b575a
      ],
    freelyPackedNat%[
        0x3b3,
        0xb999980e2b32718e64e4e6668d3c2d4ecbb333333278e34f0d8b84e9a32d5f93,
        0xf87c0634ca1e1059e0cd216a4f34d78663c5b4a8c25cb21f4e195b9336f265ec
      ],
    freelyPackedNat%[
        0x9af,
        0x54b4b546d96acc16cd93a2d0a571255da1d1696968f551596b597248ae9a0549,
        0x4a2d2d522aca8ccb6ba48b2ed92d9b52c928add4562aeaca3a4b09578d34335d
      ],
    freelyPackedNat%[
        0x898,
        0xec738cbc58e62741daa7ee335c2b7dc69b48e718e7d17044c4c6d1c7a584ef06,
        0x3b23ed3165c903f8a863b908472c38e1e913dcc3ce786933d147440d5db5083e
      ],
    freelyPackedNat%[
        0x87f,
        0xc3f07c63dc1e00ffdc88ee0efc06fc417307e0f81e2f703c2ff9d03c1f9e4120,
        0xe5671dc81bbfb1c7861c59fa43142e1fb973c4ae3057687a9cc187a1f2966270
      ],
    freelyPackedNat%[
        0x16d,
        0x4aa5575572ab555690354b54a956ae169e6d4aad54b665aab955655ad6d7898b,
        0x494a696da2da1d6af4a96a4a95993365325516f4a49bb1a31d15e9c99b382c58
      ],
    freelyPackedNat%[
        0x271,
        0xb3399879a0cc79db1f360c673045081923f6733198c779f332587a60e4f8f03c,
        0x6e747e89b36be04cc6f0748d65e63d89cc1a1f38c8ec41bc1de631ee13c02fe0
      ],
    freelyPackedNat%[
        0x615,
        0x5694b5772e5ad3894f43dad09516dbb16192d694b4706c2ab534f6c9ea48ff44,
        0x67825b7463d624e5f9a8fbb154dac084fbc11dc1a4fbdc601fd3ee1817ef8020
      ],
    freelyPackedNat%[
        0xd34,
        0xf18c72913dc62c08dff846308de81f8e23ce318c72105be64335edb421d8fef3,
        0x800677fb9c4625e3fe66008137f9fe7c08431bff930840601fcfdfe7e0000060
      ],
    freelyPackedNat%[
        0xaa1,
        0x65295ae7d16b52228f7b94a7d6910baf7e135ad6a4986df7765e89493290ff7b,
        0xf7fba4822064014aff777b3fd92500890c621dfedbf39dbfe214100804105040
      ],
    freelyPackedNat%[
        0x56b,
        0x1364c81110dad22a5fffb26f736ee0602236c9b26d885beefeca64b4edb70108,
        0x10062c86602224d9feeeff7eccdcfe74fbdee40048084060024c30180c105020
      ],
    freelyPackedNat%[
        0xfde,
        0xf0e3c7eeefc62dd6200001e0300000602231c78e1d987fddfdffffffdc6ffef7,
        0xeff9d3799f99da38002000004004000c08420401c8084060023c30180c105060
      ],
    freelyPackedNat%[
        0xfff,
        0xefe03ffffc3dfffdfffff01fcfffff9fddcfc07e026780000000000000000000,
        0x0000000000000038002000004004000c08420401c8084060027c30180c105060
      ],
    freelyPackedNat%[
        0xa94,
        0x8ab5550912a9522950842aa894911450a2156aab5488122a8a94894911480084,
        0x08022482202224ad00888441112100890c6306016c0c62400028201008000040
      ],
    freelyPackedNat%[
        0x21,
        0x1339981003318001800043301800006000267333991024330321120221900108,
        0x100408044044010e013100806206010e00000001800000000030000000000000
      ],
    freelyPackedNat%[
        0x3c1e00003c20002000003c020000000000783c3e00000000000000002000000,
        0x0000000000000030000000000000000000000000000000000040000000000000
      ],
    freelyPackedNat%[
        0x3fe00000000000000000c0000000000000003fc000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ],
    freelyPackedNat%[
        0x1c0000000000000000000000000000000007fc00000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ]]

private def candidate12Orthogonal57BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x55a,
      0xcffffe8c89fde915e84237fc5e488a38511bfffffecc1b1dc5dacda599ec00c6,
      0x0c031643303312df80dcc260b99380c786318300f6063130013e180c06082830
    ]

private def candidate12Orthogonal57BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12Orthogonal57BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal57BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 7, 8, 9, 9, 9, 10, 10, 10, 11,
                      13] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[13, 13, 15, 15, 16, 16, 17, 17, 18, 18, 19, 21, 21, 21, 22, 22, 22, 22,
                      23, 23, 23, 23, 23, 24, 24] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[24, 24, 25, 28, 28, 29, 29, 29, 29, 29, 30, 31, 31, 31, 31, 31, 31, 32,
                      32, 33, 33, 34, 37, 38, 38] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[38, 38, 39, 39, 39, 40, 41, 41, 41, 41, 41, 41, 42, 43, 43, 43, 46, 47,
                      48, 48, 48, 49, 49, 49, 55] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[56, 56, 56, 56, 56, 58, 58, 59, 60, 61, 61, 62, 63, 63, 63, 64, 64, 64,
                      64, 65, 65, 65, 65, 66, 67] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[67, 67, 67, 68, 71, 71, 72, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75,
                      76, 79, 80, 80, 81, 84, 85] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[85, 85, 85, 86, 86, 86, 87, 88, 88, 88, 88, 88, 88, 88, 89, 89, 89, 92,
                      97, 98, 98, 98, 98, 98, 98] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[99, 99, 99, 99, 99, 99, 100, 100, 100, 100, 101, 101, 101, 102, 102, 102,
                      102, 102, 102, 102, 102, 102, 102, 102, 102] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[103, 103, 103, 103, 104, 107, 107, 108, 108, 108, 108, 108, 108, 109,
                      109, 109, 109, 109, 109, 110, 110, 110, 110, 111, 114] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[115, 115, 115, 115, 115, 115, 115, 116, 116, 116, 116, 116, 116, 116,
                      116, 116, 116, 116, 119, 119, 120, 120, 120, 120, 120] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[120, 121, 124, 124, 124, 125, 125, 126, 126, 126, 126, 127, 127, 127,
                      132, 132, 132, 132, 132, 132, 132, 132, 132, 132, 132] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[132, 133, 133, 133, 133, 134, 137, 137, 138, 138, 138, 138, 138, 138,
                      139, 139, 140, 140, 140, 140, 141, 141, 142, 142, 143] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[147, 147, 147, 147, 147, 147, 147, 147, 148, 150, 150, 150, 151, 151,
                      151, 151, 151, 151, 151, 154, 154, 155, 155, 155, 155] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[155, 155, 159, 159, 159, 159, 159, 159, 161, 161, 161, 161, 162, 162,
                      162, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[163, 163, 164, 164, 164, 164, 165, 168, 168, 169, 171, 171, 171, 171,
                      171, 172, 172, 172, 172, 172, 172, 173, 173, 173, 173] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[174, 177, 177, 177, 177, 177, 178, 178, 178, 182, 182, 182, 182, 182,
                      182, 182, 182, 182, 182, 182, 185, 185, 186, 186, 186] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12Orthogonal57BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal57BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[186, 186, 186, 187, 187, 187, 187, 187, 187, 188, 188, 188, 188, 189,
                      189, 189, 190, 190, 190, 190, 190, 190, 190, 190] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[190, 190, 190, 190, 191, 191, 191, 191, 198, 201, 201, 203, 203, 203,
                      203, 203, 203, 204, 204, 204, 206, 206, 206, 207, 207] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[207, 207, 208, 211, 211, 211, 211, 211, 211, 211, 211, 212, 212, 212,
                      212, 212, 212, 212, 212, 212, 212, 212, 215, 215, 216] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[216, 216, 216, 216, 216, 217, 217, 217, 217, 217, 217, 218, 218, 218,
                      218, 219, 219, 219, 220, 220, 220, 220, 220, 220, 220] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[220, 220, 220, 220, 220, 223, 223, 223, 223, 224, 227, 227, 228, 228,
                      228, 228, 228, 228, 229, 229, 229, 229, 229, 229, 230] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[230, 232, 232, 233, 236, 236, 236, 238, 238, 238, 238, 238, 239, 239,
                      239, 239, 239, 239, 239, 240, 240, 240, 240, 243, 243] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[244, 244, 244, 244, 244, 244, 245, 245, 245, 245, 245, 245, 246, 246,
                      246, 246, 247, 247, 247, 248, 248, 248, 248, 248, 248] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[248, 248, 248, 248, 248, 248, 249, 249, 249, 249, 250, 253, 253, 254,
                      254, 254, 254, 254, 254, 255, 255, 255, 255, 255, 255] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[256, 256, 256, 256, 257, 260, 260, 260, 260, 260, 261, 261, 261, 262,
                      262, 262, 262, 262, 262, 262, 262, 262, 262, 262, 265] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[266, 267, 267, 267, 267, 267, 267, 268, 268, 268, 268, 268, 269, 270,
                      270, 270, 270, 271, 271, 271, 272, 272, 272, 272, 272] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[272, 272, 272, 272, 272, 272, 272, 273, 273, 273, 273, 274, 277, 277,
                      282, 282, 282, 282, 282, 282, 282, 282, 282, 282, 282] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[282, 283, 283, 283, 283, 283, 286, 286, 286, 286, 286, 286, 286, 286,
                      286, 286, 286, 286, 286, 286, 286, 286, 287, 287, 287] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[290, 290, 290, 290, 290, 290, 290, 290, 290, 292, 292, 292, 292, 292,
                      293, 293, 293, 293, 293, 293, 293, 295, 295, 295, 295] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[295, 295, 295, 295, 295, 295, 295, 295, 298, 298, 298, 298, 298, 301,
                      301, 301, 301, 301, 301, 301, 301, 301, 301, 301, 301] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[301, 301, 302, 302, 302, 302, 302, 305, 305, 305, 307, 307, 307, 307,
                      307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[307, 310, 310, 310, 310, 310, 310, 310, 310, 314, 314, 314, 314, 314,
                      314, 316, 316, 316, 316, 316, 316, 316, 316, 316, 316] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12Orthogonal57BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal57BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[316, 316, 316, 316, 316, 317, 317, 317, 317, 318, 318, 318, 318, 318,
                      322, 322, 322, 326, 326, 326, 326, 326, 326, 326] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[326, 326, 326, 326, 327, 327, 327, 327, 328, 331, 331, 331, 331, 331,
                      331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[331, 331, 331, 334, 334, 334, 334, 334, 334, 334, 334, 334, 334, 334,
                      334, 334, 335, 336, 336, 336, 336, 336, 336, 336, 336] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 337, 337, 337,
                      337, 338, 341, 341, 341, 341, 341, 341, 341, 341, 341] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[341, 341, 341, 341, 341, 342, 342, 342, 342, 342, 345, 345, 345, 345,
                      345, 345, 345, 345, 345, 345, 345, 345, 345, 345, 345] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[345, 371, 371, 371, 374, 374, 374, 374, 374, 374, 374, 374, 374, 374,
                      374, 374, 374, 374, 375, 375, 375, 375, 375, 375, 375] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 376, 376,
                      376, 376, 376, 378, 378, 378, 378, 378, 378, 378, 378] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[378, 378, 378, 378, 378, 378, 379, 379, 380, 380, 380, 382, 382, 382,
                      382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[382, 382, 382, 382, 382, 384, 384, 384, 384, 384, 384, 384, 384, 384,
                      384, 384, 384, 384, 384, 385, 385, 385, 385, 385, 385] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[385, 385, 385, 385, 385, 385, 385, 385, 385, 385, 385, 385, 386, 387,
                      387, 387, 387, 387, 391, 391, 391, 391, 391, 391, 391] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[391, 391, 391, 391, 391, 391, 391, 392, 393, 393, 393, 393, 395, 395,
                      395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[395, 395, 395, 395, 395, 395, 397, 397, 397, 397, 397, 397, 397, 397,
                      397, 397, 397, 397, 397, 397, 398, 398, 398, 398, 398] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 398,
                      399, 399, 399, 399, 399, 401, 401, 402, 402, 402, 402] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[402, 402, 402, 402, 402, 402, 402, 402, 403, 403, 403, 403, 403, 405,
                      406, 406, 406, 406, 406, 406, 406, 406, 406, 406, 406] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[406, 406, 406, 406, 406, 406, 406, 408, 408, 408, 408, 408, 408, 408,
                      408, 408, 408, 408, 408, 408, 408, 409, 409, 409, 409] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409,
                      409, 414, 414, 414, 414, 414, 416, 416, 416, 416, 416] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12Orthogonal57BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal57BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[416, 416, 416, 416, 416, 417, 417, 417, 417, 418, 418, 418, 418, 418,
                      428, 428, 428, 431, 431, 431, 431, 431, 431, 432] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[432, 432, 433, 433, 433, 433, 433, 433, 433, 435, 435, 435, 435, 435,
                      435, 435, 435, 435, 435, 435, 435, 435, 435, 436, 436] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[436, 436, 436, 436, 436, 436, 436, 436, 436, 436, 436, 436, 436, 436,
                      436, 436, 437, 438, 438, 438, 438, 438, 440, 440, 440] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 440, 441, 442, 442,
                      442, 443, 445, 445, 445, 445, 445, 445, 445, 445, 450] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 452, 452, 452, 452,
                      452, 452, 452, 452, 452, 452, 452, 452, 452, 454, 455] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455, 455,
                      455, 455, 455, 455, 456, 456, 456, 456, 456, 458, 458] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 459, 459,
                      459, 459, 459, 461, 466, 466, 466, 474, 474, 474, 474] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[474, 474, 474, 474, 474, 474, 474, 474, 475, 475, 475, 477, 477, 477,
                      477, 477, 477, 477, 477, 477, 477, 477, 477, 477, 477] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[478, 478, 478, 478, 478, 478, 478, 478, 478, 478, 478, 478, 478, 478,
                      478, 478, 478, 478, 478, 479, 479, 479, 479, 479, 481] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[481, 481, 481, 481, 481, 481, 481, 481, 481, 481, 481, 481, 481, 482,
                      482, 482, 482, 482, 485, 485, 485, 485, 485, 485, 485] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[485, 485, 486, 486, 486, 486, 486, 486, 487, 487, 487, 487, 489, 489,
                      489, 489, 489, 509, 509, 509, 509, 509, 509, 509, 509] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[509, 510, 510, 510, 510, 510, 510, 510, 510, 510, 510, 510, 510, 510,
                      510, 510, 510, 510, 510, 510, 510, 510, 510, 510, 510] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[513, 513, 513, 513, 513, 513, 513, 513, 513, 513, 513, 513, 513, 513,
                      513, 513, 513, 513, 513, 515, 515, 515, 515, 515, 515] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[515, 515, 518, 518, 518, 518, 518, 518, 518, 518, 518, 518, 518, 520,
                      520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520,
                      520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[520, 522, 522, 522, 522, 522, 522, 522, 522, 522, 522, 522, 522, 522,
                      522, 522, 522, 522, 522, 522, 524, 524, 524, 524, 524] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12Orthogonal57BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12Orthogonal57BundledMultiplePackedOffsetChunk0 r else
      candidate12Orthogonal57BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12Orthogonal57BundledMultiplePackedOffsetChunk2 r else
      candidate12Orthogonal57BundledMultiplePackedOffsetChunk3 r))

private def candidate12Orthogonal57BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12Orthogonal57BundledTail.multipleCost r) r.val
        (candidate12Orthogonal57BundledMultiplePackedOffset r)
        candidate12Orthogonal57BundledMultiplePackedE
        candidate12Orthogonal57BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12Orthogonal57BundledMultiplePackedRow r) := by
  unfold candidate12Orthogonal57BundledMultiplePackedRow; infer_instance

private theorem candidate12Orthogonal57BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12Orthogonal57BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal57BundledMultiplePackedCover (r : Fin 1596) :
    candidate12Orthogonal57BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12Orthogonal57BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal57BundledMultiplePackedRow00
    · exact candidate12Orthogonal57BundledMultiplePackedRow01
    · exact candidate12Orthogonal57BundledMultiplePackedRow02
    · exact candidate12Orthogonal57BundledMultiplePackedRow03
    · exact candidate12Orthogonal57BundledMultiplePackedRow04
    · exact candidate12Orthogonal57BundledMultiplePackedRow05
    · exact candidate12Orthogonal57BundledMultiplePackedRow06
    · exact candidate12Orthogonal57BundledMultiplePackedRow07
    · exact candidate12Orthogonal57BundledMultiplePackedRow08
    · exact candidate12Orthogonal57BundledMultiplePackedRow09
    · exact candidate12Orthogonal57BundledMultiplePackedRow10
    · exact candidate12Orthogonal57BundledMultiplePackedRow11
    · exact candidate12Orthogonal57BundledMultiplePackedRow12
    · exact candidate12Orthogonal57BundledMultiplePackedRow13
    · exact candidate12Orthogonal57BundledMultiplePackedRow14
    · exact candidate12Orthogonal57BundledMultiplePackedRow15
    · exact candidate12Orthogonal57BundledMultiplePackedRow16
    · exact candidate12Orthogonal57BundledMultiplePackedRow17
    · exact candidate12Orthogonal57BundledMultiplePackedRow18
    · exact candidate12Orthogonal57BundledMultiplePackedRow19
    · exact candidate12Orthogonal57BundledMultiplePackedRow20
    · exact candidate12Orthogonal57BundledMultiplePackedRow21
    · exact candidate12Orthogonal57BundledMultiplePackedRow22
    · exact candidate12Orthogonal57BundledMultiplePackedRow23
    · exact candidate12Orthogonal57BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal57BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal57BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal57BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal57BundledMultiplePackedCoeff)
      (s := 19) (P := 1596) (by decide) candidate12Orthogonal57BundledTail.multipleCost
      nineteenNaturalMultipleGuard candidate12Orthogonal57BundledMultiplePackedOffset
      (v := candidate12Orthogonal57BundledMultiplePackedV) (target :=
      candidate12Orthogonal57BundledMultiplePackedN) (edge :=
      candidate12Orthogonal57BundledMultiplePackedE) (step :=
      candidate12Orthogonal57BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12Orthogonal57BundledMultiplePackedCover n hn hg hb

theorem candidate12Orthogonal57Bundled_universal :
    Universal candidate12Orthogonal57BundledMatrix.toQuadraticForm' :=
  candidate12Orthogonal57BundledTail.universal_of_represented_initials
    candidate12Orthogonal57BundledUnitPacked_initial
    candidate12Orthogonal57BundledMultiplePacked_initial

theorem candidate12Orthogonal57Bundled_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12Orthogonal57BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12Orthogonal57Bundled_universal

end Freely290
