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

/-! # Candidate 12 orthogonal 02 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 02 bundled matrix. -/
def candidate12Orthogonal02BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -5], ![0, 2, -1, -4], ![0, 0, 3, 2], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 02 bundled unit masks.
-/
def candidate12Orthogonal02BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000480080400⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 02 bundled unit. -/
def candidate12Orthogonal02BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal02BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 02 bundled multiple masks.
-/
def candidate12Orthogonal02BundledMultipleMasks : List ShiftMaskRow :=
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
          0x82082040020822,
          0xc0040820820400648208004082082040060020c004482082040060c20c004002,
          0x082060060820c0002820820400608204004482082040020820c0040020820600,
          0x60820c004082082240060820c004082082000020c20c004082006040060820c0,
          0x002820820400608204004082082040060c22c004082082040064820800028208,
          0x22400600204004082082000060820c004082006040060820c004082082240060,
          0x820c004482082000060822c0040020060600648208004082082040060020c004
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x800000802000044,
          0x0008840000800200044224884000080220084020088400008022000440008844,
          0x0008022000442048840000802200040200880000080220000420088440008002,
          0x0004420088400008022000442008800000802200044200884000080020004420,
          0x0884000080220024420088400008020000042008840000802200044220884000,
          0x0802200844200884000084220000400088400008022000442048840000802200,
          0x240200884000084200004420088440008022000442208840000802200a442008
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x20000400248000,
          0x0000020000404008000000002020040000800400020200000000080000000020,
          0x0004000080000004020240400008004800002000040004800000000200004040,
          0x0800000000200004000000000000020000000048000000002008040000800000,
          0x0402000040000800080000200000002080000000020000400008000000402000,
          0x0400000000800202000040000800000000200804000080000000020200400000,
          0x0040000020000400208000000002008040000800000000200404000080000002
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x40000000000000,
          0x0000000000000000000400000000000000000000000000004000000002020080,
          0x0000000000000000000000000000000000000000000000000000000800000000,
          0x0000000000000000000080000000040400400000000002000000000000000000,
          0x0000000000000000000000000004000000000020000000000000000000000000,
          0x0000008000000000040000000000020000000000000000000000000000000008,
          0x0000000000400000000000000008000000000000040000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x8000000002000,
          0x0400008000000002000040000800000000200004000000000000020000000008,
          0x0000000020000400008000000002000040000800000000200000000080000000,
          0x0200004000080400000020000400000000000002000040000800000400200004,
          0x0000800000000200004000000000000020000400008000000002000040000800,
          0x0000002000040000800000000200004000080000000020000400008000000002,
          0x0000400008000000002000000000800000000200004000080000000020000400
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x2000000000000000000000000000000080000000000000400000,
          0x0000000000000000000000000000000000000000000000004004000000000020,
          0x0000000000000000000000000000008000040000000000000000000200000000,
          0x0000000000000000000000080000000000400000000000000000000000000000,
          0x0000000000000000000000000004000000000000000000000000000000000000,
          0x0000000000000000000000040000000000000000000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000004000000000000000000000000000,
          4 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨14,
      freelyPackedNat%[
          0x400000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 02 bundled multiple. -/
def candidate12Orthogonal02BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal02BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 02 bundled tail. -/
def candidate12Orthogonal02BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12Orthogonal02BundledMatrix
    where
  coefficient := 257
  change := ![![1, 0, 0, 89], ![0, 1, 0, 17], ![0, 0, 1, 5], ![0, 0, 0, 38]]
  change_checked := by decide +kernel
  unitRows := candidate12Orthogonal02BundledUnit
  multipleRows := candidate12Orthogonal02BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 257 candidate12Orthogonal02BundledUnitMasks (by decide +kernel)
      (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 257 candidate12Orthogonal02BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12Orthogonal02BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -5, -1, -4, 2⟩

private def candidate12Orthogonal02BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0x1a02008011028838e2c76fb,
      0x7f938804224070100815f645a817ddbdf7efa6fecb7889eb2000000920827120
    ],
        freelyPackedNat%[
            0x149011ff6f44c5e14f924506,
            0xb2bb39b1394b855ec0a7ce749946e28043641892d7910d6c81865220195a5a52
          ],
        freelyPackedNat%[
            0xd20f964c601fd7176524227,
            0x55b71f5362a3af82f72c46c4f7307d251703faf20c0a8cb701328540edc12962
          ],
        freelyPackedNat%[
            0x10c1e2c0fd2cd0712721b903,
            0x80261486ebb0afc8776e52677143bf9deb84a0e9801521fc730214a9219c5614
          ],
        freelyPackedNat%[
            0x109ad7ff41446e813f43bce0,
            0x08bca154ede9142173d03615c43807bd9804b8bdfff805db81608709d2007560
          ],
        freelyPackedNat%[
            0x10d37f9fb83100013d5fdfdd,
            0xd74001d7effbf19a88001637f77fb8420000babd77c7a80001e20fa8fbff8000
          ],
        freelyPackedNat%[
            0xd24000000000002c0800000,
            0x00000020000000000000098000000000000b450000000000061c600000000000
          ]],
      [freelyPackedNat%[
          0x400000000,
          0x0000400000000000000000080080000000100000000052000800000000000001
        ],
        freelyPackedNat%[
            0x82000000000000,
            0x0000000000040000000000080080000000000000000002000800000600000000
          ],
        freelyPackedNat%[
            0x20000000080000000000000,
            0x0000000800000000000000000080000000100000000040000000001200000008
          ],
        freelyPackedNat%[
            0x20000000080000400000000,
            0x0000400000000000000000080080000000100000000052000000000400000000
          ],
        0x40000000000000000000000100000000000000001000000000000]⟩,
    ⟨[freelyPackedNat%[
        0x258b4782e9e5d4800000000,
        0x000001fb1416ae54642c80080000000020000000000000000d8191f60c20a898
      ],
        freelyPackedNat%[
            0x589430249c0c4485080020,
            0xd000b14b0002a444600028000940048801949806900040a0048111940c20a818
          ],
        freelyPackedNat%[
            0x189000229a190001406020,
            0x6801808a0402aa10602846090c404580f610b040481490602581111604002010
          ],
        freelyPackedNat%[
            0x5084600684110100682000,
            0x2001008914160a440000644801c0458864001a04a8201320008100000c200008
          ],
        freelyPackedNat%[
            0x240a060028a000400086028,
            0x280041d300000e4404000000200040200010020088301200008000a004000880
          ],
        freelyPackedNat%[
            0x20800000000000400200000,
            0x0000000810040000000060480880000000040042000000000001905600000000
          ]],
      [freelyPackedNat%[
          0x1da74b87d161a23000000002,
          0x00000004ebe951ab99d30000000000000000000000000000027e6e09f3df5766
        ],
        freelyPackedNat%[
            0x824904c141009040820516,
            0x002800002068000802c10030101732000002040806890c0682484400024b5403
          ],
        freelyPackedNat%[
            0x158541051141009258949a05,
            0x000e0400e18141011b411026500c02020820010903030000506e2e00a2984222
          ],
        freelyPackedNat%[
            0x150349031140800078148844,
            0x058408048388100180121032023c1a50004345a806432c1bc072080030040044
          ],
        freelyPackedNat%[
            0x52041821160820002809005,
            0x028a00000128010910800080402d2250000040000182040402086009e1415700
          ],
        freelyPackedNat%[
            0x10830800400000023a160312,
            0x000000040a4040200000103292000000000000000008000000620a0000000000
          ]]⟩,
    ⟨[freelyPackedNat%[
        0x20000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ]],
      [freelyPackedNat%[
          0x1e4fcb96daef96f9f5d3ed84,
          0xd97cb6db8d2c83efb58269b6577a27cb8d20fd2736d7adb4d47bfbb6df6d86df
        ],
        freelyPackedNat%[
            0x1dfd92fb34bcef62db65bacf,
            0x6fc7db6f9b43b5f7fb36b7dbb5b0ef7ff649e7f559e4b6dd7db73b9cfdb6cb7c
          ],
        freelyPackedNat%[
            0x29004214900100e02080650,
            0x06a10800b492581000790400c805d014409a0a508229020203c0044200021000
          ],
        freelyPackedNat%[
            0x8002200000000020,
            0x00100000c018000000000000000700000004000a000040000008804100402000
          ],
        freelyPackedNat%[
            0x400000000000000,
            0x0000000000000000000000000000000000000000000040000000000100000000
          ],
        0x100000000000000000000000000000]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x20000000008000100002,
          0x0000000000000000020000080000000020000000000000000800000000000001
        ]]⟩⟩

private def candidate12Orthogonal02BundledUnitPackedN : Words :=
  [freelyPackedNat%[
      0x7ffffffff,
      0xfffffe000000000000007ffffffffffffffffffffffffffff800000000000000
    ],
    freelyPackedNat%[
        0x1fffffffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    freelyPackedNat%[
        0x1555555555555552aaaaaaaa,
        0xaaaaab555555555555552aaaaaaaaaaaaab555555555555552aaaaaaaaaaaaaa
      ],
    freelyPackedNat%[
        0x666666666666664cccccccc,
        0xcccccc6666666666666633333333333333266666666666666333333333333333
      ],
    freelyPackedNat%[
        0xd2d2d2d2d2d2d2a5a5a5a5a,
        0x5a5a5b2d2d2d2d2d2d2d696969696969696d2d2d2d2d2d2d2e96969696969696
      ],
    freelyPackedNat%[
        0x9b649b649b649b4936c936c,
        0x936c9249b649b649b649b24db24db24db249b649b649b649b324db24db24db24
      ],
    freelyPackedNat%[
        0x492db6d2492db6db6da4925,
        0xb6da492492db6d2492db692496db692496db6d2492db6d24916db692496db692
      ],
    freelyPackedNat%[
        0x9249249b6db6db6db6c9249,
        0x24936db6db6db64924924db6db6db249249249b6db6db649224924db6db6db24
      ],
    freelyPackedNat%[
        0x11c71c71c71c71c0e38f1c71,
        0xc71c7038e38e3871c71c0e38e38e3c71c7038e38e38e3871c471c71c71c71c38
      ],
    freelyPackedNat%[
        0x1e07e07e07e07e0703f01f81,
        0xf81f81c0fc0fc07e07e0703f03f03f81f81c0fc0fc0fc07e0781f81f81f81fc0
      ],
    freelyPackedNat%[
        0x7ff8007ff800003ffe001,
        0xffe00000fff0007ff800003ffc003ffe00000fff000fff800001ffe001ffe000
      ],
    freelyPackedNat%[
        0x7fffff800000003fffffe,
        0x00000000ffffff800000003fffffc00000000ffffff000000001fffffe000000
      ],
    freelyPackedNat%[
        0x1ff8000000000007fc000000,
        0x000001ff0000000000007fc000000000001ff0000000000007fe000000000000
      ]]

private def candidate12Orthogonal02BundledUnitPackedE : ℕ :=
  freelyPackedNat%[
      0xffffffffffffffbffffffff,
      0xfffffeffffffffffffffbfffffffffffffeffffffffffffffbffffffffffffff
    ]

private def candidate12Orthogonal02BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12Orthogonal02BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59, 59, 59, 59, 59, 59, 59, 59, 59, 117] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 117, 175, 175, 175, 233, 233,
              233, 233, 233, 233, 233] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 291, 291,
              291, 291, 291, 291, 291] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291,
              291, 291, 291, 291, 349] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12Orthogonal02BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12Orthogonal02BundledTail.unitCost r) r.val
        (candidate12Orthogonal02BundledUnitPackedOffset r)
        candidate12Orthogonal02BundledUnitPackedE
        candidate12Orthogonal02BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12Orthogonal02BundledUnitPackedRow r) := by
  unfold candidate12Orthogonal02BundledUnitPackedRow; infer_instance

private theorem candidate12Orthogonal02BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84, candidate12Orthogonal02BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12Orthogonal02BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledUnitPackedCover (r : Fin 84) :
    candidate12Orthogonal02BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12Orthogonal02BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal02BundledUnitPackedRow00
    · exact candidate12Orthogonal02BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal02BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal02BundledTail.unitCost ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal02BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal02BundledUnitPackedCoeff) (s :=
      1) (P := 84) (by decide) candidate12Orthogonal02BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12Orthogonal02BundledUnitPackedOffset (v :=
      candidate12Orthogonal02BundledUnitPackedV) (target :=
      candidate12Orthogonal02BundledUnitPackedN) (edge :=
      candidate12Orthogonal02BundledUnitPackedE) (step :=
      candidate12Orthogonal02BundledUnitPackedS) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) candidate12Orthogonal02BundledUnitPackedCover n hn
      hg hb

open BitPlane

private def candidate12Orthogonal02BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -5, -1, -4, 2⟩

/-- Chunk 0 of the table `candidate12Orthogonal02BundledMultiplePackedV`. -/
private def candidate12Orthogonal02BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0x34ff60ad84b0be5ca92f8afcba53fd8601e25397fc03da12,
      0xe9f9d32061005762bf4421a618e6f7dd1374360e12b70374910c2b91798f3fe7,
      0xd0f78dcfdad173674a85fb8ee670cea8b1c0e6c152bcb6ba892013fa85db6742
    ],
        freelyPackedNat%[
            0x501180a122a518501f04c8844a41635320e82c4458cd5353,
            0x383917846544f5341112069a0d18da1e2b94d985e0ec1b64d01282a8d8290164,
            0x8574019d888150e42493c82112d9226c2a8906a1864344a718e0b33cc2055484
          ],
        freelyPackedNat%[
            0x108f90018c838f552e49989c102a51c8f7e02e9cd142e71e,
            0xe316e7245d297744053026b3bf857e1fc64389bc5ee7cf241f7403afbb71feb4,
            0xa8820a62d469e28be80e86ed8215e28c8eb8dd8ddd8404371ab0a14ef9fa12b0
          ],
        freelyPackedNat%[
            0x3496b085a8fd048f1e05774a021a9a219cb6021b4851f911,
            0xf9fbb70006c4c31495406613fac681e4817f811a9624d41220f392c3a832434f,
            0x6dd50deb8ec0512f49ec680d64d4003521c020268e0a062d050c1ca854951690
          ],
        freelyPackedNat%[
            0x44a030ad260195085e8ca27c59b15effeb983e71db7e51ea,
            0x1b320e8927d8d53660d22f3afb5b0949702cdf1d6b0200c5a04cfd3e4a4e0b1e,
            0x45d743b3233563e430016e8d54c98015ad216b96535fe01180ae1de6f35241e0
          ],
        freelyPackedNat%[
            0x4474d12d8696ce8aa9ff2ea238d3010dce2e505c28ee7008,
            0x03a609bd624dd23224408f698fe1f6ec7e695cb5a6f55a119515f47019d936b1,
            0xb840906628604300c1014223b4e9ea3b3bd8fbd78ff7eec19ccce61000100142
          ],
        freelyPackedNat%[
            0x400241000aea8c0c4aa17a268b51048d8eeecd09200ea34b,
            0xc3bb8b9d151cd73a7516c1d7dbfbcdfcaa0ff717cd244cc7c3f548a7b3a1f90e,
            0x14a1df99068df1d9fc7f9140030614e600000020104010018008008000040142
          ],
        freelyPackedNat%[
            0x60f38320a47ce7ca74f1c27a7869386f4d70f0ff8fd16c64,
            0xd0557a10286529414a60a6101038061085f209a40b0991013e5781c422224621,
            0x19144426d8880022c040348cc10602401110004402620011008c04c440800060
          ],
        freelyPackedNat%[
            0x40cf0cc2083101183061c0401820611f0800e6030a08181,
            0x08000421408a040c81822800600008030180021830020061fe0900f8c00c00c0,
            0x20020008a1300000018040010008008000000078008000020110010000180180
          ],
        freelyPackedNat%[
            0x1fcfefe0000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x20004120000002000000001040400000001000000000000,
          0x0000004080000080000800000000000000000040000000000000000000000000,
          0x0008000000020c00000000100800010040060000200000006001000100008001
        ],
        freelyPackedNat%[
            0xb0008121000002000000000040400000000000000000000,
            0x0400000280000080000800000000000000000040000020080000000000000000,
            0x0200000000000000000000100000010040000000200000002000000000000801
          ],
        freelyPackedNat%[
            0x10000004100002000000001040400000001000000000000,
            0x0000004200000080000900000000000000000000000020080000000000000000,
            0x0208200000000400000000100800000000040000200000004001000000000000
          ],
        freelyPackedNat%[
            0x90004120000002000000001000000000001000000000000,
            0x0400004200000080000000000000000000000000000020000000000000000000,
            0x0000000000000800000000000800000040000000000000004001000000008800
          ],
        freelyPackedNat%[
            0x20004001100000000000001000400000000000000000000,
            0x0000000200000000000800000000000000000000000020000000000000000000,
            0x0000200000000000000000100800000000000000200000000000000000000000
          ],
        freelyPackedNat%[
            0xb0000021000000000000001000000000000000000000000,
            0x0000000000000000000000000000000000000000000000080000000000000000,
            0x0200000000000c00000000000000000000000000200000000000000000000000
          ],
        freelyPackedNat%[
            0x80008001000000000000000000000000001000000000000,
            0x0400000280000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000020000000000000000000000000000
          ]]⟩

/-- Chunk 1 of the table `candidate12Orthogonal02BundledMultiplePackedV`. -/
private def candidate12Orthogonal02BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0x7242641340095870892c0011d6048190124b199254025650,
        0xf4a80040a240828a004d00240024b2261b60a04a201319302150110100080920,
        0xd4586a0274665d040722a118a4b5c106c886c301a4a0101e602001ef46803081
      ],
        freelyPackedNat%[
            0x2b0000834108184181081013c044800888460902140000d4,
            0xf488014aa202800aa0590000043430025963082a2013b986a2d111000448810a,
            0xba40683050269d10002221c81800a0148c084601a8e0105c220141ee20800c60
          ],
        freelyPackedNat%[
            0x1a4202015009403180241111462081008a4e0182041a04c0,
            0x542008440200908aa44010280414a2228b4080e2201120082380510304580812,
            0x22104a2234240d1427002110bc81c100488b9801844010522012486f462420c0
          ],
        freelyPackedNat%[
            0x2040919109011911482841030210000810078090444a50d0,
            0xb428094802501280001c0014001480225f0020600013b18882f1100308480830,
            0x4000681074424d04840022082491e116408700012860004e2210088c64842800
          ],
        freelyPackedNat%[
            0x120206934948112100082000800c01181801081040420010,
            0xf408014aa20002a0040c0025002002805442a0aa201a008483b0710100100000,
            0xf0104000100288300300029038006002000f900020a0080a2232000548248080
          ],
        freelyPackedNat%[
            0x3202de124948087048046101141480088a4f9800004c4000,
            0x00880806a242000200540a06002002005421288e001314028161000008508030,
            0xd850400018420824a20020b880300100c423040020001112401001c000a00020
          ],
        freelyPackedNat%[
            0x100048114140102100081102820480909041900840085210,
            0xa0000840800000820009003004341002002320620009a1088061200004000000,
            0x0208000050005100a00020088004000200050000000010000000000000240002
          ],
        freelyPackedNat%[
            0x3002d020800082000000001140401000001111000500000,
            0x1400000080000200000100280000200000400020000000100221000000000000,
            0x0000200040001c00000000000000000400060000200000000000000000200000
          ],
        freelyPackedNat%[
            0x80000001000000000000000000000000000000000000000,
            0x0000000200100000000010000000000000000000000000000280010000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x100000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x41d000c04b6260c0003842c29832c4125a04441a9018102,
          0x0b51b4104d8545451b02e18060434558001416118824024140068c2c818716c1,
          0x000790cd008922434055580643481aa9210000b0521ca0a09cc01210815b0204
        ],
        freelyPackedNat%[
            0x8d002004b0a08e16d388c809003461251042600200880b,
            0x0841d69118a44d0102a061c053c945002088120004c44240440e86b8c20070c4,
            0x018000cd808820804019000043021648115020b6020706a08c44a210111a4318
          ],
        freelyPackedNat%[
            0x48c000884122208029088a800806a6524300244a2a1a128,
            0x03134430452d28105aa06500c0c84549209840101024020040048c10d1a42285,
            0x01050405801802ca58c81002030216490310206600064481080ca01090104008
          ],
        freelyPackedNat%[
            0x40800400220a004008106a00881182740a00444a0008000,
            0x0155300009a00d4553a0208043000d0800845001560402401006069452060241,
            0x0186900c010022c910850805434002690350009e5306808011c0340000180000
          ],
        freelyPackedNat%[
            0x431006ca2a40486324288e028021a05408004642a008008,
            0x084706b041010d44192000c092420851009807110ac44001180a8e04e08450c1,
            0x018195050201024040c05807400218001000000c010b62811904100080010100
          ],
        freelyPackedNat%[
            0x48900640602a00c1400000428824c054490204081000022,
            0x0045b00054042c0048028000a8400418008053000320000010088a3c92a122c1,
            0x0104008c019002090050080640400ac812500000400000210100040000100100
          ],
        freelyPackedNat%[
            0x49900082280a40400808a40008340020120002020a0210a,
            0x0b0780a019040510500045c0508249100004000048c00241440c8cc000000641,
            0x0126004801000000000010044000028010100020020000010000000000180100
          ],
        freelyPackedNat%[
            0x800080420000002020484080006010000000408a08000,
            0x000600000c050000008004000000040000100110020000000402021000020480,
            0x0005000400000002400104000000006000000060100000008000000000000000
          ],
        freelyPackedNat%[
            0x4000000000000002000000000000000,
            0x0000000000000000000000000000000000000000000000000002000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x4000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 2 of the table `candidate12Orthogonal02BundledMultiplePackedV`. -/
private def candidate12Orthogonal02BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x9000a002148000084002400008800212000101200002001,
        0x000020041005081200a000108000004004880892001080004104800801108010,
        0x0000001001240080a00000011020401000090000094050010080200040000000
      ],
        freelyPackedNat%[
            0x6200080049010020100820012100040d142002000000002,
            0x00000008400a000400000000004000000010100020000841883070c000800000,
            0x8000800000580110000100000180000000000040100000000180004000002000
          ],
        freelyPackedNat%[
            0x8000000000000002000000000008000101000000000,
            0x0000000000040000000000100000000000080002000000005004000000000000,
            0x0000001000000000800000000000002000000000000000020000000040000000
          ]],
      [freelyPackedNat%[
          0x200090005a01010012e04802400002000018afc001fc0008,
          0x168640830e002040e017de4a051808002000410d4948648800420d040c20000c,
          0x13806020fc00000810580620040130450230342000030100120084040824488a
        ],
        freelyPackedNat%[
            0x5049d13ec02741dd7aed5010a143ee9c062d21493d101774,
            0x9fae873287e0e609f45f8149613d6fa75845a540db2f31ac24c20b24e0434fe8,
            0x3dc96eaf0283fa041f62c740405f2b4deda6d337e633acbc8e5e05ad1efb96a7
          ],
        freelyPackedNat%[
            0x201090400000a00000024862480060000490800002008008,
            0x080000218e000000e00000000300001008000000158040080040060008040009,
            0x00227140000000404000000008000087111000a4000282000000040001040800
          ],
        freelyPackedNat%[
            0x10000000000020000000000100000000,
            0x1e00000006000000e00040000000000000000000010000000000000000200000,
            0x0180600000000000000000000000100500000410000802000041000600000002
          ],
        freelyPackedNat%[
            0x10800080000060000000000000000000,
            0x1e00000008000000000000000000000000000000000000000000000000000000,
            0x0100000000000000001000000000000000000000000800040001000000000002
          ],
        freelyPackedNat%[
            0x40000000000000000000,
            0x0000000008000000000040000000000000000000020000000000000000000000,
            0x0000000000000000000000000800000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x80000000000000000000000000,
            2 × 0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

private def candidate12Orthogonal02BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12Orthogonal02BundledMultiplePackedVChunk0,
   candidate12Orthogonal02BundledMultiplePackedVChunk1,
   candidate12Orthogonal02BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0x7fffffffbffffeffefffff3fffff9ffffffffffffeffffff,
          0xe1fffffff1ffffff1ffc3fffffffff7ffffffffffc7ffffffffffffff7ffffff,
          0xfe7f8fffffffffffffeff9fff7ffeff8fffffbfffff77dfbfffefff9ffff7ffd
        ]]⟩⟩

private def candidate12Orthogonal02BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0x1f5ffe1f3ff03f7c1fcfe0ffbe0fcfa001f3e001fcfff21b,
      0xe17f90c7f1006f90fbf83ffc857eff9c37fc7fc043efe7f8000000010cbf9ff9,
      0xc3df88ff01c37fcff20dff3ffa50abf8e3bfd6817bf763bbea21b7f98dffaa0b
    ],
    freelyPackedNat%[
        0x70effff0feffe1bff837ffc85ff877dfff0dfffe43feffe6,
        0x1ee7ff3c0efff7ffe607ffbffac1cfe7ce03f3ffff9c1e7ffffffffffb7078f6,
        0x7db877cffffce03cfff386f1efbf570f5fe7bdfe870cdfe7ddff4e177f3ef7f7
      ],
    freelyPackedNat%[
        0x5af5aaa52aa6b5d6a5654a9d6ab2851555aeb52b1454a953,
        0x4aaab5695b4ac54a53456ad5ab96aad2a352956ad6b97554aaaaaaaaae1a2d52,
        0xd572ddaa54aa351556a72da55d2a99a248ca9aaad655b536b1559343266a3b56
      ],
    freelyPackedNat%[
        0x1356cd364dc8d9a6d671ec29ad2b2e2666cd39cda6643792,
        0x736b09ce6c932e436d958c27b22783a7239f558c24fd83e4cccccccc30ec269f,
        0x59849f839af2266d612fb01796432ecc8974eccc989a3f44c479c263dc4cad98
      ],
    freelyPackedNat%[
        0x463da4821b5594d252db3aacc56e95732d5574dad12e98a0,
        0xd75ec4592556da86cd4ca55191ad16b6bf4ab09aedc74b57a5a5a5a596150abc,
        0xb70a4de9b5940cebd88713a2a32666aa7f2a19a476b64a2d8d34af3025249ab9
      ],
    freelyPackedNat%[
        0x5e039d8187cc6c8dc60f19a3c2fe6b70e23d0c4671e17d84,
        0x2ffe13bce2d181ee292ba3f10cdd014db6c64f86a390db48639c639d7dbc9177,
        0xb0a1cae8704f7da03d850f7f93318561dd21a29cca86a3dbacd208e97522427c
      ],
    freelyPackedNat%[
        0x512f8390c133dc4221c778685ff638cfe0f71c404d1cfb8e,
        0x1fb9cf83e12fa821f8f39f3081c18f5ba9c5bc419fc3e0c21f83e07d00b310fd,
        0xf1f83e670c3e9dd7046d7e219ab037171b47f37cbd863a9c560fd1ff91e09200
      ],
    freelyPackedNat%[
        0x15c52b2a94a9765755522db574acaaf4b45856eaa8a9acd6,
        0xaa4a9ad14bb535454f52ea6556d6e58ef4969a95151694eb552ab556a515ba58,
        0xe4d55b7a5694b6a957482d74dd353aa58c6d3c292dd8d30d6774e4b5a6b4e352
      ],
    freelyPackedNat%[
        0x1976322c193258e599944e39d8c8c3673896677332313118,
        0xd38cecde7d39c6768e60f3b998e4f60cc0e31ce625eb388c66333998c5e6a49f,
        0x38f9eb8c66d8a70e66704eb6e039c0c1f069c031f2e0fc0e7998fec1b838fc60
      ],
    freelyPackedNat%[
        0x247d688aca6aeb6ea4bada9c95b20e8c94b8cd56d4699ea0,
        0x57e20aceda8b057db0c269d630ef221e7ba9366dd30aae20d29694b4a7dd02be,
        0xd6132fd5d188f2d2273ea4b3bec402a3ee830015ed5d101eff6b0445ff6b0122
      ],
    freelyPackedNat%[
        0x738c1986c716185e7c4646bbf38609e27381c34fcfe68181,
        0xcff9f901c88703737e3e183070dfd1e200633de3ccf64060318e738c67f3f980,
        0x30176ff3ce471002e6ff9b41800c0267fff8fff220c0101dfee7fa3a001800e2
      ],
    freelyPackedNat%[
        0x4a06acc4eb5773a946a3141afb3cf514a4208a6ad7b7df3f,
        0x741502116cca0275bebf6de7df282a1084b21575d6f76ecea52b5ad7ba2a4221,
        0x19024bd59757badfb9415484c1060045eeeaffdbcd9dfff28094054440ac0140
      ],
    freelyPackedNat%[
        0x39fd9bbd18c10818c5a152b9f77dfcf3939fa6d830904080,
        0xcc130633245901737e7edbefcfe7d9ee7a6ec32c320100206c99364c62264661,
        0x09112ff34ecff7fd9f3ecb73befdfddc0006004820401011818c04c440a40122
      ],
    freelyPackedNat%[
        0x77f38673c73ce7c63c58b1401104041070819e383070c181,
        0xdc170e30ecc7077ffffdc7dfbfdff7fdfe1dfce3cdfcff9e1c78f1c31dd1b91e,
        0xc6e89000c000100081004001800c00c40006003820c01013819c05c4409c00e2
      ],
    freelyPackedNat%[
        0x7fff7ffffffffffffbffefffeefbfbee0f7e6187cf0f3e7e,
        0x23e8f1cc1320f8800000000000000000000000200000000003f80fc000000000,
        0x00000000c000100081004001800c00c40006007820c01013819c05c440bc01e2
      ],
    freelyPackedNat%[
        0x4a0a554a14aa942942a54aa51545051554a1555528a8a141,
        0x54150a12a455050a4142aa2850282a1285512a8a290a91515552aa94a22a42a1,
        0x2915242a68a8452220411484c10602661113002c326200010108008000280140
      ],
    freelyPackedNat%[
        0xc0c998c18c3183183060c061986061998c186183030c181,
        0x98060c20c886060c81830c3060300c030062030c3203006066633318c00c04c0,
        0x3006400c71301800c18060090008008000040030008000020010010000300180
      ],
    freelyPackedNat%[
        0xe000200000000400100000000001e000186000c00000,
        0x0000000300180000000030000000000001800030000000018783c3e000000000,
        0x0000000080000000000000000000000000000040000000000000000000000000
      ],
    freelyPackedNat%[
        0x1f803fc0000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ],
    freelyPackedNat%[
        0x1fffc000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ]]

private def candidate12Orthogonal02BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x27077ee71e75ce1ce3d3af538ee3838efe70efbe9c7c70e0,
      0xee0b8719f66f838760e1df1c381c1709c2f995df1d85c8b8fffffffe71172370,
      0x9c8bb2177cdc2e9170e0ba46e0870173088b803e19710809c0ce02e2205e00f1
    ]

private def candidate12Orthogonal02BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12Orthogonal02BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal02BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 2, 3, 4, 4, 4, 4, 4, 4, 4, 9, 9, 9, 10, 11, 12, 12, 12, 13, 13, 13,
                      14, 15] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[15, 15, 16, 16, 17, 17, 22, 22, 24, 24, 25, 26, 26, 26, 27, 27, 27, 27,
                      28, 28, 28, 28, 28, 29, 29] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[29, 29, 31, 32, 32, 33, 33, 33, 33, 33, 35, 36, 36, 36, 36, 36, 36, 37,
                      37, 41, 41, 43, 44, 45, 45] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[45, 45, 46, 46, 46, 47, 48, 48, 48, 48, 48, 48, 49, 53, 53, 53, 54, 57,
                      58, 58, 58, 59, 59, 59, 60] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[61, 61, 61, 61, 61, 62, 62, 66, 67, 69, 69, 70, 71, 71, 71, 72, 72, 72,
                      72, 73, 73, 73, 73, 74, 75] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[75, 75, 75, 77, 78, 78, 79, 80, 80, 80, 80, 80, 82, 82, 82, 82, 82, 82,
                      83, 84, 88, 88, 90, 91, 94] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[94, 94, 94, 95, 95, 95, 96, 97, 97, 97, 97, 97, 97, 97, 103, 103, 103,
                      104, 105, 106, 106, 107, 108, 108, 108] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[109, 110, 110, 110, 110, 110, 111, 111, 115, 115, 117, 117, 118, 119,
                      119, 119, 121, 121, 121, 121, 122, 122, 122, 122, 122] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[123, 123, 123, 123, 125, 126, 126, 127, 127, 127, 127, 127, 127, 128,
                      128, 128, 131, 131, 131, 132, 132, 136, 136, 138, 139] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[140, 140, 140, 141, 142, 142, 142, 143, 144, 144, 144, 144, 144, 144,
                      144, 148, 148, 148, 149, 150, 151, 151, 151, 153, 153] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[153, 154, 155, 155, 155, 156, 156, 157, 157, 161, 161, 164, 164, 164,
                      164, 164, 164, 165, 165, 165, 165, 166, 166, 166, 166] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[166, 166, 166, 166, 166, 168, 169, 169, 169, 169, 169, 169, 169, 169,
                      169, 169, 171, 171, 171, 171, 171, 171, 175, 175, 177] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[178, 178, 178, 178, 178, 179, 179, 179, 179, 180, 180, 180, 181, 181,
                      181, 181, 185, 185, 185, 186, 186, 186, 186, 186, 187] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[187, 187, 187, 188, 188, 188, 188, 188, 188, 188, 192, 192, 194, 194,
                      194, 194, 194, 194, 195, 195, 195, 195, 196, 196, 196] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[196, 196, 196, 196, 196, 196, 198, 199, 199, 199, 199, 199, 199, 199,
                      199, 201, 201, 201, 201, 201, 201, 201, 201, 205, 205] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[207, 208, 208, 208, 208, 208, 209, 209, 209, 209, 210, 210, 210, 210,
                      210, 210, 210, 214, 214, 214, 217, 217, 217, 217, 217] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12Orthogonal02BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal02BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[218, 218, 218, 218, 224, 224, 224, 224, 224, 224, 224, 228, 228, 230,
                      230, 230, 230, 230, 230, 231, 231, 231, 231, 232] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[232, 232, 232, 232, 233, 233, 233, 233, 235, 236, 236, 236, 236, 236,
                      236, 236, 236, 236, 236, 236, 239, 239, 239, 239, 239] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[243, 243, 245, 246, 246, 246, 246, 246, 247, 247, 249, 249, 250, 250,
                      250, 250, 250, 250, 250, 254, 254, 254, 255, 255, 257] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[257, 257, 258, 258, 258, 258, 259, 259, 259, 259, 259, 260, 260, 264,
                      264, 267, 267, 267, 267, 267, 267, 268, 268, 268, 268] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[269, 269, 269, 269, 269, 269, 269, 269, 269, 271, 272, 272, 272, 272,
                      272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[272, 276, 276, 278, 279, 279, 279, 279, 279, 280, 280, 280, 282, 283,
                      283, 283, 283, 283, 283, 284, 288, 288, 288, 289, 321] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[321, 321, 321, 322, 322, 322, 322, 323, 323, 323, 323, 323, 323, 323,
                      327, 327, 329, 329, 329, 329, 329, 329, 330, 330, 330] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[330, 331, 331, 331, 331, 331, 331, 331, 331, 331, 333, 334, 334, 334,
                      334, 334, 334, 334, 334, 334, 334, 334, 334, 334, 334] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[334, 334, 338, 338, 340, 341, 341, 341, 341, 341, 342, 342, 342, 342,
                      343, 343, 346, 346, 346, 346, 346, 350, 350, 350, 351] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[351, 351, 351, 351, 352, 352, 352, 352, 358, 358, 358, 358, 358, 358,
                      358, 362, 362, 364, 364, 364, 364, 364, 364, 366, 366] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[366, 366, 367, 367, 367, 367, 367, 367, 367, 367, 367, 370, 371, 371,
                      371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[371, 371, 371, 377, 377, 379, 380, 380, 380, 380, 380, 381, 381, 381,
                      381, 382, 382, 382, 382, 382, 382, 382, 386, 386, 386] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[387, 387, 389, 389, 389, 390, 390, 390, 390, 391, 391, 391, 392, 392,
                      392, 392, 396, 396, 398, 398, 398, 398, 398, 398, 399] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[399, 399, 399, 400, 400, 400, 400, 400, 400, 400, 400, 400, 401, 402,
                      402, 402, 402, 402, 402, 402, 402, 402, 402, 402, 402] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[402, 402, 402, 402, 406, 406, 407, 408, 408, 408, 408, 408, 409, 409,
                      409, 410, 411, 411, 411, 411, 411, 411, 411, 415, 415] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[415, 416, 416, 416, 416, 416, 417, 417, 417, 417, 418, 418, 418, 418,
                      418, 418, 418, 422, 422, 423, 423, 423, 423, 423, 423] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12Orthogonal02BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal02BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[424, 424, 424, 424, 430, 434, 434, 434, 434, 434, 434, 434, 434, 435,
                      436, 436, 436, 436, 436, 436, 436, 436, 437, 437] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[437, 437, 437, 437, 437, 437, 441, 441, 442, 443, 443, 443, 443, 443,
                      444, 444, 444, 444, 445, 445, 448, 448, 448, 448, 448] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[452, 452, 452, 453, 453, 453, 453, 453, 454, 454, 454, 454, 455, 455,
                      455, 455, 455, 455, 455, 459, 459, 460, 460, 460, 461] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[461, 461, 462, 462, 462, 462, 463, 463, 463, 463, 463, 469, 469, 469,
                      469, 472, 473, 473, 473, 473, 473, 473, 473, 473, 473] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[473, 473, 476, 476, 476, 476, 476, 482, 482, 483, 486, 486, 486, 486,
                      486, 487, 487, 487, 487, 488, 488, 488, 488, 488, 488] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[488, 492, 492, 492, 493, 493, 493, 493, 493, 494, 494, 494, 494, 495,
                      495, 495, 495, 495, 495, 495, 499, 499, 501, 501, 501] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[501, 501, 501, 502, 502, 502, 502, 503, 503, 503, 503, 503, 503, 503,
                      503, 503, 504, 505, 505, 505, 505, 505, 505, 505, 509] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[509, 509, 509, 509, 509, 509, 509, 509, 513, 513, 514, 515, 515, 515,
                      515, 515, 516, 516, 516, 516, 517, 517, 517, 517, 517] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[517, 517, 521, 521, 521, 522, 522, 522, 522, 522, 523, 523, 523, 523,
                      524, 524, 524, 524, 524, 524, 524, 528, 528, 529, 529] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[529, 529, 529, 529, 530, 530, 530, 530, 536, 537, 537, 537, 537, 537,
                      537, 537, 537, 538, 538, 538, 538, 538, 538, 538, 538] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[538, 538, 538, 538, 538, 538, 538, 538, 538, 542, 542, 543, 543, 545,
                      545, 545, 545, 545, 545, 545, 545, 545, 545, 545, 545] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[545, 545, 545, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551,
                      551, 557, 557, 557, 557, 557, 557, 557, 561, 561, 562] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[562, 562, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563,
                      563, 563, 563, 563, 564, 564, 564, 564, 564, 564, 564] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[564, 564, 564, 564, 564, 564, 564, 564, 564, 564, 568, 568, 569, 577,
                      577, 577, 577, 577, 577, 577, 577, 577, 577, 577, 577] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[577, 577, 577, 577, 581, 581, 581, 581, 581, 582, 582, 582, 583, 583,
                      583, 583, 583, 583, 583, 583, 583, 583, 583, 587, 587] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[588, 588, 588, 588, 588, 588, 588, 588, 588, 588, 588, 588, 588, 588,
                      588, 588, 588, 588, 588, 589, 589, 589, 589, 589, 589] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12Orthogonal02BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal02BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[589, 589, 590, 590, 590, 591, 591, 591, 591, 591, 591, 595, 595, 596,
                      596, 596, 596, 596, 596, 596, 596, 596, 597, 597] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[597, 597, 597, 597, 597, 597, 601, 601, 601, 601, 601, 601, 601, 601,
                      601, 601, 601, 601, 601, 601, 601, 601, 601, 601, 601] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[605, 605, 606, 606, 606, 606, 606, 606, 606, 606, 606, 606, 606, 606,
                      606, 606, 606, 606, 606, 606, 606, 607, 607, 607, 607] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 607, 611,
                      611, 612, 612, 614, 614, 614, 614, 614, 614, 614, 614] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[614, 614, 616, 616, 616, 616, 616, 621, 621, 621, 623, 623, 623, 623,
                      623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[623, 627, 627, 628, 628, 628, 628, 628, 628, 628, 628, 628, 628, 628,
                      628, 628, 628, 628, 628, 628, 628, 628, 630, 630, 630] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[630, 630, 630, 630, 630, 630, 630, 630, 630, 630, 630, 630, 630, 630,
                      635, 635, 636, 636, 636, 636, 636, 636, 636, 636, 637] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[637, 637, 637, 637, 637, 637, 637, 637, 641, 641, 641, 641, 641, 641,
                      641, 641, 642, 642, 642, 642, 642, 642, 642, 642, 642] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[642, 642, 646, 646, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647,
                      647, 647, 647, 647, 647, 647, 647, 647, 647, 648, 648] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[648, 648, 648, 648, 648, 648, 648, 648, 648, 649, 649, 649, 649, 649,
                      649, 653, 653, 654, 654, 654, 654, 654, 654, 654, 654] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[654, 654, 654, 654, 654, 654, 654, 654, 654, 658, 658, 658, 658, 660,
                      660, 660, 660, 660, 660, 660, 660, 660, 660, 660, 660] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[660, 660, 660, 664, 664, 665, 665, 665, 665, 665, 665, 665, 665, 665,
                      665, 670, 671, 671, 671, 671, 671, 671, 671, 671, 672] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[672, 672, 672, 672, 672, 672, 672, 672, 672, 672, 672, 672, 672, 672,
                      672, 672, 676, 676, 677, 677, 677, 677, 677, 677, 677] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[677, 677, 677, 677, 677, 677, 677, 677, 677, 677, 681, 681, 681, 688,
                      688, 688, 688, 688, 688, 688, 688, 688, 688, 688, 688] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[688, 688, 688, 688, 692, 692, 693, 693, 693, 694, 694, 694, 695, 695,
                      695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[696, 696, 696, 696, 696, 696, 696, 696, 696, 696, 696, 696, 696, 696,
                      696, 696, 696, 700, 700, 701, 703, 703, 703, 703, 703] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12Orthogonal02BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12Orthogonal02BundledMultiplePackedOffsetChunk0 r else
      candidate12Orthogonal02BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12Orthogonal02BundledMultiplePackedOffsetChunk2 r else
      candidate12Orthogonal02BundledMultiplePackedOffsetChunk3 r))

private def candidate12Orthogonal02BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12Orthogonal02BundledTail.multipleCost r) r.val
        (candidate12Orthogonal02BundledMultiplePackedOffset r)
        candidate12Orthogonal02BundledMultiplePackedE
        candidate12Orthogonal02BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12Orthogonal02BundledMultiplePackedRow r) := by
  unfold candidate12Orthogonal02BundledMultiplePackedRow; infer_instance

private theorem candidate12Orthogonal02BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12Orthogonal02BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal02BundledMultiplePackedCover (r : Fin 1596) :
    candidate12Orthogonal02BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12Orthogonal02BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal02BundledMultiplePackedRow00
    · exact candidate12Orthogonal02BundledMultiplePackedRow01
    · exact candidate12Orthogonal02BundledMultiplePackedRow02
    · exact candidate12Orthogonal02BundledMultiplePackedRow03
    · exact candidate12Orthogonal02BundledMultiplePackedRow04
    · exact candidate12Orthogonal02BundledMultiplePackedRow05
    · exact candidate12Orthogonal02BundledMultiplePackedRow06
    · exact candidate12Orthogonal02BundledMultiplePackedRow07
    · exact candidate12Orthogonal02BundledMultiplePackedRow08
    · exact candidate12Orthogonal02BundledMultiplePackedRow09
    · exact candidate12Orthogonal02BundledMultiplePackedRow10
    · exact candidate12Orthogonal02BundledMultiplePackedRow11
    · exact candidate12Orthogonal02BundledMultiplePackedRow12
    · exact candidate12Orthogonal02BundledMultiplePackedRow13
    · exact candidate12Orthogonal02BundledMultiplePackedRow14
    · exact candidate12Orthogonal02BundledMultiplePackedRow15
    · exact candidate12Orthogonal02BundledMultiplePackedRow16
    · exact candidate12Orthogonal02BundledMultiplePackedRow17
    · exact candidate12Orthogonal02BundledMultiplePackedRow18
    · exact candidate12Orthogonal02BundledMultiplePackedRow19
    · exact candidate12Orthogonal02BundledMultiplePackedRow20
    · exact candidate12Orthogonal02BundledMultiplePackedRow21
    · exact candidate12Orthogonal02BundledMultiplePackedRow22
    · exact candidate12Orthogonal02BundledMultiplePackedRow23
    · exact candidate12Orthogonal02BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal02BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal02BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal02BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal02BundledMultiplePackedCoeff)
      (s := 19) (P := 1596) (by decide) candidate12Orthogonal02BundledTail.multipleCost
      nineteenNaturalMultipleGuard candidate12Orthogonal02BundledMultiplePackedOffset
      (v := candidate12Orthogonal02BundledMultiplePackedV) (target :=
      candidate12Orthogonal02BundledMultiplePackedN) (edge :=
      candidate12Orthogonal02BundledMultiplePackedE) (step :=
      candidate12Orthogonal02BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12Orthogonal02BundledMultiplePackedCover n hn hg hb

theorem candidate12Orthogonal02Bundled_universal :
    Universal candidate12Orthogonal02BundledMatrix.toQuadraticForm' :=
  candidate12Orthogonal02BundledTail.universal_of_represented_initials
    candidate12Orthogonal02BundledUnitPacked_initial
    candidate12Orthogonal02BundledMultiplePacked_initial

theorem candidate12Orthogonal02Bundled_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12Orthogonal02BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12Orthogonal02Bundled_universal

end Freely290
