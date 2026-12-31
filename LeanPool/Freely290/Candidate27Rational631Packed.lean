/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.GeneratedCandidate27Rational631Residues
public import LeanPool.Freely290.BitPlaneSquarefreeRows

/-! # Candidate 27 rational 631 packed

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27Rational631PackedTail :=
  candidate27Rational631Tail.toPeriodicShiftTail

private def candidate27Rational631PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 29, 0, -1, -3, -1, -7, 7⟩

private def candidate27Rational631PackedStep : List Bool :=
  [false, false, false, true, true, true]

/-- Chunk 0 of the table `candidate27Rational631PackedB000`. -/
private def candidate27Rational631PackedB000Chunk0 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
      0x50c306484857670c39313c857c9e9ed4adec0a6aa1,
      0xc15b6de095cd310cbb2d59e89f7feac3812809a0ea9a0bc84c87f755833ddcbe,
      0xe88826834d06f9f5f97ec6bcb681d0d17f5bfff770ecabd9008ff86fff6ebfff,
      0xffafefbbdefbd5ecfff477ffed6fdffdfdeffbfe22a8082eb5fdff7bfafebfff
    ],
          freelyPackedNat%[
              0x3842d27d7d9cad4a96f2d9ed96aac266acc2fa726a,
              0xb0ea759737a214c605932cd1e42262c3288a2a8000902b8be2c059aa4142ac14,
              0x15d547f8dc7605cdc2606aa4c3e54ebb980b88df94015b5d184c59571b9ceff8,
              0x868eab16c55c3090dc9e37668e94666bdc660d72208aa28030cec38a88656ed2
            ],
          freelyPackedNat%[
              0x750fcd6d33c7ffcf033ce5e2e03b60322af90982cb6,
              0x0b26b8264fdc6c87b717414131373c424845d21fefdd39a99481241f00c7a56f,
              0x75e558ffa5d5dedcac60ec99e80a2147ef003026a07dab2381150a824c11ecb9,
              0x7907cc645d7bcaf6d6873812bcecb149a1a8718adeded20d3ac82119172a9d5a
            ],
          freelyPackedNat%[
              0x160101e016db74bcd4813305bbcfdde490d83cab54b,
              0x6606ac5f7d242ec7881b36119e87053c5847fd50a74131b1e8c1c2c59ff1a806,
              0x8a858fdf78100154ba9b10f5b5fe03b80b03594d0a04f251e9cdc01c0855eb75,
              0x1710224e1d95cf089063f6fe4008dfad05fe95c20c2d83ce5ea803624109e83c
            ],
          freelyPackedNat%[
              0x693a393af80810044c233597c8cbff937f24e054100,
              0x2b0ab5ff7248d12620df23ee1ed806ff63b40219e78c420601060811cfbe5010,
              0x3b58018804700559e9ef6f12000603bff01c1da00005fd2c060200204855cff2,
              0xaeb55ffbaeb80b60b567fecdf77b0200257be2020ee7780b64579a01012fe780
            ],
          freelyPackedNat%[
              0x73dfae5fcff6aefbb3d8e8608420c048c0002084182,
              0x2b0e2fbdff6fffd95f2080000000137fbbfbbde6000000000000000a20000000,
              0x000010882632005dbffffdef9ff1fc000000000003f200000000000097ee5011,
              0x0140a0ca05b85940b567bbfdffd7fde6da000001f100000a77dff9befed00000
            ],
          freelyPackedNat%[
              0x7979bddffdf7fe7bbfffcf2f7fdf2fb23dfed66be5d,
              0xd4f1400000000000000000000000000000000000000000000000000000000000,
              0x00000e77d98dda220000000000000000000000000000000000000000dfbb9fee,
              0xfebf5d35f243a49f4a1800000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x28000000000000,
            2 × 0x0000000000000000000000000000000000000000000000000000000000000000
          ],
          freelyPackedNat%[
              0x2000000000000000000000,
              0x0000000000000000000000000000000000000000000000000020000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x2000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 1 of the table `candidate27Rational631PackedB000`. -/
private def candidate27Rational631PackedB000Chunk1 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x6a1292803088818200550a0000000000000,
          0x388c000000000000000000000000000000000000000000000200010000000000,
          0x0000000000000000000000000000000000000000aac000800000000000000000
        ],
          freelyPackedNat%[
              0x2881001514494a0087c1c40882301016092e200808,
              0x41810812222824422210240808000281080800000010014450a1000000002400,
              0x10840011c0000c114256088000200418a140020000a0d20412000c008090cc00,
              0x0000000405042010000000000280200840000000208000000000148000004000
            ],
          freelyPackedNat%[
              0x200a6001b142c38a002c14088032081120a64080424,
              0x4107050216104c02001008080800008028080008801000050001008000086400,
              0x2808021088820720005608a12880200090400008008002000000000080800000,
              0x0003000020042001000080000200100040100000880000800080008020004000
            ],
          freelyPackedNat%[
              0x20210005100152208480900083508092474708cc08,
              0x0103011020a80c50225000000000000129000200801000400000000000080000,
              0x3080000000020501c25140832000000000800008008ad3100000000080008400,
              0x000300402100001100000000008000080010000008c000000000000000000000
            ],
          freelyPackedNat%[
              0x22c472002102c202005401088820000940d01008820,
              0x818005000420221260400c000000020000080208080000000000000000000000,
              0x000002008180005102b401202800000000000200010804000000000000114400,
              0x0002008400042200000080000080200800000000020000000080008001000000
            ],
          freelyPackedNat%[
              0x24010013004500008240408c034020940022284120,
              0x0004080200900000000000000000048000000000000000000000000000000000,
              0x0000000000020504400000000000000000000000000000000000000000004000,
              0x000000c005040300000000000000000000000000000000000000040000000000
            ],
          freelyPackedNat%[
              0x86428000000180000010400000000000000000000,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x163ff95ed6d7fcf777e7dc02af58020000000000,
            0x0773e000000000000000000000000000000011c70c0000000df0026f00000000,
            0x0000000000000000000000000000000000000003553fff700000000000000000
          ],
          freelyPackedNat%[
              0x4000d42020828546280a2961480444200080d21043,
              0x30301045014701089c8e413163e859008095d474722750008c14210ec0429050,
              0xc632a5ea107030081108a00041445a43420108d7144508c005c3708a0a481315,
              0xa28c2223c8728422df4e5261653d8277280f2da105210826a02e483910ed1922
            ],
          freelyPackedNat%[
              0x5401800e04082051a20240b42180800002090401250,
              0x3a00d0a1c946100990805010d62b414e861240a511068c9003567c2042b109ce,
              0x007059063021100024008210074fcbc4460508752054006a8589a2c8090222c8,
              0xd27434195800c442bc021339b80d84d02bc138091511b44a6021832c0a100cc4
            ],
          freelyPackedNat%[
              0x401084420639280565022004320024c08b090950253,
              0x224092c108430084942102a000648950920744a0048380000200871432058209,
              0x01220064201d800a0108b058841993a6081280d240040842000c00d06146008d,
              0xe5ec861b40eb44020c646e3ab90a86d111c15c014422c507fa0762291c890a60
            ],
          freelyPackedNat%[
              0x451001700c9108413200a20402c0e04283010d30280,
              0x321020a80907800c808c500001000100904440115040000000000015dc400000,
              0x04001d20025820880100905c020e0040000004000001008000000000186403d1,
              0xa9e0f300584210a494e408b1080c4a1124040002001800001218621580261000
            ],
          freelyPackedNat%[
              0x1001850400210000040322033100c06082010910082,
              0x0808924080000020000000000000180044000000000000000000000000000000,
              0x000011882660208014000200400000000000000000000000000000004044001f,
              0x5148a20a08b85860218045020020000000000000000000058920004000000000
            ],
          freelyPackedNat%[
              0xc20002002080004400000900000100400000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000020002000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 2 of the table `candidate27Rational631PackedB000`. -/
private def candidate27Rational631PackedB000Chunk2 : BitPlane.Signed :=
  ⟨[0x0,
          freelyPackedNat%[
              0x80000000000000000000000,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x7ffffffbffefffbffeff7ffffcffbf7fffffffdffff,
            0xffffffff7efffff7ffdfbf7be8c00eebabae8baaea9aabf551ed09eb7ddef761,
            0x32ae9bffffff7fffdfff7bfbffffffdfffc406189bfff7bffac00f908a91c503,
            0x0853108425046b53802b88401394300a4294042faaea0aa14a82148425094200
          ],
          freelyPackedNat%[
              0x1a100080001080100800008210000008c0880021180,
              0x0004002000100002008010104940062108068088089801000048060978dee700,
              0x32a68180731140294a4010993508c23d04001be760086220480080000a908502,
              0x0851008405044b51802188400014300a42840423aa6a0a200a00000420000000
            ],
          freelyPackedNat%[
              0x385890542168cb640d21488013d4418c82089485120,
              0xa14a023887100a4840a661900000040000002000282000000220001483210800,
              0x0000040000000000220090143000000004000010800008500820000080014000,
              0x080010000100200100030000030000020000000000c0a0000000000020000000
            ],
          freelyPackedNat%[
              0x200000000000000000000000100001004000000014,
              0x0000000000010000000000000000000000000000002000000000000000000000,
              0x0000000004000000000000000000000000000000000000000000000000000000,
              0x0002000000000000000000000000000000800000000000000000000000000000
            ],
          freelyPackedNat%[
              0x200000000000000000000000200000000000000000,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

private def candidate27Rational631PackedB000 : BitPlane.InitialBatch :=
  ⟨⟨candidate27Rational631PackedB000Chunk0, candidate27Rational631PackedB000Chunk1,
    candidate27Rational631PackedB000Chunk2,
      ⟨[],
        [freelyPackedNat%[
            0x100000000080000000040000000020000,
            0x0000100000000080000000040000000000000000000000000000000000000080,
            0x0800200000008000000004000000002000200000000000000000800000000800,
            0x0000004000000002000000001000000000000000000000000000000800000000
          ]]⟩⟩,
    [freelyPackedNat%[
        0x7ffffffffffffffffffffffffffffffffffffffffff,
        0xffffffffffffffffffffffffffffe00000000000000003f80c07ffffffffffff,
        0xc0001ffffffffffffffffffffffffffffffffffff3fffffff00ffcffffffffff,
        0xfffffffffffffffffffffffffffffffffffffffc0000000fffffffffffffffff
      ],
      freelyPackedNat%[
          0x1ffffffffffffffffffffc07fff80fe000000060,
          0x3fffe00000000000000000000000000000001ffffc0000000ff00fff00000000,
          0x000000000000000000000000000000000000000ffffffff00000000000000000
        ],
      freelyPackedNat%[
          0x7ffffffffffffffffffffffffffffffffffffffffff,
          0xffffffffffffffffffffffffe00000000000000000000007f0000fffffffff80,
          0x3fffffffffffffffffffffffffffffffffe01ffffffffffff0000f0000000000,
          0x000000000000000000000000000000000000000c000000000000000000000000
        ],
      freelyPackedNat%[
          0x5555555555555555555555555555555555555555555,
          0x55555555555555555555555555554aaaaaaaaaaaaaaaa95556ad55555555554a,
          0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555,
          0x555555555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaaaaaa
        ],
      freelyPackedNat%[
          0x3333333333333333333333333333333333333333333,
          0x3333333333333333333333333333266666666666666664ccc264ccd333333359,
          0xa66666666666666666666666666666666666799995999999999990cccccccccc,
          0xccccccccccccccccccccccccccccccccccccccca666666666666666666666666
        ],
      freelyPackedNat%[
          0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
          0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0fe1e1e1e1e1e1e1e1c3c3e1c3c30f0f0f0b8,
          0x5e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e0787838787878787803cc3c3c3c3,
          0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c9e1e1e1ee1e1e1e1e1e1e1e1e
        ],
      freelyPackedNat%[
          0x2a55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa5,
          0x5aa55aa55aa55aa55aa55aa55aa54b54ab54ab54ab54a956ab56a95aa55aa552,
          0x94ab4b54ab54ab54ab54ab54ab54ab54ab4b4ad52ad52ad525252a56956a956a,
          0x956a956a956a956a956a956a956a956a956a9562b54ab544ab54ab54ab54ab54
        ],
      freelyPackedNat%[
          0x3399cc663399cc663399cc663399cc663399cc66339,
          0x9cc663399cc663399cc6633983399398cc673398cc673260c060c183399cc603,
          0x27338c673398cc673398cc673398cc6733939319c0e63319c9c9c098e673198c,
          0xe673198ce673198ce673198ce673198ce6731980c6733988cc673398cc673398
        ],
      freelyPackedNat%[
          0x43e1f0783c1e0f87c3e1f0783c1e0f87c3e1f0783c1,
          0xe0f87c3e1f0783c1e0f87c3e1c3e03e0f0783c1f0f87c38703870e03c1e0f81c,
          0x383c0f87c3e0f0783c1f0f87c3e0f0783c1c1c1e00f83c1e0e0e00e00783e1f0,
          0xf87c1e0f0783e1f0f87c1e0f0783e1f0f87c1e00f87c3e00f0783c1f0f87c3e0
        ],
      freelyPackedNat%[
          0x7c01ff803fe00ff803fe007fc01ff007fc01ff803fe,
          0x00ff803fe007fc01ff007fc01fc01c00ff803fe00ff800000000001c01ff0000,
          0x3fc01007fc00ff803fe00ff803ff007fc0001fe003003fe00000000007fc01ff,
          0x007fe00ff803fe00ff801ff007fc01ff007fe003007fc00f007fc01ff007fc00
        ],
      freelyPackedNat%[
          0x1ffffc0000ffffc00007fffe00007fffe00003ff,
          0xff00003ffff80001ffff800000001fff00003ffff00000000000001ffe000000,
          0x00000007ffff00003ffff00003ffff800000000003ffc0000000000007fffe00,
          0x007ffff00003ffff00001ffff80001ffff800003ff80000fff80001ffff80000
        ],
      freelyPackedNat%[
          0x7ffe000000000fffffffff8000000007ffffffffc00,
          0x0000003ffffffffe0000000000001fffffffc000000000000000000000000000,
          0x00001ff8000000003ffffffffc000000000000000000000000000000f8000000,
          0x007ffffffffc000000001ffffffffe00000000000000000fffffffe000000000
        ],
      freelyPackedNat%[
          0x7ffffffffffff0000000000000000007fffffffffff,
          0xffffffc000000000000000000000000000000000000000000000000000000000,
          0x00001fffffffffffc00000000000000000000000000000000000000000000000,
          0x007fffffffffffffffffe0000000000000000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x7ffffffffffffffffffffffffffffff800000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x00000000000000000000000000000000000000000000000000000000ffffffff,
          0xff80000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x3ffffffffffffffffffffffffffffffffffffffffff,
        0xffffffffffffffffffffffffefffeffffffffffffffffdfbf5fbf7efffffffaf,
        0xdfffefffffffffffffffffffffffffffffefeffff5fffffff7f7f57f7fffffff,
        0xfffffffffffffffffffffffffffffffffffffff5fffffff7ffffffffffffffff
      ],
    []⟩

private theorem candidate27Rational631PackedB000_checked :
    candidate27Rational631PackedB000.check candidate27Rational631PackedCoeff
        candidate27Rational631PackedStep =
      true :=
  by decide +kernel

private def candidate27Rational631PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate27Rational631PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate27Rational631PackedWhich (r : Fin 56) : Fin 1 :=
  (if r.val < 28 then
    (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0] :
          Array (Fin 1)).getD
      r.val 0
  else
    (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0] :
          Array (Fin 1)).getD
      (r.val - 28) 0)

private def candidate27Rational631PackedStart (r : Fin 56) : ℕ :=
  (if r.val < 28 then
    (#[0, 0, 68, 98, 98, 98, 98, 98, 100, 100, 288, 288, 296, 296, 296, 298, 300, 300,
            308, 316, 316, 316, 346, 348, 365, 365, 373, 373] :
          Array (ℕ)).getD
      r.val 0
  else
    (#[373, 373, 493, 510, 510, 510, 517, 517, 519, 519, 549, 549, 556, 556, 563, 570,
            572, 572, 572, 579, 579, 579, 586, 653, 669, 669, 939, 939] :
          Array (ℕ)).getD
      (r.val - 28) 0)

private theorem candidate27Rational631PackedChecks :
    ∀ j,
      (candidate27Rational631PackedBatches j).check candidate27Rational631PackedCoeff
          candidate27Rational631PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate27Rational631PackedB000_checked

private def candidate27Rational631PackedRow (r : Fin 56) : Prop :=
  BitPlane.rangeCheck 1 56 (candidate27Rational631PackedTail.cost r) r.val
        (candidate27Rational631PackedStart r)
        (candidate27Rational631PackedBatches (candidate27Rational631PackedWhich r)).edges
        (candidate27Rational631PackedBatches
            (candidate27Rational631PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 56)

private instance (r : Fin 56) : Decidable (candidate27Rational631PackedRow r) := by
  unfold candidate27Rational631PackedRow; infer_instance

private theorem candidate27Rational631PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 56, candidate27Rational631PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate27Rational631PackedCover (r : Fin 56) :
    candidate27Rational631PackedRow r :=
  by
  let b : Fin 1 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 1,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 56,
          candidate27Rational631PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate27Rational631PackedRows000
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate27Rational631Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate27Rational631Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate27Rational631PackedTail.universal_of_bitplane_sf_rows_comp
      candidate27Rational631PackedCoeff (by decide +kernel)
      candidate27Rational631PackedBatches candidate27Rational631PackedStep (by decide)
      candidate27Rational631PackedChecks candidate27Rational631PackedWhich
      candidate27Rational631PackedStart candidate27Rational631PackedCover _ hc f hf
  have noEx : ∀ j, (candidate27Rational631PackedBatches j).exceptions = [] := by
    decide +kernel
  intro j e he
  rw [noEx j] at he
  contradiction

end Freely290
