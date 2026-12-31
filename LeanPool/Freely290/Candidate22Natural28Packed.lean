/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate22Natural28Core
public import LeanPool.Freely290.BitPlaneSquarefreeRows

/-! # Candidate 22 natural 28 packed

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private def candidate22Natural28PackedTail :=
  candidate22Natural28Tail.toPeriodicShiftTail

private def candidate22Natural28PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 7, 0, -2, -2, -2, -1, 2⟩

private def candidate22Natural28PackedStep : List Bool :=
  [false, false, true, true, false, false, true, false, false, true]

/-- Chunk 0 of the table `candidate22Natural28PackedB000`. -/
private def candidate22Natural28PackedB000Chunk0 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
      0x3b7666788e429e4cfc3e7051d557b6680c95f39048e5ce88,
      0xb7ea1801ccfee3067a267a7ea008b4cd3e075a41eec68aa34330e3f3c30cd64c,
      0xcc41a368f1b1a7af1508afd064af0e93f5123cb8cc0000000669d01a84655969,
      0x161df3e677456ee7c15e776a4020f3f06412ff50260e05eb7301459cfffdbff6
    ],
          freelyPackedNat%[
              0x2ed0f47c0aa5be795176ba7798a5e0b8ea0d67189cf93002,
              0x6e40753f1a4b87c95beb1a793102971d6c700e68f2af7ddcca4998a457ca4454,
              0x2f34346ab383d8541e2355f100e5ce1eec58574c115505544024b5b04d6f3cb5,
              0x91a528f007db668308e548aa1e2ef1f97a5c1944019bb551987b2d4ac050b8d4
            ],
          freelyPackedNat%[
              0x12ae65742d4b9a3f41f80468a8d8271de12c9a97fa391a28,
              0x860cf7d79d849964e8fcd0d4f80099b0bb5113b41e22f89c01ca7b668ca86720,
              0xd423db45ee9449d007ba15829a9605de31d82319821400644005ffd68074d9b1,
              0xc3d117397ce4605626bb6beae2b7a99cbc2577262dd4d5f7ce1ae74a4ddc2548
            ],
          freelyPackedNat%[
              0x1096d553b3261588a301924987c1095a373c8f209c64f8c2,
              0x6cc17873b29bcf85352d4cc1bb829f903cd6d4fa4247fef809e2f4815e81369c,
              0xd8425606768147af2f4e7e004474d19d5bc6c474895105100038629bed06070e,
              0x55e74a045a0d7f0e7422fff228964028330a93440b9a658502149d804251b8d4
            ],
          freelyPackedNat%[
              0x2eed7d5d1801d7cfbf25ba03a5637a0243b54c689bc00da4,
              0x3eaa69f9827f3d625c47db0e010081ec18aa17d8a6d6370716ae28dc08041aa9,
              0x9b85ca6aba09fd820fb87eb82b7c09e1628a09a80a48a8a005547c9cd1561037,
              0xa0f13355082fff29b10bbc220afe1679af4076338b2ae01da89f1f627174afe2
            ],
          freelyPackedNat%[
              0x1d000001aefc57f004bb46148333fbf77cc82228feb9c784,
              0x7ec780bc002336101d80000bca8006012be05a18c2d90003c000000247003d00,
              0x280603003d00da39b5496cc32a6b02017c003e00025602664000029f0007e01f,
              0xfe012c0013780208c15229b0b64400796efb18528efd212a00245a800d8c8d88
            ],
          freelyPackedNat%[
              0x1aefba800056104158693b1b8b9fdd1170dc60785,
              0x4e9dfe00001cc00000001f9000002002c8463214a6fdbba0000000c120000000,
              0x37f8000000078c426749feb7d48003fe000000000349ad8000007d600000002f,
              0xfffe80000508881aab6a36f3d4fbffd4000cf4108ff75e000031a000ced90000
            ],
          freelyPackedNat%[
              0x400000000c23993425f3f7777f77f73fb039d868,
              0x80000000000000000000000000000000f5b1cd62180000000000000000000000,
              0x00000000000651bd989600000000000000000000000000000000000000000040,
              0x0000000005040a58fb62ef565fb5feaffdf303ac700000000000000000000000
            ],
          freelyPackedNat%[
              0x29c604a580c00000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000012d35585048400000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x4400000000000010000000000000000000000,
            0x0000009000000000000000000000000000210000000000000000000002000000,
            0x0000000000000000000000000000000000000000000000000000000100024001
          ],
          freelyPackedNat%[
              0x800000000000000000000000000000000000000000,
              0x0000000000000000000000000450400000000000000000002000000000100002,
              0x0000000000000000000000000000200000000002000050011080000000000000,
              0x0000000080000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x400000000000000000000080000000000000000000000010,
              0x0000000000000000000000000001400000000000000000000000000000000000,
              0x000000900000000000000000000000000001000000a04008a802000000800000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x400000000000000000000000000000000000002,
              0x0000000000000000000000000000000000000000200010011000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ],
          freelyPackedNat%[
              0x420000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000024000
            ],
          freelyPackedNat%[
              0x40000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 1 of the table `candidate22Natural28PackedB000`. -/
private def candidate22Natural28PackedB000Chunk1 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x1400000408082040a45000a0000001282801af814000455,
          0x420089840000e30002020600800010001741a811528846910000000820002080,
          0x0f20400020400402411a12540971012882000d0400000000000018a0000400c1,
          0x0001a30010042442d94560c4021801c4019b84c0420b40130000a46000000000
        ],
          freelyPackedNat%[
              0x1c0000600000820408040000000000000080129000000400,
              0x020008000000e3000202145030000e4016010801428002810000300000000000,
              0x0c00000020000402010802500021013946000300000000000000100000040041,
              0x0001a30010042442c1446040000001c000128440020a00030022e06000000000
            ],
          freelyPackedNat%[
              0x1440002044c80040026201088000031748401e2014808f88,
              0xe28181940000d5000804145090000a0059030211500886011000208822401800,
              0x0548000020020806d41a0654c511002082000c04000000000000084080057061,
              0x00410100109495d95d0509c000126264021044c00409c0118000640000000000
            ],
          freelyPackedNat%[
              0x10000020045802000ac70003902002074ac9022004000d19,
              0xc300000000111000000012000000100051438210500844840000008840401080,
              0x0068000000420034c000e2447440000980000e00000000000000006080014000,
              0x00008200031431d3914031c09002010593108580800949020022402000000000
            ],
          freelyPackedNat%[
              0x19000000095002000820011b140403050a4018f000040a61,
              0xe300010d001013000800104020000400c5002810420094120000008900800800,
              0x0a0040000006040000088215ad6801310000010000000000000018000001004c,
              0x000120001250450af06149c48008606196460c80862800000002804000000000
            ],
          freelyPackedNat%[
              0x680000008a3011994000397c2015420048c0058,
              0x4000118000012000020004400000180009422011008884140000004840002000,
              0x0c00000000000c3ac0086a14f910000080000000000000000000008000000008,
              0x000000000084104220211900161060e1021dc9c0c40a0b100002440000000000
            ],
          freelyPackedNat%[
              0x100000002650010040002074200060804840795,
              0x210000000000000000000000000000001c43a201400040000000000000000000,
              0x0000000000000c06450090400000000000000000000000000000000000000020,
              0x000000000080a088a160094002000040938ccc40000080000000000000000000
            ],
          freelyPackedNat%[
              0xc42010180200080808808c000000000,
              0x0000000000000000000000000000000002000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x000000000104a0525a015084800a010000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x60bfff9e202171b3f10836c4699140201420010381033002,
            0x14046460bfec003ff079e8034fffc13c2000400484662928afffcf14893fc53f,
            0xd0112ffbd3b872c10aa501aa0080fc0429ffd07bfffffffffff786087ffa8700,
            0x9b3848ffec0b08000012862a010094026820320a389404600fc90a8ffffffff7
          ],
          freelyPackedNat%[
              0x4214b912202161b3e1000684288040001020000381023002,
              0x000464602d400038a059a9ae09bda0b40000000400202108a02e0c0408044101,
              0x90100bd9c20850400aa5002a0000cac231ccb092e91ed158152b06007fba8200,
              0x8920086d680a000000008000010004020820000a1890000007d511968b32a304
            ],
          freelyPackedNat%[
              0x4231d00220010492700816400883a0081100a10589312002,
              0x043e20608daa008dd15928a903ff00212024012c813228282e098222952a8062,
              0x6000aa2c9b2951412081008a02846840182060e200a40a048510810f16908110,
              0x42885882c80a0804008202396961801800002213384420ac2a00020072a47828
            ],
          freelyPackedNat%[
              0x629a9d0bb0020402610814800959340021140100e0315000,
              0x100400401722088ae160680c4ff54023202005668d12014841f9c1041011467c,
              0x20168ffb0819300022a0012802041c02101b008bb5f672a06fc4410214400000,
              0x41904850400802240090040848e08c0a400010020150100422001100f52f10ca
            ],
          freelyPackedNat%[
              0x201028490014d200018cc6402d09c001400810281633000,
              0x106c402068a400c5101001ab0a4a010820b45084a1552040a8000206802a8202,
              0x1006a1f006a1c04022c001220006a0400020800000a883581001630000008412,
              0x500604000829020000988430480498102020002e190424c4000419087a14b304
            ],
          freelyPackedNat%[
              0x1a002700000009c642a8138080530a00009523002,
              0x08080642002208000000002404000000200405aa800408480000000698000000,
              0x000100000001904008240020020000000000300002098e5f8000020000000000,
              0x0908500004090004001a021928a0881a0820200901c030e00004000048c4de30
            ],
          freelyPackedNat%[
              0x1004000001002284409280200400200029422002,
              0x107200000000000000000000000000000014108c252200000000003000000000,
              0x00000000000181c022610108000000000000000001b650000000000000000010,
              0x00000000082200200000060248050012400030130000000000080000b1220000
            ],
          freelyPackedNat%[
              0x1009ea023404c480002000042000000,
              0x0000000000000000000000000000000300080000000000000000000000000000,
              0x0000000000082200000000000000000000000000000000000000000000000000,
              0x000000000c280a20001880292140000000000000000000000000000000000000
            ]]⟩

/-- Chunk 2 of the table `candidate22Natural28PackedB000`. -/
private def candidate22Natural28PackedB000Chunk2 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x400000000000000002000004000000004000,
          0x0000000000008400000000100000000040000000000002000000200040000000,
          0x0008000000000004000080200000000400000000000000000000008040000010,
          0x0000440000000000000000022000010020000000000000000000804000000000
        ],
          freelyPackedNat%[
              0x2000000000000000,
              0x0000000000000000000000000000000000002000000000000000000000000000,
              0x0000000000000000800000000000000000000000000000000000000000000000,
              0x0000000000000000000000000010000000800000000000000000040000000000
            ]],
        [freelyPackedNat%[
            0x1aa00060eee32df80773469fbcc6f45a9a31e86bdde6badf,
            0xe1eef5e5402d7bc017a4146d600025c2b6b94dabc6d718e5100000ef2a0033c0,
            0x2c8730003d89d1685eb73c0e6d5ec3bb5e0021c80000000000184e32a003d8c7,
            0x72dba38014b5bd5ae7f66e799cc798c9d256b665a36ebe67b0086b3100000000
          ],
          freelyPackedNat%[
              0x64424b9511149002988190f041a889a40d88171003100730,
              0x3c30020ca8420005a250290216d85a080d0482501820250a6d269d101188441a,
              0x537002ad40642493000041c11280244080294ea06b28773233c6904d04200428,
              0x0104184ac95ac0ac1069410042282424000841120c1d41100996100a5555555c
            ],
          freelyPackedNat%[
              0x600000000000280000000001000000000000400080000,
              0x00000000120000014009020008050030040000000000000080010d0004010020,
              0x000001508010080000010000000000000025800260c4c8ccc843000006980000,
              0x0000000100000200000000000000000004000000000000880080000028a8caa2
            ],
          freelyPackedNat%[
              0x400000000000000000000000000000000000000000000000,
              0x0000000020000000000000000c00400000000000000000000210800000100002,
              0x000001d000000000000000000000000000000002a31317031000000000000100,
              0x00000000000000000000000000000000000000000000000000000000c1565514
            ],
          freelyPackedNat%[
              0x520000000000000000000000000000000000000,
              0x0000008000000000000000000000000000000000003b20312000000000000000,
              0x0000000000000000000000000000000000000000000000000000000094030040
            ],
          freelyPackedNat%[
              0x40000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000002006000
            ]]⟩

private def candidate22Natural28PackedB000 : BitPlane.InitialBatch :=
  ⟨⟨candidate22Natural28PackedB000Chunk0, candidate22Natural28PackedB000Chunk1,
    candidate22Natural28PackedB000Chunk2,
      ⟨[],
        [freelyPackedNat%[
            0x1fe00061fffffffc0fffffffffffffffffffffffffffffff,
            0xffffffffc03fffe01fe61ffff0003fc3fffffffffffffffff00030ffffc03fc0,
            0x3ffff0043fcfffffffffffffffffc3ffff003fcc0000000000187fffe007f8ff,
            0xffffff801ffffffffffffffffffffffffffffffffffffffff03ffff100000009
          ]]⟩⟩,
    [freelyPackedNat%[
        0x3fd66679fffffffcffffffffffffffffffffffffffffffff,
        0xffffffffccc0000660067ffff00cffcc00000000000000000330f3ffffccffcc,
        0xc00003fcc03fffffffffffffffffcfffff333ff0cc0000000679ffffe667f980,
        0x000000666000000000000000000000000000000000000000333ffffcffffffff
      ],
      freelyPackedNat%[
          0x603fff9fffffffffffffffffffffffffffffffffffffffff,
          0xffffffffffffffffffffe0000fffc03fffffffffffffffffffffcfffffffffff,
          0xfffffffffffffffffffffffffffffc0000ffc03fffffffffffe7ffffffffffff,
          0xffffffffffffffffffffffffffffffffffffffffffffffffffc0000fffffffff
        ],
      freelyPackedNat%[
          0x3562d2b5555555559aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
          0xaaaaaaaa9a6aaaad354d3555555a6a9aaaaaaaaaaaaaaaaaa969a9aaaa9a555a,
          0x6aaaa6aa5565555555555555555566aaaa6955665955555552ccaaaaad2d54aa,
          0xaaaaaad2caaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa955555a55555555
        ],
      freelyPackedNat%[
          0x533649eccccccccc89999999999999999999999999999999,
          0x99999999b6e666648cdb73333cc919b599999999999999999b275b6666490cf6,
          0xd99991990cd333333333333333332d999924ccd2c8ccccccc9a59999849ccde6,
          0x66666649a6666666666666666666666666666666666666666b0cccc9cccccccc
        ],
      freelyPackedNat%[
          0x5bd0b5096969695ed2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d,
          0x2d2d2d2d178b4b50a9743a5a569ead16d2d2d2d2d2d2d2d2de86a14b4b5ea957,
          0xad2d2ad156a5a5a5a5a5a5a5a5a5852d2d7a6957a16969696b50ad2d2f496f4b,
          0x4b4b4b0b54b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b48156969e96969696
        ],
      freelyPackedNat%[
          0x63ff40118e718e5fe31ce31ce31ce31ce31ce31ce31ce31,
          0xce31ce31e80c7380ae7fc39c68e00e171ce31ce31ce31ce31ff801738c5ff1a8,
          0x0e31c0e158f9c639c639c639c639fa31ce804e57fd8e718e7400b1ce2ff67073,
          0x8c738c0be738c738c738c738c738c738c738c738c738c738fea718e0e718e718
        ],
      freelyPackedNat%[
          0x6d4555554a52b5af5a94a56b5a94a56b5a94a56b5a94a56b,
          0x5a94a56b555ad6aa1ad556b525aa9abeb5a94a56b5a94a56b55554d6a50a94aa,
          0x9a94a9abca5b5294ad6b5294ad6b5694a5552502a8a52b5ad55594a57aad2ad6,
          0xa5295aa14d6a5295ad6a5295ad6a5295ad6a5295ad6a5295aa92b5aa52b5ad4a
        ],
      freelyPackedNat%[
          0x98000019364d9355326c9b26cd9364d9326c9b26cd9364d,
          0x9326c9b2556c9b2ab37fe4d9b93feceb26cd9364d9326c9b2aaaaa64c9a01900,
          0x1326c131535264d9364d9b26c9b25726c9557657fec9b26c9fff59365551b51b,
          0x364d935409b364d9364c9b26c9b364d9364c9b26c9b364d9001b26c064d9366c
        ],
      freelyPackedNat%[
          0xe0000001c78e1c553c70e3c70e1c78e1c38f1c38f1e3871,
          0xe3c70e3c554f1c2abc7fe71e3e3ff0ffc70e1c78e1c38f1c3fffff78f1ffe1ff,
          0xdc38fe3ea3ac78e1c78e1c38f1c3abc70eaa87a8030e3c70e00061c78001c063,
          0xc78e1c0011c3871e3870e3c70e3c78e1c78f1c38f1c3871e0023c700871e3870
        ],
      freelyPackedNat%[
          0x657aaaab4ad5ab500952a56ad5ab52a54a95ab56a54a952b,
          0x56ad5a9500254a800ad552b5656a95aaad5ab52a54a95ab56aaaaa2a54aa94aa,
          0x8a95a96a96aad5ab52a54a95ab56aaad5aaa92aaa95a952a555554ad55535556,
          0xad5ab55554a952b56ad5a952a56ad5ab52a54a95ab56ad4aaaa952aaad4a952a
        ],
      freelyPackedNat%[
          0x98555559366cd9aa264c9b366cd9b366cd93264c993264d,
          0x9b366cd9aab66cd54c801b2646401903366cd9b366cd93264000004c99001900,
          0x1326c1b01b0c993264c99326cd9b03366c001b00026cd9b3600066c980026064,
          0xc993260006cd9b264c993264c9b366cd9b366cd93264c993003264c0c993264c
        ],
      freelyPackedNat%[
          0xe0000001c78f1e00c78f1c3870e1c3870e1c3870e1c3871,
          0xe3c78f1e00078f000f0003c787801e03c78f1e3c78f1e3c78000008f1e001e00,
          0x23c701c01c0f1e3c78f1e3c70e1c003870001c000070e1c38000070e00038007,
          0x0e1c380018f1e3c78f1e3c78f1c3870e1c3870e1c3870e1c000387000e1c3870
        ],
      freelyPackedNat%[
          0x100000001f80fe00007f01fc07f01fc07f01fc07f01fc07e,
          0x03f80fe00007f000100003f808002003f80fe03f80fe03f80000000fe0002000,
          0x03f80200200fe03f80fe03f80fe0003f80002000007f01fc000007f000040007,
          0xf01fc00000fe03f80fe03f80fe03f80fe03f80fe03f80fe00003f8000fe03f80
        ],
      freelyPackedNat%[
          0x1fff00000f8001fff8001fff8001fff8001fff80,
          0x03fff0000038000000001c0000000000000fffc000fffc00000000f000000000,
          0x3c0000000000003fff0003fff00003c000000000007ffe000000780000000007,
          0xffe000001f0003fff0003fff0003fff0003fff0003fff000003c00000fffc000
        ],
      freelyPackedNat%[
          0x1e00000000ffffe0000001ffffffe0000001fffff,
          0xfc000000000000000000000000000000000fffffff0000000000000000000000,
          0x000000000000003ffffffc000000000000000000038000000000000000000078,
          0x000000001ffffc0000003ffffffc0000003ffffffc00000000000000f0000000
        ],
      freelyPackedNat%[
          0x1fffffffffffffe00000,
          0x00000000000000000000000000000003fff00000000000000000000000000000,
          0x00000000000fffc0000000000000000000000000000000000000000000000000,
          0x000000000000000000003fffffffffffffc00000000000000000000000000000
        ],
      freelyPackedNat%[
          0xfffffffffffe0000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x000000001fffffffffffc0000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0xfc2aaaafffffffd57ffffffffffffffffffffffffffffff,
        0xffffffffd55fffeaafeaaffff7f55fd5fffffffffffffffff555557fffd55fd5,
        0x5ffff5fd5fd7ffffffffffffffffd5ffff555fd555fffffffaaabfffeaabfabf,
        0xffffffaaafffffffffffffffffffffffffffffffffffffffd55ffff57fffffff
      ],
    []⟩

private theorem candidate22Natural28PackedB000_checked :
    candidate22Natural28PackedB000.check candidate22Natural28PackedCoeff
        candidate22Natural28PackedStep =
      true :=
  by decide +kernel

private def candidate22Natural28PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate22Natural28PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate22Natural28PackedWhich (r : Fin 588) : Fin 1 :=
  (if r.val < 294 then
    (if r.val < 147 then
      (if r.val < 73 then
        (if r.val < 36 then
          (if r.val < 18 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              r.val 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 18) 0)
        else
          (if r.val < 54 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 36) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 54) 0))
      else
        (if r.val < 110 then
          (if r.val < 91 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 73) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 91) 0)
        else
          (if r.val < 128 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 110) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 128) 0)))
    else
      (if r.val < 220 then
        (if r.val < 183 then
          (if r.val < 165 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 147) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 165) 0)
        else
          (if r.val < 201 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 183) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 201) 0))
      else
        (if r.val < 257 then
          (if r.val < 238 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 220) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 238) 0)
        else
          (if r.val < 275 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 257) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 275) 0))))
  else
    (if r.val < 441 then
      (if r.val < 367 then
        (if r.val < 330 then
          (if r.val < 312 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 294) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 312) 0)
        else
          (if r.val < 348 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 330) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 348) 0))
      else
        (if r.val < 404 then
          (if r.val < 385 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 367) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 385) 0)
        else
          (if r.val < 422 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 404) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 422) 0)))
    else
      (if r.val < 514 then
        (if r.val < 477 then
          (if r.val < 459 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 441) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 459) 0)
        else
          (if r.val < 495 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 477) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 495) 0))
      else
        (if r.val < 551 then
          (if r.val < 532 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 514) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 532) 0)
        else
          (if r.val < 569 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Array (Fin 1)).getD
              (r.val - 551) 0
          else
            (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
                  Array (Fin 1)).getD
              (r.val - 569) 0)))))

private def candidate22Natural28PackedStart (r : Fin 588) : ℕ :=
  (if r.val < 294 then
    (if r.val < 147 then
      (if r.val < 73 then
        (if r.val < 36 then
          (if r.val < 18 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 32, 32, 32, 34, 34, 34, 34, 34, 34, 34] :
                  Array (ℕ)).getD
              r.val 0
          else
            (#[34, 34, 36, 36, 54, 56, 56, 56, 56, 56, 56, 56, 56, 56, 58, 58, 58, 60] :
                  Array (ℕ)).getD
              (r.val - 18) 0)
        else
          (if r.val < 54 then
            (#[62, 62, 62, 62, 62, 62, 62, 221, 223, 223, 223, 225, 225, 225, 225, 225,
                    225, 225] :
                  Array (ℕ)).getD
              (r.val - 36) 0
          else
            (#[225, 225, 227, 227, 227, 229, 229, 229, 229, 229, 229, 229, 229, 229, 231,
                    231, 231, 263, 263] :
                  Array (ℕ)).getD
              (r.val - 54) 0))
      else
        (if r.val < 110 then
          (if r.val < 91 then
            (#[263, 263, 263, 263, 263, 263, 263, 265, 265, 265, 267, 267, 267, 267, 267,
                    267, 267, 267] :
                  Array (ℕ)).getD
              (r.val - 73) 0
          else
            (#[267, 275, 275, 275, 277, 277, 277, 277, 277, 277, 277, 277, 277, 279, 279,
                    279, 281, 281, 281] :
                  Array (ℕ)).getD
              (r.val - 91) 0)
        else
          (if r.val < 128 then
            (#[281, 281, 281, 281, 281, 281, 283, 283, 283, 285, 303, 303, 303, 303, 303,
                    303, 303, 303] :
                  Array (ℕ)).getD
              (r.val - 110) 0
          else
            (#[305, 305, 305, 307, 307, 307, 309, 309, 309, 309, 309, 309, 311, 311, 311,
                    313, 313, 313, 313] :
                  Array (ℕ)).getD
              (r.val - 128) 0)))
    else
      (if r.val < 220 then
        (if r.val < 183 then
          (if r.val < 165 then
            (#[313, 313, 313, 313, 313, 315, 315, 315, 346, 346, 346, 346, 346, 346, 346,
                    346, 346, 348] :
                  Array (ℕ)).getD
              (r.val - 147) 0
          else
            (#[348, 348, 350, 350, 350, 350, 350, 350, 350, 350, 350, 352, 352, 352, 354,
                    354, 354, 354] :
                  Array (ℕ)).getD
              (r.val - 165) 0)
        else
          (if r.val < 201 then
            (#[356, 356, 356, 356, 356, 358, 358, 366, 368, 368, 368, 368, 368, 368, 368,
                    368, 368, 370] :
                  Array (ℕ)).getD
              (r.val - 183) 0
          else
            (#[370, 370, 372, 372, 372, 372, 372, 372, 372, 372, 372, 374, 374, 374, 376,
                    376, 376, 394, 394] :
                  Array (ℕ)).getD
              (r.val - 201) 0))
      else
        (if r.val < 257 then
          (if r.val < 238 then
            (#[394, 394, 394, 394, 396, 396, 396, 398, 398, 398, 398, 398, 468, 468, 468,
                    468, 470, 470] :
                  Array (ℕ)).getD
              (r.val - 220) 0
          else
            (#[470, 478, 478, 478, 478, 478, 478, 478, 478, 478, 480, 480, 480, 482, 482,
                    482, 482, 482, 482] :
                  Array (ℕ)).getD
              (r.val - 238) 0)
        else
          (if r.val < 275 then
            (#[482, 482, 482, 490, 490, 490, 492, 492, 492, 492, 510, 510, 510, 510, 510,
                    512, 512, 512] :
                  Array (ℕ)).getD
              (r.val - 257) 0
          else
            (#[514, 514, 514, 514, 514, 514, 514, 514, 514, 516, 516, 516, 518, 526, 526,
                    526, 526, 526, 526] :
                  Array (ℕ)).getD
              (r.val - 275) 0))))
  else
    (if r.val < 441 then
      (if r.val < 367 then
        (if r.val < 330 then
          (if r.val < 312 then
            (#[526, 526, 528, 528, 528, 530, 530, 530, 530, 530, 530, 530, 530, 530, 532,
                    532, 532, 534] :
                  Array (ℕ)).getD
              (r.val - 294) 0
          else
            (#[534, 534, 534, 534, 552, 552, 552, 552, 554, 554, 554, 556, 556, 556, 556,
                    556, 556, 556] :
                  Array (ℕ)).getD
              (r.val - 312) 0)
        else
          (if r.val < 348 then
            (#[558, 558, 560, 560, 560, 562, 562, 562, 562, 562, 562, 562, 562, 562, 562,
                    562, 562, 564] :
                  Array (ℕ)).getD
              (r.val - 330) 0
          else
            (#[564, 564, 564, 564, 564, 564, 564, 564, 566, 566, 566, 568, 568, 568, 568,
                    568, 568, 568, 568] :
                  Array (ℕ)).getD
              (r.val - 348) 0))
      else
        (if r.val < 404 then
          (if r.val < 385 then
            (#[568, 570, 570, 570, 572, 572, 572, 572, 572, 572, 572, 572, 642, 644, 644,
                    644, 646, 646] :
                  Array (ℕ)).getD
              (r.val - 367) 0
          else
            (#[646, 654, 654, 654, 654, 654, 654, 656, 656, 656, 658, 658, 658, 658, 658,
                    658, 658, 658, 658] :
                  Array (ℕ)).getD
              (r.val - 385) 0)
        else
          (if r.val < 422 then
            (#[660, 660, 660, 668, 668, 668, 668, 668, 668, 668, 685, 685, 687, 687, 687,
                    689, 689, 689] :
                  Array (ℕ)).getD
              (r.val - 404) 0
          else
            (#[689, 689, 689, 689, 689, 689, 691, 691, 691, 693, 693, 693, 693, 701, 701,
                    701, 701, 701, 703] :
                  Array (ℕ)).getD
              (r.val - 422) 0)))
    else
      (if r.val < 514 then
        (if r.val < 477 then
          (if r.val < 459 then
            (#[703, 703, 705, 705, 705, 705, 705, 705, 705, 705, 705, 707, 707, 707, 709,
                    709, 709, 709] :
                  Array (ℕ)).getD
              (r.val - 441) 0
          else
            (#[709, 709, 709, 709, 726, 728, 728, 728, 730, 730, 730, 730, 730, 730, 730,
                    730, 730, 732] :
                  Array (ℕ)).getD
              (r.val - 459) 0)
        else
          (if r.val < 495 then
            (#[732, 732, 734, 734, 734, 734, 734, 892, 892, 892, 892, 894, 894, 894, 894,
                    894, 894, 894] :
                  Array (ℕ)).getD
              (r.val - 477) 0
          else
            (#[894, 894, 894, 894, 894, 896, 896, 896, 898, 898, 898, 898, 898, 898, 898,
                    898, 898, 929, 929] :
                  Array (ℕ)).getD
              (r.val - 495) 0))
      else
        (if r.val < 551 then
          (if r.val < 532 then
            (#[929, 931, 931, 931, 931, 931, 931, 931, 931, 931, 933, 933, 935, 937, 937,
                    937, 937, 937] :
                  Array (ℕ)).getD
              (r.val - 514) 0
          else
            (#[937, 937, 937, 937, 939, 939, 939, 941, 941, 941, 941, 941, 941, 941, 941,
                    941, 943, 943, 943] :
                  Array (ℕ)).getD
              (r.val - 532) 0)
        else
          (if r.val < 569 then
            (#[945, 945, 945, 945, 945, 945, 945, 945, 945, 947, 947, 947, 948, 948, 948,
                    948, 948, 948] :
                  Array (ℕ)).getD
              (r.val - 551) 0
          else
            (#[948, 948, 948, 949, 949, 949, 950, 950, 950, 950, 950, 950, 950, 957, 957,
                    958, 958, 958, 959] :
                  Array (ℕ)).getD
              (r.val - 569) 0)))))

private theorem candidate22Natural28PackedChecks :
    ∀ j,
      (candidate22Natural28PackedBatches j).check candidate22Natural28PackedCoeff
          candidate22Natural28PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate22Natural28PackedB000_checked

private def candidate22Natural28PackedRow (r : Fin 588) : Prop :=
  BitPlane.rangeCheck 1 588 (candidate22Natural28PackedTail.cost r) r.val
        (candidate22Natural28PackedStart r)
        (candidate22Natural28PackedBatches (candidate22Natural28PackedWhich r)).edges
        (candidate22Natural28PackedBatches (candidate22Natural28PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 588)

private instance (r : Fin 588) : Decidable (candidate22Natural28PackedRow r) := by
  unfold candidate22Natural28PackedRow; infer_instance

private theorem candidate22Natural28PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 588, candidate22Natural28PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural28PackedRows001 :
    ∀ t : Fin 128,
      ∀ h : 128 + t.val < 588, candidate22Natural28PackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural28PackedRows002 :
    ∀ t : Fin 128,
      ∀ h : 256 + t.val < 588, candidate22Natural28PackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural28PackedRows003 :
    ∀ t : Fin 128,
      ∀ h : 384 + t.val < 588, candidate22Natural28PackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural28PackedRows004 :
    ∀ t : Fin 128,
      ∀ h : 512 + t.val < 588, candidate22Natural28PackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural28PackedCover (r : Fin 588) :
    candidate22Natural28PackedRow r :=
  by
  let b : Fin 5 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 5,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 588,
          candidate22Natural28PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate22Natural28PackedRows000
    · exact candidate22Natural28PackedRows001
    · exact candidate22Natural28PackedRows002
    · exact candidate22Natural28PackedRows003
    · exact candidate22Natural28PackedRows004
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate22Natural28Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate22Natural28Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate22Natural28PackedTail.universal_of_bitplane_sf_rows_comp
      candidate22Natural28PackedCoeff (by decide +kernel)
      candidate22Natural28PackedBatches candidate22Natural28PackedStep (by decide)
      candidate22Natural28PackedChecks candidate22Natural28PackedWhich
      candidate22Natural28PackedStart candidate22Natural28PackedCover _ hc f hf
  have noEx : ∀ j, (candidate22Natural28PackedBatches j).exceptions = [] := by
    decide +kernel
  intro j e he
  rw [noEx j] at he
  contradiction

end Freely290
