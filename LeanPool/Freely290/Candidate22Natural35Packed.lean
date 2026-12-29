/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate22Natural35Core
public import LeanPool.Freely290.BitPlaneSquarefreeRows

/-! # Candidate 22 natural 35 packed

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private def candidate22Natural35PackedTail :=
  candidate22Natural35Tail.toPeriodicShiftTail

private def candidate22Natural35PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 7, 0, -2, -1, -2, -3, 2⟩

private def candidate22Natural35PackedStep : List Bool :=
  [false, false, true, true, false, false, true, false, false, true]

/-- Chunk 0 of the table `candidate22Natural35PackedB000`. -/
private def candidate22Natural35PackedB000Chunk0 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
      0xe9556cd,
      0x833fb998f320ccd1a107e3707779a2e8e3171d54930e2d6f5dc01ef1f404478f,
      0x330c4f6c841a46d9765298ca90cee267bd5994e99fbec0da364f39489b85c480,
      0xfede0a9f34100c8a9399800000019c6a5bf230ccfc4aa4d3ccefb3194179bffe
    ],
          freelyPackedNat%[
              0xe6cc2cf,
              0x4e56334e8dc52a209d4a8d299a55de3430cc4aefa094def74cdac443cc8153de,
              0xa49968d43945cd4d865946f440a5d712f5932bea83844d1ba5933164ec5ad613,
              0xc3893390f7fcb2402d825541551009334a06b64e3a7ffbd4e033987fed54b8dc
            ],
          freelyPackedNat%[
              0x79b44d2,
              0x1cd17bb6143c9f6563ce87d6c01b8648aa412be8c255d47fd63737d4bc0053f0,
              0x1ca407c09fd60d0cdee65a30ba84b3161c8e0cec1ccfe2d177161af1f4a0f603,
              0x55105b7ec3c51a43c03005001910016c596039cce73828a272edee27c1542548
            ],
          freelyPackedNat%[
              0x60d81a1,
              0xba2b5657182ca520a943e1cf3b351a283cb1292446b161da2a7356ce29c159d2,
              0x9e2c5d0387170912c5eca3712010e31a3c341f7b9fbba58197e14d6ad51031b5,
              0x7f48c6ef15402c7c5411544144000e1eff968143995be50008b122337801b8dc
            ],
          freelyPackedNat%[
              0x9b266f0,
              0xe2ee984fe1c84986dbb3919ff7d200fd0f8597a46851da9d87b97175c8805f2f,
              0x6ae16abcfbe03de2fce743d1cc403d92eb09ea3533c92a9aa4622704c03ca286,
              0x6b8f73ebedc188c1e801122a2801550d5ce8a8682ab1d3a2aa3988bc7e44afea
            ],
          freelyPackedNat%[
              0x1400004,
              0x6c03e00121f2039b00318d9fb991c0c886ad5c872281ffa14fc000c7f1401c00,
              0x00016a3320212e7c26680451f0010712e3d14380048f80c003800f7f003e0007,
              0x827fa58007e4b60144001580999000165b00019037c65bf8003e00007f808d80
            ],
          freelyPackedNat%[
              0xfa,
              0x00000006de000002211385e7b7a6c436314620ac2450f72cb000052800000000,
              0x0003381820210af6d90007ae00000712eae680000360000008000b5bfdc00008,
              0x0040018007cfbebe0000526b60000008a00000003ffda4000000003d80010000
            ],
          freelyPackedNat%[
              0xb211399ffa2cde4fffeebdf53d92e00000000000000000000,
              0x000247e6dade800000000000000378ed00000000000000000000000000000000,
              0x02bffc7ff8000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x274cecc62000000000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x22000,
            0x0000000000000000000000000000000000000000000000240000000000000840,
            0x0000000000000000000000000000000000010000000000000000000000024000
          ],
          freelyPackedNat%[
              0x800,
              0x0000000000000000000000000000000000000000000000000000000002282000,
              0x0000000000000000000000000100000000000000400000000000800000000000,
              0x0000000000000000004000140044200000000000000000000100000000000000
            ],
          freelyPackedNat%[
              0x10000000,
              0x000000000000000000000000000000000000000000000000000000000000a000,
              0x0000000000000000000000000000000000000000000000240000000000000040,
              0x000000000000000000002810022a008000004000000000000000000000000000
            ],
          freelyPackedNat%[
              0x2000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000400040044000000000000000000000000000000004000
            ],
          freelyPackedNat%[
              0x2100000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ],
          0x100000000000000000000000000000000000000000]⟩

/-- Chunk 1 of the table `candidate22Natural35PackedB000`. -/
private def candidate22Natural35PackedB000Chunk1 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x28004a5,
          0xe800200080000212a12600038408000206142a808020801505218083000008c1,
          0x000129264b40480a5513812900000c210d229480033844010012088424054000,
          0x4200608300a1b0000000000000000401c1000054020404820020002025000000
        ],
          freelyPackedNat%[
              0x2000020,
              0xa400080480800022896200020050822224cc280680a4024544b10443800000c0,
              0x0001380409606848041105190000083148609400038048000000004724004004,
              0x42004190b4010040010000000000000091000010200010d00032a02027000000
            ],
          freelyPackedNat%[
              0x2800030,
              0x30004000802001248124020180c08200e000a4045820800d242184c1000004c1,
              0x000100060828680a10130139080006300102c08005180c00080000c005904000,
              0x00202013200030c00000000000000000d0000010200410510026200021000000
            ],
          freelyPackedNat%[
              0x800000,
              0xc0000000100801262066000300088202a41c0084900000418200800000000080,
              0x000130244348480241018111080000014040c40006a808000012004125810006,
              0x4200409038212040000000000000000141000040220014420002202004000000
            ],
          freelyPackedNat%[
              0x800005,
              0x400000048080021481200201c0800202c480a482d020000c6520008100000000,
              0x000011064400600200020098000000000e60108004380000000008c000030000,
              0x0000411094a1b0400100000000000001d0000040200400d00004000020000008
            ],
          freelyPackedNat%[
              0x2000005,
              0x900000000000000603660000441000024484280098888001400004c200000000,
              0x000138044d080000041000000000083048225400049240000000080020000000,
              0x02004010048100c0000000000000000100000000000010000000000000000000
            ],
          freelyPackedNat%[
              0x1220102000000000000c20ca284008000500000000000000000,
              0x0001390005216008000000000000060005100000000000000000008400000000,
              0x0020018000200000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x100202000004458020000100000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x1c37fb08,
            0x01fd97f90217fc080408a1300122584010201130020014a0184679346bffe33c,
            0xfffc84c8309281950ae87a06f7ff81c23088214ff80023fef2adf7205a083ff9,
            0x2c590208000c010f407ffffffffff9fe2adfffa3c5030820ffc01fd598fdfff6
          ],
          freelyPackedNat%[
              0x111ce10a,
              0x00f815aa0f47140014082c181b255c541000517922105882100e693c24dec036,
              0x02e2c409009214b008a462044045b10630802b48300402f6778126109220b328,
              0xa5d11008435c020a2cdd47b456054ad20a2fde011c79eb04dac117c850aea304
            ],
          freelyPackedNat%[
              0x143c8100,
              0x029e81b14c11b8084401cc0c0b0744080100107823414920004e4a3015ff8220,
              0xe0980649b094918408e8104082a801c2300928544800128a2749a13080400811,
              0x281b0424021a421906402902812142320a4b4ba8c891822805800a1280807820
            ],
          freelyPackedNat%[
              0x1d0fa340,
              0x029b82e201555c091489842c1a0364580020115920120d200840190c07faa220,
              0x1f9c8288901012b120c40844811660c480840b478004b3fec12470288a6086c1,
              0x019d0640411a092e72f6fd9ca81bf11004aa23a00840a104a081021a400110c2
            ],
          freelyPackedNat%[
              0x601842,
              0x010105116100a0804088e8ec1106404100021100014331001004011401250308,
              0x8002064120901794a20c100002a8d10a108121604000b07c0248850842280820,
              0x80d18e0c0014400e82002a20d604005602c001a21ce9690c0000000ad010b304
            ],
          freelyPackedNat%[
              0x4000008,
              0x0000000120000049401895e80821199518000128070024000800001002000000,
              0x0000401990008280228000400000c1408005280000040000040002101a000000,
              0x0056826401440831b800026397e00016040002001d384a00000000020000de30
            ],
          freelyPackedNat%[
              0xc014110068020504c908204078265108820000020000000000,
              0x000004d920001501000000000002800010080000000000000000042000000000,
              0x00c01a00021a410000006d940000000000000000000200000000000000000000
            ],
          freelyPackedNat%[
              0x8910001c101922390001000000000000000000000000000000,
              0x0000800000000000000000000000000000000000000000000000000000000000,
              0x0100000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 2 of the table `candidate22Natural35PackedB000`. -/
private def candidate22Natural35PackedB000Chunk2 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x20000000000000000000000000000,
          0x0000000000008000000000000000000000000000000000000000010000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
          freelyPackedNat%[
              0x20000000000000000000000000000,
              0x0000000000008000000000000000000040000000000000000000010000000000,
              0x0000000000000002000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x20000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x6b804ad,
            0xe901b0067de801e55ad15ecc7ad5a7bde9c9c44f7ddf6b4ae29981b768000bc2,
            0x0001adee7bd2499f5ffb832ff4038de33daab5c804c798010d430ea47e0d4009,
            0x61a69d74ff524ef0bf8000000000041febd003f478f8f35d001fd035bde20000
          ],
          freelyPackedNat%[
              0x18413812,
              0x06a745090204b690a422e022010f4800043412b88230108515040c48936c248a,
              0xd2681000008c3460908068f40884021680474e034a1024aa52a8901b05d28a54,
              0x88604b09102b8105000d4a1dcc8cf1a206a2100a230104e0958009821015555c
            ],
          freelyPackedNat%[
              0x10000,
              0x00a0024000002802000401408400000200000000000000100002400000028030,
              0x0012001000000002000068000010100000000014000000542004000080200960,
              0x0010008000041000424c3132333210c000034c0000020000020000800000caa2
            ],
          freelyPackedNat%[
              0x10000000,
              0x0000040000000000000000000000000000000000000000000000000002002000,
              0x2108000000000000000000000100000000000000400000740000000000000000,
              0x0000000000000000005444c5c0c4000000000000800000000000000000005514
            ],
          freelyPackedNat%[
              0x2900000,
              0x0000000000000000000000000000000000000000000000200000000000000000,
              0x000000000000000000000ec80c48000000000000000000000000000000010040
            ],
          0x100000000000000000000000000000000000006000]⟩

private def candidate22Natural35PackedB000 : BitPlane.InitialBatch :=
  ⟨⟨candidate22Natural35PackedB000Chunk0, candidate22Natural35PackedB000Chunk1,
    candidate22Natural35PackedB000Chunk2,
      ⟨[],
        [freelyPackedNat%[
            0x7f804ff,
            0xff03f807fffc03fffffffffffffffffffffffffffffffffffff987fffc001fc3,
            0x0003ffffffffffffffff87fffc03fffffffffff807fffc010ff30fffffffc00f,
            0xf3ffffffffffffffff8000000000061ffff003fc7fffffff003ff03fffe20009
          ]]⟩⟩,
    [freelyPackedNat%[
        0xff556ff,
        0xff3ff9980000cc000000000000000000000000000000000000019ffffc067fcc,
        0x330fffffffffffffffff9ffffccffffffffffff9980000ff300f3fffffffcccf,
        0xfc000000000000000019800000019e7ffff333fcc0000000ccc0333ffff9ffff
      ],
      freelyPackedNat%[
          0x180ffbff,
          0xfffffffffffffffffffffffffffffffffffffffffffffffffffff80003ffe03f,
          0xfffc00000000000000007ffffffffffffffffffffffffffffffff00000003ff0,
          0x0ffffffffffffffffffffffffffff9ffffffffffffffffffffffffc0001fffff
        ],
      freelyPackedNat%[
          0xd599c55,
          0x5565534d5555a5555555555555555555555555555555555555534d5556ad2a9a,
          0x969955555555555555554aaaa9a6aaaaaaaaaaab4aaaa9aa95599aaaaaaa9a55,
          0x5aaaaaaaaaaaaaaaaacb55555554b335555696aa55555555a5aaa96aaab55555
        ],
      freelyPackedNat%[
          0x14cd2e33,
          0x332336dccccc9333333333333333333333333333333333333336dcccce6499b5,
          0xb274ccccccccccccccccde66649199999999999ede6664664334b66666664933,
          0x3666666666666666665933333332696cccc24e66cccccccc93666b199992cccc
        ],
      freelyPackedNat%[
          0x16e30a5,
          0xa579a2f1696a165a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5d0e96974f4d15,
          0xe86969696969696969690cb4b5e92d2d2d2d2d2af34b4ab455aa1b4b4b4b5e9a,
          0x54b4b4b4b4b4b4b4b4f45a5a5a5ad4369697a4b79696969616b4816d2d3c9696
        ],
      freelyPackedNat%[
          0x18fc0c6,
          0x397e3d018e70179c639c639c639c639c639c639c639c639c639ff0e718700e15,
          0xff82718e718e718e718e0f38c5fdce31ce31ce35038c7038563fec738c73a013,
          0x94c738c738c738c738ffe39c639d0038e717fb382718e71817f8fe8e31c0e718
        ],
      freelyPackedNat%[
          0x1b5000ad,
          0x6bd56aab5ad5414ad6b5294ad6b5294ad6b5294ad6b5294ad6b555ad4ad55abf,
          0x5556d4a52b5ad4a52b5aa56a50ab5a94a56b5a9556a52a6af2955ad6a5295549,
          0x425295ad6a5295ad6a55294ad6b5556a52bd56956d4a52b54295aaa56b55ad4a
        ],
      freelyPackedNat%[
          0x2600036,
          0x4d564aad9365559364d9b26c9b264d9364d9b26c9b264d9364dff9366c9fecea,
          0xaaab66c9b26c99364d93564c9a026cd9364d932004c9b04c54d55364c9b2555d,
          0x949b26c9b364d9364cffb26c9b27ffcc9b2aa8dab66c9b26a81900364d81366c
        ],
      freelyPackedNat%[
          0x3800038,
          0x71578aa9e38555e3871e3c70e3c78e1c78e1c38f1c3871e3871ff9c78f1ff0ff,
          0xfffc78f1c38f1e3871e3ff8f1ffc70e1c78e1c3fff0e3f8fa8eaac78f1c3aaa1,
          0xe8e3c70e3c78e1c78f00438f1c380010e3c000e0078f1c38001e00078e003870
        ],
      freelyPackedNat%[
          0x195fff6a,
          0xd402a004a9500356ad4a952a56ad5ab52a54a95ab56ad4a952b554ad5ab555aa,
          0xaaa92a54a95ab56ad4a952a54aaad5ab52a54a9552a56a5aa5aaaad5ab56aaa4,
          0xa9a952a56ad5ab52a55556a54a95554a56aaa9aaad5ab56aaa8aaa92a554952a
        ],
      freelyPackedNat%[
          0x26000b3,
          0x66ab3556cd9aa99b366cd9b364c993264c99326cd9b366cd9b2006c993201900,
          0x0001b366cd93264c993204c99000993264c9932004c9b06c06c00366cd9b0006,
          0xc13264c9b366cd9b36001b366cd8001364c001300993264c00130024c981264c
        ],
      freelyPackedNat%[
          0x380003c,
          0x7803c000f1e0021c3870e1c3870e1c3870e1c38f1e3c78f1e3c000f1e3c01e00,
          0x00023c78f1e3c78f1e3c00f1e0031e3c78f1e3c000f1c070070003870e1c0007,
          0x023c78f1c3870e1c38001c3870e00003870001c00e1c3870001c00070e003870
        ],
      freelyPackedNat%[
          0x400003f,
          0x80000000fe0003e03f80fe03f80fe03f80fe03f01fc07f01fc0000fe00000000,
          0x0003c07f01fc07f01fc000fe00001fc07f01fc0000fe0080080003f80fe00008,
          0x03c07f01fc07f01fc0001fc07f000003f80002000fe03f8000200007f0003f80
        ],
      freelyPackedNat%[
          0xc0,
          0x00000007000000003fff0003fff0003fff0003ffe0007ffe0000070000000000,
          0x0000007ffe0007ffe00007000003e0007ffe000007000000000003fff0000000,
          0x00007ffe0007ffe000001fff8000001c000000000fffc000000000380001c000
        ],
      freelyPackedNat%[
          0x3ffc0000003ffffffc0000003ffffff80000000000000000000,
          0x0000007ffffff800000000000003ffff800000000000000000000c0000000000,
          0x00007ffffff80000000060000000000000000000300000000000000000000000
        ],
      freelyPackedNat%[
          0x3fffffffffffffc00000000000000000000000000,
          0x0003ff8000000000000000000000000000000000000000000000000000000000,
          0x03ff800000000000000000000000000000000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x3fffffffffc0000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x3f0007f,
        0xff55faabfffd55fffffffffffffffffffffffffffffffffffffaabfffdfaafd5,
        0x5555ffffffffffffffffabfffd55fffffffffffaabfffd7f57f557ffffffd557,
        0xf5ffffffffffffffffaabffffffeaaaffff555fd5fffffff555fd55fffeaffff
      ],
    []⟩

private theorem candidate22Natural35PackedB000_checked :
    candidate22Natural35PackedB000.check candidate22Natural35PackedCoeff
        candidate22Natural35PackedStep =
      true :=
  by decide +kernel

private def candidate22Natural35PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate22Natural35PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate22Natural35PackedWhich (r : Fin 588) : Fin 1 :=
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

private def candidate22Natural35PackedStart (r : Fin 588) : ℕ :=
  (if r.val < 294 then
    (if r.val < 147 then
      (if r.val < 73 then
        (if r.val < 36 then
          (if r.val < 18 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 17, 17, 17, 19, 19, 19, 19, 19, 19, 19] :
                  Array (ℕ)).getD
              r.val 0
          else
            (#[19, 19, 21, 21, 38, 40, 40, 40, 40, 40, 40, 40, 40, 40, 42, 42, 42, 44] :
                  Array (ℕ)).getD
              (r.val - 18) 0)
        else
          (if r.val < 54 then
            (#[46, 46, 46, 46, 46, 46, 46, 54, 56, 56, 56, 58, 58, 58, 58, 58, 58, 58] :
                  Array (ℕ)).getD
              (r.val - 36) 0
          else
            (#[58, 58, 60, 60, 60, 62, 62, 62, 62, 62, 62, 62, 62, 62, 64, 64, 64, 94,
                    94] :
                  Array (ℕ)).getD
              (r.val - 54) 0))
      else
        (if r.val < 110 then
          (if r.val < 91 then
            (#[94, 94, 94, 94, 94, 94, 94, 96, 96, 96, 98, 98, 98, 98, 98, 98, 98, 98] :
                  Array (ℕ)).getD
              (r.val - 73) 0
          else
            (#[98, 106, 106, 106, 108, 108, 108, 108, 108, 108, 108, 108, 108, 110, 110,
                    110, 112, 112, 112] :
                  Array (ℕ)).getD
              (r.val - 91) 0)
        else
          (if r.val < 128 then
            (#[112, 112, 112, 112, 112, 112, 114, 114, 114, 116, 133, 133, 133, 133, 133,
                    133, 133, 133] :
                  Array (ℕ)).getD
              (r.val - 110) 0
          else
            (#[135, 135, 135, 137, 137, 137, 139, 139, 139, 139, 139, 139, 141, 141, 141,
                    143, 143, 143, 143] :
                  Array (ℕ)).getD
              (r.val - 128) 0)))
    else
      (if r.val < 220 then
        (if r.val < 183 then
          (if r.val < 165 then
            (#[143, 143, 143, 143, 143, 145, 145, 145, 175, 175, 175, 175, 175, 175, 175,
                    175, 175, 177] :
                  Array (ℕ)).getD
              (r.val - 147) 0
          else
            (#[177, 177, 179, 179, 179, 179, 179, 179, 179, 179, 179, 181, 181, 181, 183,
                    183, 183, 183] :
                  Array (ℕ)).getD
              (r.val - 165) 0)
        else
          (if r.val < 201 then
            (#[250, 250, 250, 250, 250, 252, 252, 260, 262, 262, 262, 262, 262, 262, 262,
                    262, 262, 264] :
                  Array (ℕ)).getD
              (r.val - 183) 0
          else
            (#[264, 264, 266, 266, 266, 266, 266, 266, 266, 266, 266, 268, 268, 268, 270,
                    270, 270, 300, 300] :
                  Array (ℕ)).getD
              (r.val - 201) 0))
      else
        (if r.val < 257 then
          (if r.val < 238 then
            (#[300, 300, 300, 300, 302, 302, 302, 304, 304, 304, 304, 304, 306, 306, 306,
                    306, 308, 308] :
                  Array (ℕ)).getD
              (r.val - 220) 0
          else
            (#[308, 316, 316, 316, 316, 316, 316, 316, 316, 316, 318, 318, 318, 320, 320,
                    320, 320, 320, 320] :
                  Array (ℕ)).getD
              (r.val - 238) 0)
        else
          (if r.val < 275 then
            (#[320, 320, 320, 328, 328, 328, 330, 330, 330, 330, 347, 347, 347, 347, 347,
                    349, 349, 349] :
                  Array (ℕ)).getD
              (r.val - 257) 0
          else
            (#[351, 351, 351, 351, 351, 351, 351, 351, 351, 353, 353, 353, 355, 402, 402,
                    402, 402, 402, 402] :
                  Array (ℕ)).getD
              (r.val - 275) 0))))
  else
    (if r.val < 441 then
      (if r.val < 367 then
        (if r.val < 330 then
          (if r.val < 312 then
            (#[402, 402, 404, 404, 404, 406, 406, 406, 406, 406, 406, 406, 406, 406, 408,
                    408, 408, 410] :
                  Array (ℕ)).getD
              (r.val - 294) 0
          else
            (#[410, 410, 410, 410, 427, 427, 427, 427, 429, 429, 429, 431, 431, 431, 431,
                    431, 431, 431] :
                  Array (ℕ)).getD
              (r.val - 312) 0)
        else
          (if r.val < 348 then
            (#[498, 498, 500, 500, 500, 502, 502, 502, 502, 502, 502, 502, 502, 502, 502,
                    502, 502, 504] :
                  Array (ℕ)).getD
              (r.val - 330) 0
          else
            (#[504, 504, 504, 504, 504, 504, 504, 504, 506, 506, 506, 508, 508, 508, 508,
                    508, 508, 508, 508] :
                  Array (ℕ)).getD
              (r.val - 348) 0))
      else
        (if r.val < 404 then
          (if r.val < 385 then
            (#[508, 510, 510, 510, 512, 512, 512, 512, 512, 512, 512, 512, 514, 516, 516,
                    516, 518, 518] :
                  Array (ℕ)).getD
              (r.val - 367) 0
          else
            (#[518, 525, 525, 525, 525, 525, 525, 527, 527, 527, 529, 529, 529, 529, 529,
                    529, 529, 529, 529] :
                  Array (ℕ)).getD
              (r.val - 385) 0)
        else
          (if r.val < 422 then
            (#[531, 531, 531, 538, 538, 538, 538, 538, 538, 538, 555, 555, 557, 557, 557,
                    559, 559, 559] :
                  Array (ℕ)).getD
              (r.val - 404) 0
          else
            (#[559, 559, 559, 559, 559, 559, 561, 561, 561, 563, 563, 563, 563, 714, 714,
                    714, 714, 714, 716] :
                  Array (ℕ)).getD
              (r.val - 422) 0)))
    else
      (if r.val < 514 then
        (if r.val < 477 then
          (if r.val < 459 then
            (#[716, 716, 718, 718, 718, 718, 718, 718, 718, 718, 718, 720, 720, 720, 722,
                    722, 722, 722] :
                  Array (ℕ)).getD
              (r.val - 441) 0
          else
            (#[722, 722, 722, 722, 739, 741, 741, 741, 743, 743, 743, 743, 743, 743, 743,
                    743, 743, 745] :
                  Array (ℕ)).getD
              (r.val - 459) 0)
        else
          (if r.val < 495 then
            (#[745, 745, 747, 747, 747, 747, 747, 754, 754, 754, 754, 756, 756, 756, 756,
                    756, 756, 756] :
                  Array (ℕ)).getD
              (r.val - 477) 0
          else
            (#[756, 756, 756, 756, 756, 758, 758, 758, 760, 760, 760, 760, 760, 760, 760,
                    760, 760, 776, 776] :
                  Array (ℕ)).getD
              (r.val - 495) 0))
      else
        (if r.val < 551 then
          (if r.val < 532 then
            (#[776, 777, 777, 777, 777, 777, 777, 777, 777, 777, 778, 778, 779, 780, 780,
                    780, 780, 780] :
                  Array (ℕ)).getD
              (r.val - 514) 0
          else
            (#[780, 780, 780, 780, 781, 781, 781, 782, 782, 782, 782, 782, 782, 782, 782,
                    782, 783, 783, 783] :
                  Array (ℕ)).getD
              (r.val - 532) 0)
        else
          (if r.val < 569 then
            (#[784, 784, 784, 784, 784, 784, 784, 784, 784, 785, 785, 785, 786, 786, 786,
                    786, 786, 786] :
                  Array (ℕ)).getD
              (r.val - 551) 0
          else
            (#[786, 786, 786, 787, 787, 787, 788, 788, 788, 788, 788, 788, 788, 795, 795,
                    796, 796, 796, 797] :
                  Array (ℕ)).getD
              (r.val - 569) 0)))))

private theorem candidate22Natural35PackedChecks :
    ∀ j,
      (candidate22Natural35PackedBatches j).check candidate22Natural35PackedCoeff
          candidate22Natural35PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate22Natural35PackedB000_checked

private def candidate22Natural35PackedRow (r : Fin 588) : Prop :=
  BitPlane.rangeCheck 1 588 (candidate22Natural35PackedTail.cost r) r.val
        (candidate22Natural35PackedStart r)
        (candidate22Natural35PackedBatches (candidate22Natural35PackedWhich r)).edges
        (candidate22Natural35PackedBatches (candidate22Natural35PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 588)

private instance (r : Fin 588) : Decidable (candidate22Natural35PackedRow r) := by
  unfold candidate22Natural35PackedRow; infer_instance

private theorem candidate22Natural35PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 588, candidate22Natural35PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural35PackedRows001 :
    ∀ t : Fin 128,
      ∀ h : 128 + t.val < 588, candidate22Natural35PackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural35PackedRows002 :
    ∀ t : Fin 128,
      ∀ h : 256 + t.val < 588, candidate22Natural35PackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural35PackedRows003 :
    ∀ t : Fin 128,
      ∀ h : 384 + t.val < 588, candidate22Natural35PackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural35PackedRows004 :
    ∀ t : Fin 128,
      ∀ h : 512 + t.val < 588, candidate22Natural35PackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural35PackedCover (r : Fin 588) :
    candidate22Natural35PackedRow r :=
  by
  let b : Fin 5 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 5,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 588,
          candidate22Natural35PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate22Natural35PackedRows000
    · exact candidate22Natural35PackedRows001
    · exact candidate22Natural35PackedRows002
    · exact candidate22Natural35PackedRows003
    · exact candidate22Natural35PackedRows004
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate22Natural35Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate22Natural35Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate22Natural35PackedTail.universal_of_bitplane_sf_rows_comp
      candidate22Natural35PackedCoeff (by decide +kernel)
      candidate22Natural35PackedBatches candidate22Natural35PackedStep (by decide)
      candidate22Natural35PackedChecks candidate22Natural35PackedWhich
      candidate22Natural35PackedStart candidate22Natural35PackedCover _ hc f hf
  have noEx : ∀ j, (candidate22Natural35PackedBatches j).exceptions = [] := by
    decide +kernel
  intro j e he
  rw [noEx j] at he
  contradiction

end Freely290
