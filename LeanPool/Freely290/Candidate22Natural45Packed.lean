/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate22Natural45Core
public import LeanPool.Freely290.BitPlaneSquarefreeRows

/-! # Candidate 22 natural 45 packed

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private def candidate22Natural45PackedTail :=
  candidate22Natural45Tail.toPeriodicShiftTail

private def candidate22Natural45PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 7, 0, -2, -1, -2, -1, 1⟩

private def candidate22Natural45PackedStep : List Bool :=
  [false, false, true, true, false, false, true, false, false, true]

/-- Chunk 0 of the table `candidate22Natural45PackedB000`. -/
private def candidate22Natural45PackedB000Chunk0 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
      0x6dce6663b5ea0ec3938950f6cc3c081ca792b42ff61,
      0x78f9733b1e1933c399db9dc8022141e035fe82b9ee49024f82330f3a5ed53368,
      0x99ab39b9db3bee1dfc8f02611212f86600000000330c728fc60c0e4768e7c807,
      0x0e38f55ddb2172a4a26c06f6960e01f62cadf442afdd84c1040e174ebb8dbff6
    ],
          freelyPackedNat%[
              0x137db0f470851572eccd2aab143de74b88aa3b2d6877,
              0x6a4cf6932d694a0ea450207440ab5b8ae1b1eb9f8400dcba34a49b849340291c,
              0x286938a31ba0881ecb6e57c5584006082aa82aa201a7dfb6aa4ebb1058c74cde,
              0x9ea41ab90b51ca8712a205b8b79b0dcbb3aac172c0e57032092177435920b8d4
            ],
          freelyPackedNat%[
              0x12b8e657c936bd47f5d5bd1f66da94bc3a6fb369792,
              0xa850c769d72727b1fb4d336a002896659a3b3d78b2917d00a91ca5b69f47a1fc,
              0x4186106dd07ff388892d41ead813a8c110a0032200afe07ec48d4cc394d85a1d,
              0x13e268d2c80af8834fa902cd44c9cfc09e9f264a72e036b6a97c2a74d32c2540
            ],
          freelyPackedNat%[
              0xf566d56345154f467e057897d89d8e9857db2935e5,
              0x24668ca8c64b2975b503120ee0ae125e8bb49c273c38285c669e2d4037fb0441,
              0xb98f27bb8190c9a523a759edc6d8fa442a88288001c06b262e425f3ef067dcdc,
              0xa1345da74c748bc7cdf74fa0fe69905de742fa883096ef65d00d167df201b8d4
            ],
          freelyPackedNat%[
              0x717cd7d421f781538ab07806ae4e9fbc1d94b5400f8,
              0x4b033090e070126b171ff314402b9d929148103dc97d8454026ae282a2d2107d,
              0x534c83349aa751161c75b5b68a145005724545002a20e43ab4c9758412b8ff3a,
              0x05b69f6e84a4917416114739fcab9db15774809e59ba1d879961804b3a24afe2
            ],
          freelyPackedNat%[
              0x1168000046a57868822c1fb403e8030be401f68445df,
              0x9c858003907c807c007137c2a0096022fb5ddf91101f37f4f0000001012c0072,
              0x003047c1c003a00635e805d8001a000132b013320003817d0000780010fe083e,
              0xc8000f5feb1b600b47b88b7993b401037fd57dc8ddf0640762003841404c8d88
            ],
          freelyPackedNat%[
              0x66728001168a0efefc000ef400056214effe,
              0x127800022d800080006ec8000000005924212001107ffa0a0000000738000080,
              0x0077b80000080006375de200002000007a4d6c0000037e800000000006fef7c0,
              0x000010a20408201f24890fdbcfdfbe4c1080a2d8d0ffc3f80000252000090000
            ],
          freelyPackedNat%[
              0x28cdfbece95060000000000000028deb0000,
              0x0000000000000000000000000000006b9fde4fecc68000000000000000000000,
              0x0000000000000001c000000000000000000000000000000000000000e9000000,
              0x000010030ec8203365bb8f7f7f7fdfefe7565526220000000000000000000000
            ],
          0xf58e117dfc0984430000000000000000000000000000000000000000000],
        [freelyPackedNat%[
            0x110000000000000000000000000000000000000,
            0x0000000024000000000000002100000000000000000000000110000000000000,
            0x0000000000000000000000000000000000000000000000000000000000124000
          ],
          freelyPackedNat%[
              0x800000000000000000000000000000000000,
              0x0000000400000000000000011410000000000000000000000000000000004000,
              0x0400000000000040000000000000010080028008840000000000000000000000,
              0x0001000000000000000000000000000000000001000000000080008004000000
            ],
          freelyPackedNat%[
              0x8000000000000000000000000000000000000000000,
              0x0000000000000000000000000050000000000000000000000000000000000000,
              0x0000000024000000000000000100000005020045401000000030000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x10000000000000000000000000000000000000000,
              0x0400000000000000000000000000001080008008800000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ],
          freelyPackedNat%[
              0x10800000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000024000
            ],
          freelyPackedNat%[
              0x20000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 1 of the table `candidate22Natural45PackedB000`. -/
private def candidate22Natural45PackedB000Chunk1 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x6198f006d0000000000000003811c72fe97784ccbdd00000000000000,
          0x007652f0000b58000000000000000400000000000000000000000000c0053dc3,
          0xf0001fee94975d2c1ae6327c5c0660d936f71924232868e52c00000000000000
        ],
          freelyPackedNat%[
              0x104000014d9140d801c0c2154a60260080163246825,
              0xa2048002188f00200016258000030000010030481218008ac8000000020c0002,
              0x003610e000081800828101100010000000000000000000028000000000013500,
              0xf00005600493002808842074580060c924150804030028040000200400000000
            ],
          freelyPackedNat%[
              0x600005039005dc01c483f548700844400222044b1,
              0xa1f8c002198d00440810ec00000238030100000a86204480c900000802050040,
              0x006450d00009400280c040000000000000000000008210200000000080043442,
              0x20000742040350040a0400101000408914800024010800002000009418000000
            ],
          freelyPackedNat%[
              0x1040000407c125460841e0401210280480121608000,
              0x01004004090000000836018000082003010802be824844805d00000a02280042,
              0x007000e000001000008548500010800000000000008200008000000000051102,
              0x20001b861097582c0ac010100000400910c3002400280040000025c400000000
            ],
          freelyPackedNat%[
              0x100000050b90218c09c122e5086006008056000ac28,
              0x03804000180200400034888000094002811c72a806184ccb5c00000000200000,
              0x00004200000240020004494000008400000000000000000200000000c0040880,
              0x00000bee1493110c0ae030340402605800510824032800440000009800000000
            ],
          freelyPackedNat%[
              0x403400156008080a01000008000400600424,
              0x018400001000000000102400000280038014701201004cc18000000202000008,
              0x0042400000000002000088000000000000000000000010000000000000002801,
              0x0000164a0080152c02020020140240811081082000080000000005dc00000000
            ],
          freelyPackedNat%[
              0x40b80211008410010000000000056204e801,
              0xa0000004000000000000000000000000000030521160000000000008c0000000,
              0x0000000000000000028000000000000000000000000000000000000000010000,
              0x000000a610040c000080006058004080308308000100280000001a0000000000
            ],
          freelyPackedNat%[
              0x140004000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x000010a41480002c022200040000201000200000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x1e01ffff80000000000000000000f00001f800000000,
            0x00000ff9e670ff92e7800007fff007fc7ee38d016887b33422fffcf00000ff00,
            0x7f89ad0ffef4a67800000000ffc01bffffffffffff3c00003fff803e3ffac23c,
            0x0fffe0116b68a2d3e519cd83a3f99f26c908e6dbdcd7971ad07fc00003fffff6
          ],
          freelyPackedNat%[
              0x18a1a4b9010220a21c23a140a8509c1031f280001140,
              0x50033b506420c580e689101e6f6006a85ca10d00400590202202e0c5114011a1,
              0x8309000df6700094352016aecca44b74c8f68ac0a91963cc3f779a8819ca8028,
              0x0f5260000b400002c408858322a906264108a45344809312025ec020c6a2a30c
            ],
          freelyPackedNat%[
              0xcd821d00802608008420040201011012138181a0000,
              0x14030368e2106e00e4811220ffc004646cc080004806121420e0982401c0aa34,
              0x448104058a2404506118020b20641101e52050242804850177a3264210808230,
              0x0109c0106360820025090d0083d00b06810020d09cc2171a00ad000282047820
            ],
          freelyPackedNat%[
              0xad07a9d0202c00201020140a00850132132081a0000,
              0x5c0105c8402057120181102ffd50047070a3890020019030021f9c1024824505,
              0xf8012807ffc48239190234821b2201db4fb395037e21a148361876a00a124004,
              0x05a4401120480213e0184c8303d10f204800a691dc00810000050003204f10c2
            ],
          freelyPackedNat%[
              0x47011028b0201a20300004000002503220018100300,
              0x0c002a20e2402812404010729284012434e280004082b220208002241400aa24,
              0x040180007c000444291032042082000105441ac08008829000926f3434804014,
              0x000080014b608000c108c50080109a06410060504cd2841a504800202104b30c
            ],
          freelyPackedNat%[
              0x8000002a0268221d61804082100d001000140b1102,
              0x0c020000c200000000090005000400483061800028068034000000040dd00000,
              0x000004000004000434101420000d0000b04c72fc000089400000000000408020,
              0x000000014b4080438001408201280220c000820150428600800000028004de30
            ],
          freelyPackedNat%[
              0xa0201821623810000000000000210101200,
              0x400000090000000000000000000000202aa38001280001000000000000000000,
              0x00080000000000000822000000000001cdb28000000000000000000016000000,
              0x000000102020028304090c02006001228000a2d98c0510000000000000020000
            ],
          freelyPackedNat%[
              0x10000000000000000000000000000000000,
              0x0000000000000000000000000000001440000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x000000010a6820106110c080a080000008080000000000000000000000000000
            ]]⟩

/-- Chunk 2 of the table `candidate22Natural45PackedB000`. -/
private def candidate22Natural45PackedB000Chunk2 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x410000100008004000000000000004100004,
          0x0004000001000000000000000000000000400800000001000000000a08020000,
          0x0000010000000000088000080000000000000000000000008000000000040000,
          0x0000104000004002002004000000400000008000028010100000004000000000
        ],
          freelyPackedNat%[
              0x8000000000000000000000000,
              0x0000000000000000000000000000000000000000000010000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000200000000000000000000000000000000000000000000
            ],
          0x40000000000000000000000000000000],
        [freelyPackedNat%[
            0x910000001201c000800c00200100040006000200a8,
            0x06002008001000148004040000004008002202140000c0000000000414200000,
            0x0011000000000002200940000020040000000000008010004000000008c20200,
            0x0000052000002060081000c02402200008aa024018000408c000008008100000
          ],
          freelyPackedNat%[
              0xbfb424ba0ff7fceb6b5e53a7bf7a9be7b4ef34beefb,
              0xe6b23a1fa8bf2dffd8ef77d9b616e13ef72fd37f50d3ec6b7ed26bd5d6f921d7,
              0x34f5bcf8aa57dcca773ffde5297956359943b9919ef6cef742142fd51ed3f3cd,
              0x646d4f95b4cb3af899596bfafcc7b5f43bba7ffdfc6fccefdfaabf96dd25555c
            ],
          freelyPackedNat%[
              0x5600000000000000080000000000014008000000,
              0x0000048000000a0024000002014006000000000000000004000010d000000400,
              0x4000000054200200000000002580013066264666421810002331802000000000,
              0x000680220100000004000000000000010400000000000000204180000208caa2
            ],
          freelyPackedNat%[
              0x8000000000000000000000000000000000000000000,
              0x0000080000000000000000030010000000000000000000000021080000004000,
              0x040000007400000000000000000001509898b818800000000002000200000000,
              0x0000000000000000000000000000000000000000000000000000000000065514
            ],
          freelyPackedNat%[
              0x54800000000000000000000000000000000000000,
              0x0000000120000000000000000000000101d90189000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000030040
            ],
          freelyPackedNat%[
              0x20000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000006000
            ]]⟩

private def candidate22Natural45PackedB000 : BitPlane.InitialBatch :=
  ⟨⟨candidate22Natural45PackedB000Chunk0, candidate22Natural45PackedB000Chunk1,
    candidate22Natural45PackedB000Chunk2,
      ⟨[],
        [freelyPackedNat%[
            0x1ff80007fffffffffffffffffff0ffffe07ffffffff,
            0xfffff00fffff00ff987ffff8000ff87fffffffffffffffffff00030fffff00ff,
            0x807ffff8010ff987ffffffff003fe6000000000000c3ffffc0007fc1ffffffff,
            0xf0001fffffffffffffffffffffffffffffffffffffffffffff803ffffc100009
          ]]⟩⟩,
    [freelyPackedNat%[
        0x7fe66667fffffffffffffffffffcffffe7fffffffff,
        0xfffff3300000330019fffff8033ff980000000000000000000330f3fffff33ff,
        0x99800001ff30079fffffffff333ff8660000000033cfffffc71c7fc700000000,
        0x0e38e0000000000000000000000000000000000000000000038e3fffff8fffff
      ],
      freelyPackedNat%[
          0x1e01ffff80000000000000000000ffffffffffffffff,
          0xffffffffffffffffff800007fff007fffffffffffffffffffffffcffffffffff,
          0xfffffffffffffff800000000ffc01fffffffffffff3fffffffffffffffffffff,
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffc00003ffffff
        ],
      freelyPackedNat%[
          0x12aad2d2d5555555555555555555aaaaaacaaaaaaaaa,
          0xaaaaa6955555695534aaaaad5695532aaaaaaaaaaaaaaaaaaa969a9aaaaa69aa,
          0xb4d55552aa9aaccaaaaaaaaa696ab32caaaaaaaa966555556a56aa9555555555,
          0x54ad4aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa92b555555255555
        ],
      freelyPackedNat%[
          0x999b649b33333333333333333336666664666666666,
          0x66666db3333324336d99999b32433699999999999999999999b275b999992499,
          0xedccccc866499a599999999924e66964666666664d2f33332631e673cccccccc,
          0xcc632666666666666666666666666666666666666666666667673333331ccccc
        ],
      freelyPackedNat%[
          0x152cbd0b5a5a5a5a5a5a5a5a5a5a8b4b4af34b4b4b4b,
          0x4b4b45ea5a5a85a5d0ad2d2da7a5a2ad2d2d2d2d2d2d2d2d2de86a1d2d2d7ad2,
          0xaf169694b452d50d2d2d2d2d7a74abd14b4b4b4b5a865a5a4b5acb5a69696969,
          0x694a4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4a4a65a5a5a69696
        ],
      freelyPackedNat%[
          0x30bff4639c639c639c639c639c038c72fc738c738c,
          0x738c7a0c639c0539ff31ce363809c2ce31ce31ce31ce31ce31ff8011ce317fe3,
          0x506718e138531ff631ce31ce80472bff8c738c73a004639c4b7f73a48e718e71,
          0x804b6c738c738c738c738c738c738c738c738c738c738c738ffdb9c63a48e718
        ],
      freelyPackedNat%[
          0xb6a1555294ad6b5294ad6b5294aa95ad7ad295ad6a5,
          0x295ad55ad6b5506b556b5a956aab57a56b5a94a56b5a94a56b55554b5a942aa9,
          0x552d4a556af94aad6b5a94a555128154a5295ad6aaad294ad936a96d5ad4a52b,
          0x5b26c5295ad6a5295ad6a5295ad6a5295ad6a5295ad6a529592494ad6925ad4a
        ],
      freelyPackedNat%[
          0x144d4000326c9b264d9364d9b26c026c9aae4d9364c9,
          0xb26c955364d9554dffb26cde4ffd9d49b26cd9364d9326c9b2aaaaad93268032,
          0x004993604c526aae4d9326c9555b2bff364d9364fff9b26c925b4db69366c9b2,
          0x6db489b26c9b364d9364c9b26c9b364d9364c9b26c9b364d924926c9b249366c
        ],
      freelyPackedNat%[
          0x700000438f1c3871e3871e3c700c70e2af8e1c78f1,
          0xc38f155c78e15571ffc38f1f8ffe1f8e3c70e1c78e1c38f1c3fffff1e3c7ffc3,
          0xff8e1c7f8fac755071e3c70eaaa3d4003871e3870001c38f24800e001c78f1c3,
          0x800011c38f1c3871e3870e3c70e3c78e1c78f1c38f1c3871e00038f1c00e3870
        ],
      freelyPackedNat%[
          0xb2aaaaaa95ab56ad4a952b56ad55ad5a802a54ad5ab,
          0x56a540052a54002b55295ab55aaab5256ad5ab52a54a95ab56aaaaa4a952aaa9,
          0x55254ad55aaad5552b56ad5aaaa955556ad4a952aaa8a95a92495a924ad5ab56,
          0xa4924b56a54a952b56ad5a952a56ad5ab52a54a95ab56ad4a924aa54a92a952a
        ],
      freelyPackedNat%[
          0x144d55554d93264c993264d9b366a366cd54c99366cd,
          0x9b366aa9b366aab2004d932190032049b366cd9b366cd9326400000932640032,
          0x004993606c0360064d9b366c000d8001b366cd9b0002cd93249213246c993264,
          0xc9248d9b366cd9b264c993264c9b366cd9b366cd93264c9932490c993243264c
        ],
      freelyPackedNat%[
          0x7000000e1c3870e1c3871e3c780c78f0070e1c78f1,
          0xe3c7800e3c78003c0071e3c1e003c00e3c78f1e3c78f1e3c7800000e3c78003c,
          0x0071e380700380078e1c3870000e0001c3870e1c00030e1c00001c0070e1c387,
          0x000011e3c78f1e3c78f1e3c78f1c3870e1c3870e1c3870e1c00030e1c00c3870
        ],
      freelyPackedNat%[
          0x1800000701fc07f01fc07e03f80007f0007f01f80fe,
          0x03f800003f8000c00001fc06000c00703f80fe03f80fe03f800000003f8000c0,
          0x0001fc01800c00000fe03f800030000003f80fe000000fe00000600080fe03f8,
          0x00001e03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe000000fe00003f80
        ],
      freelyPackedNat%[
          0x7fe0007ffe0007ffc0000f800007ffe000ff,
          0xfc00000fc0000000007e00000000007fc000fffc000fffc00000000fc0000000,
          0x007e0000000000000fffc0000000000003fff0000003f0000000000000fffc00,
          0x00000003fff0003fff0003fff0003fff0003fff0003fff0000003f00000fc000
        ],
      freelyPackedNat%[
          0x7ffffff800000000000007ffffff00,
          0x000000000000000000000000000000000000fffffff000000000000000000000,
          0x0000000000000007f000000000000001fc0000000000000000000000ff000000,
          0x00000003ffffffc0000003ffffffc0000003ffffffc000000000000000000000
        ],
      freelyPackedNat%[
          0x7fffff800000000000000000000000000000,
          0x0000000000000000000000000000007fffff0000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x00001ffc00000000000003fffffffffffffc0000000000000000000000000000
        ],
      0x1ffffffffffffffffc000000000000000000000000000000000000000000],
    freelyPackedNat%[
        0xafeaaaabfffffffffffffffffff57fffeabffffffff,
        0xfffff557ffff557faabffffbfd57fabfffffffffffffffffff555557ffff557f,
        0xaabffffaff57faabffffffff555feaaaffffffffd555ffffdb6dbfdb7fffffff,
        0xf6db6ffffffffffffffffffffffffffffffffffffffffffffdb6dffffdb7ffff
      ],
    []⟩

private theorem candidate22Natural45PackedB000_checked :
    candidate22Natural45PackedB000.check candidate22Natural45PackedCoeff
        candidate22Natural45PackedStep =
      true :=
  by decide +kernel

private def candidate22Natural45PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate22Natural45PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate22Natural45PackedWhich (r : Fin 588) : Fin 1 :=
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

private def candidate22Natural45PackedStart (r : Fin 588) : ℕ :=
  (if r.val < 294 then
    (if r.val < 147 then
      (if r.val < 73 then
        (if r.val < 36 then
          (if r.val < 18 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 20, 23, 23, 23, 23, 23, 23, 23] :
                  Array (ℕ)).getD
              r.val 0
          else
            (#[23, 23, 26, 26, 46, 49, 49, 49, 49, 49, 49, 49, 49, 49, 52, 52, 52, 55] :
                  Array (ℕ)).getD
              (r.val - 18) 0)
        else
          (if r.val < 54 then
            (#[58, 58, 58, 58, 58, 58, 58, 237, 240, 240, 240, 243, 243, 243, 243, 243,
                    243, 243] :
                  Array (ℕ)).getD
              (r.val - 36) 0
          else
            (#[243, 243, 246, 246, 246, 249, 249, 249, 249, 249, 249, 249, 249, 249, 252,
                    252, 252, 288, 288] :
                  Array (ℕ)).getD
              (r.val - 54) 0))
      else
        (if r.val < 110 then
          (if r.val < 91 then
            (#[288, 288, 288, 288, 288, 288, 288, 291, 291, 291, 294, 294, 294, 294, 294,
                    294, 294, 294] :
                  Array (ℕ)).getD
              (r.val - 73) 0
          else
            (#[294, 303, 303, 303, 306, 306, 306, 306, 306, 306, 306, 306, 306, 309, 309,
                    309, 312, 312, 312] :
                  Array (ℕ)).getD
              (r.val - 91) 0)
        else
          (if r.val < 128 then
            (#[312, 312, 312, 312, 312, 312, 315, 315, 315, 318, 338, 338, 338, 338, 338,
                    338, 338, 338] :
                  Array (ℕ)).getD
              (r.val - 110) 0
          else
            (#[340, 340, 340, 342, 342, 342, 344, 344, 344, 344, 344, 344, 346, 346, 346,
                    348, 348, 348, 348] :
                  Array (ℕ)).getD
              (r.val - 128) 0)))
    else
      (if r.val < 220 then
        (if r.val < 183 then
          (if r.val < 165 then
            (#[348, 348, 348, 348, 348, 350, 350, 350, 385, 385, 385, 385, 385, 385, 385,
                    385, 385, 387] :
                  Array (ℕ)).getD
              (r.val - 147) 0
          else
            (#[387, 387, 389, 389, 389, 389, 389, 389, 389, 389, 389, 391, 391, 391, 393,
                    393, 393, 393] :
                  Array (ℕ)).getD
              (r.val - 165) 0)
        else
          (if r.val < 201 then
            (#[395, 395, 395, 395, 395, 397, 397, 406, 408, 408, 408, 408, 408, 408, 408,
                    408, 408, 410] :
                  Array (ℕ)).getD
              (r.val - 183) 0
          else
            (#[410, 410, 412, 412, 412, 412, 412, 412, 412, 412, 412, 414, 414, 414, 416,
                    416, 416, 451, 451] :
                  Array (ℕ)).getD
              (r.val - 201) 0))
      else
        (if r.val < 257 then
          (if r.val < 238 then
            (#[451, 451, 451, 451, 453, 453, 453, 455, 455, 455, 455, 455, 457, 457, 457,
                    457, 459, 459] :
                  Array (ℕ)).getD
              (r.val - 220) 0
          else
            (#[459, 468, 468, 468, 468, 468, 468, 468, 468, 468, 470, 470, 470, 472, 472,
                    472, 472, 472, 472] :
                  Array (ℕ)).getD
              (r.val - 238) 0)
        else
          (if r.val < 275 then
            (#[472, 472, 472, 481, 481, 481, 483, 483, 483, 483, 503, 503, 503, 503, 503,
                    505, 505, 505] :
                  Array (ℕ)).getD
              (r.val - 257) 0
          else
            (#[507, 507, 507, 507, 507, 507, 507, 507, 507, 509, 509, 509, 511, 520, 520,
                    520, 520, 520, 520] :
                  Array (ℕ)).getD
              (r.val - 275) 0))))
  else
    (if r.val < 441 then
      (if r.val < 367 then
        (if r.val < 330 then
          (if r.val < 312 then
            (#[520, 520, 522, 522, 522, 524, 524, 524, 524, 524, 524, 524, 524, 524, 526,
                    526, 526, 528] :
                  Array (ℕ)).getD
              (r.val - 294) 0
          else
            (#[528, 528, 528, 528, 548, 548, 548, 548, 550, 550, 550, 552, 552, 552, 552,
                    552, 552, 552] :
                  Array (ℕ)).getD
              (r.val - 312) 0)
        else
          (if r.val < 348 then
            (#[554, 554, 556, 556, 556, 558, 558, 558, 558, 558, 558, 558, 558, 558, 558,
                    558, 558, 560] :
                  Array (ℕ)).getD
              (r.val - 330) 0
          else
            (#[560, 560, 560, 560, 560, 560, 560, 560, 562, 562, 562, 564, 564, 564, 564,
                    564, 564, 564, 564] :
                  Array (ℕ)).getD
              (r.val - 348) 0))
      else
        (if r.val < 404 then
          (if r.val < 385 then
            (#[564, 566, 566, 566, 568, 568, 568, 568, 568, 568, 568, 568, 647, 649, 649,
                    649, 651, 651] :
                  Array (ℕ)).getD
              (r.val - 367) 0
          else
            (#[651, 660, 660, 660, 660, 660, 660, 662, 662, 662, 664, 664, 664, 664, 664,
                    664, 664, 664, 664] :
                  Array (ℕ)).getD
              (r.val - 385) 0)
        else
          (if r.val < 422 then
            (#[666, 666, 666, 675, 675, 675, 675, 675, 675, 675, 695, 695, 697, 697, 697,
                    699, 699, 699] :
                  Array (ℕ)).getD
              (r.val - 404) 0
          else
            (#[699, 699, 699, 699, 699, 699, 701, 701, 701, 703, 703, 703, 703, 712, 712,
                    712, 712, 712, 714] :
                  Array (ℕ)).getD
              (r.val - 422) 0)))
    else
      (if r.val < 514 then
        (if r.val < 477 then
          (if r.val < 459 then
            (#[714, 714, 716, 716, 716, 716, 716, 716, 716, 716, 716, 718, 718, 718, 720,
                    720, 720, 720] :
                  Array (ℕ)).getD
              (r.val - 441) 0
          else
            (#[720, 720, 720, 720, 740, 742, 742, 742, 744, 744, 744, 744, 744, 744, 744,
                    744, 744, 746] :
                  Array (ℕ)).getD
              (r.val - 459) 0)
        else
          (if r.val < 495 then
            (#[746, 746, 748, 748, 748, 748, 748, 803, 803, 803, 803, 805, 805, 805, 805,
                    805, 805, 805] :
                  Array (ℕ)).getD
              (r.val - 477) 0
          else
            (#[805, 805, 805, 805, 805, 807, 807, 807, 809, 809, 809, 809, 809, 809, 809,
                    809, 809, 828, 828] :
                  Array (ℕ)).getD
              (r.val - 495) 0))
      else
        (if r.val < 551 then
          (if r.val < 532 then
            (#[828, 830, 830, 830, 830, 830, 830, 830, 830, 830, 832, 832, 911, 913, 913,
                    913, 913, 913] :
                  Array (ℕ)).getD
              (r.val - 514) 0
          else
            (#[913, 913, 913, 913, 915, 915, 915, 917, 917, 917, 917, 917, 917, 917, 917,
                    917, 919, 919, 919] :
                  Array (ℕ)).getD
              (r.val - 532) 0)
        else
          (if r.val < 569 then
            (#[921, 921, 921, 921, 921, 921, 921, 921, 921, 923, 923, 923, 925, 925, 925,
                    925, 925, 925] :
                  Array (ℕ)).getD
              (r.val - 551) 0
          else
            (#[925, 925, 925, 927, 927, 927, 929, 929, 929, 929, 929, 929, 929, 937, 937,
                    939, 939, 939, 941] :
                  Array (ℕ)).getD
              (r.val - 569) 0)))))

private theorem candidate22Natural45PackedChecks :
    ∀ j,
      (candidate22Natural45PackedBatches j).check candidate22Natural45PackedCoeff
          candidate22Natural45PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate22Natural45PackedB000_checked

private def candidate22Natural45PackedRow (r : Fin 588) : Prop :=
  BitPlane.rangeCheck 1 588 (candidate22Natural45PackedTail.cost r) r.val
        (candidate22Natural45PackedStart r)
        (candidate22Natural45PackedBatches (candidate22Natural45PackedWhich r)).edges
        (candidate22Natural45PackedBatches (candidate22Natural45PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 588)

private instance (r : Fin 588) : Decidable (candidate22Natural45PackedRow r) := by
  unfold candidate22Natural45PackedRow; infer_instance

private theorem candidate22Natural45PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 588, candidate22Natural45PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural45PackedRows001 :
    ∀ t : Fin 128,
      ∀ h : 128 + t.val < 588, candidate22Natural45PackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural45PackedRows002 :
    ∀ t : Fin 128,
      ∀ h : 256 + t.val < 588, candidate22Natural45PackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural45PackedRows003 :
    ∀ t : Fin 128,
      ∀ h : 384 + t.val < 588, candidate22Natural45PackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural45PackedRows004 :
    ∀ t : Fin 128,
      ∀ h : 512 + t.val < 588, candidate22Natural45PackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural45PackedCover (r : Fin 588) :
    candidate22Natural45PackedRow r :=
  by
  let b : Fin 5 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 5,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 588,
          candidate22Natural45PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate22Natural45PackedRows000
    · exact candidate22Natural45PackedRows001
    · exact candidate22Natural45PackedRows002
    · exact candidate22Natural45PackedRows003
    · exact candidate22Natural45PackedRows004
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate22Natural45Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate22Natural45Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate22Natural45PackedTail.universal_of_bitplane_sf_rows_comp
      candidate22Natural45PackedCoeff (by decide +kernel)
      candidate22Natural45PackedBatches candidate22Natural45PackedStep (by decide)
      candidate22Natural45PackedChecks candidate22Natural45PackedWhich
      candidate22Natural45PackedStart candidate22Natural45PackedCover _ hc f hf
  have noEx : ∀ j, (candidate22Natural45PackedBatches j).exceptions = [] := by
    decide +kernel
  intro j e he
  rw [noEx j] at he
  contradiction

end Freely290
