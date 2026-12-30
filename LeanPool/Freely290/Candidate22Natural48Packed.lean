/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate22Natural48Core
public import LeanPool.Freely290.BitPlaneAdmissibleExceptions

/-! # Candidate 22 natural 48 packed

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private def candidate22Natural48PackedTail :=
  candidate22Natural48Tail.toPeriodicShiftTail

private def candidate22Natural48PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 7, 0, -2, -1, -2, 0, -1⟩

private def candidate22Natural48PackedStep : List Bool :=
  [false, false, true, true, false, false, true, false, false, true]

/-- Chunk 0 of the table `candidate22Natural48PackedB000`. -/
private def candidate22Natural48PackedB000Chunk0 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
      0x3f273a0199986181ff1220cc33000006a1905f,
      0xa101868a0464f140000000008b69349eaf300330e3800c3310a0866000000000,
      0x00000000001cff6cc000000007f934485a35dc00000000000000000000000000,
      0x000000000000000001ff333151e461a2e68c38e3800002c2d057d42740838dc6
    ],
          freelyPackedNat%[
              0x9d966c06c3d1f5c2a01099a54a891248047d3d,
              0x8bebd6fff73f5ffc554451102bdad7efff700a499eaaa02900040a0c10f521ad,
              0x9450be077324246aa0ec135558003d61efeff2e2fa0d5954014008d8a14c2863,
              0x7bb57b9c305302320090401ebc8d6c706220ba90397f22489024216c23085694
            ],
          freelyPackedNat%[
              0x99df8a3995d75e93e795d9271081da732835,
              0xfcdcd216e608b8aaeaa6008008d164f892c371ca7d682ea1cf3d507529c430b4,
              0x06e10f1ce0dc9f45c28b64226a811360e0af077f27d1d48dcc8dd50579c4f4ba,
              0xa76ce741eccfcfabcba6000595c0722f6a86cf89884e14a2a039f402921f0590
            ],
          freelyPackedNat%[
              0x945725d9b559531428b6b2a2997cc8a454e51,
              0xdadeb45cf6253d082f0821b82a42708f5945a9e2f2c4120491994e67137f0a56,
              0xda9ed74585ac0e0678e18f6701094f1bd47d3e8407be1fbcbc35160f0090be11,
              0x9c35260d0634362499362017c06d00ce7e7d04d148fce43a502e8670b2034104
            ],
          freelyPackedNat%[
              0x35fb606f35f5e7df6b438c271296de039f47d1,
              0xe5ac9dbdfb4b5bdc7d44d110089b0161d2b426ae3eca2310cf5e34d17db3f5bf,
              0x283f04b5f3482a6a89d9c74690f02a28ef5a2830c1fa448bd7801dd2009cb4eb,
              0x9173439002098616118422a2141150f2030996da0fb635abde25ed6c28186d12
            ],
          freelyPackedNat%[
              0x869b18700001f0001503f0008064d503e00c80,
              0x7dd9119dedd8f0c0ae8820a801d3fec0e407c0002d028000a15e8019ffee7e42,
              0x48af6c04f8188f0008bc190fe1fc000090ffc357fa156458ed077f7d776f7d13,
              0xd1d62c62436f574760900007a00002227c002000703fc28411c168816b800020
            ],
          freelyPackedNat%[
              0xa6400000000000016fc0000007900040072aa,
              0x6188111dffa50002f8e65000009b7d3c00080000001000007ea0000e90030012,
              0x48affaaa00044000097df6b0000000006f00004fa81fac204f453c7feff38214,
              0x5019100a91fe18a800000008000003dd800000006fc0009011b1f7fa00000000
            ],
          freelyPackedNat%[
              0x3c7f,
              0x9e53aa420000000000000000022000000000000000000000000000136becfbed,
              0xb4400000000000003200000000000000000000e7a41f6428ad013fff72360225,
              0xace6ebd52c0000000000000000000000000000000000072fee00000000000000
            ],
          freelyPackedNat%[
              0x21053c003c700b8800000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x8000000000000000000000000,
            0x0000000000000000000000004404000000000000000000000000000000000000,
            0x0000000000030090000000000002008400000000000000000000000000000000,
            0x0000000000000000000000000002000000000000000000000000000000000000
          ],
          freelyPackedNat%[
              0x200000000000000000000000000,
              0x0000000000000001001104450400000000000000000000400000010000000000,
              0x0000000000000000040000000000800000000000000000000000000000000000,
              0x0000000000000000040008400000000000000004000000000000000000000000
            ],
          freelyPackedNat%[
              0x40000000000000000000000000002000000000,
              0x0000000000000000000000001400000000000000000040000000000000000000,
              0x0100000000030090000000000000000400000000000000000000000000000000,
              0x0000000000000000000004000200800000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1000400000000000000000000100000000010000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000088000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x100a420000000000000000000040000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 1 of the table `candidate22Natural48PackedB000`. -/
private def candidate22Natural48PackedB000Chunk1 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x100000000000000,
          0x0000000000000000000000000000000000000000000000000000000000001000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000004004000000080000000000000000000000000000000000000000000000
        ]],
        [freelyPackedNat%[
            0xf63d31ffffff81ffe0e707fefffffffb97aeed,
            0xa13d52c79f0e787bfffffffffff564d305ffffffcadffdff59215fffffffefff,
            0xfffffffffffffffffffffffffe47fbff9e822fffffffffffffffffffffffffff,
            0xffffffbffbfffffff7fffff9a7bffd2d26fffffffffffd4c9987ea2e349ffff6
          ],
          freelyPackedNat%[
              0xc7ad923292e58b37d75f36d4c562d6b8868adf,
              0x326771bc4c7296019a9f119bd99379b9d7dfb02e3ed3b011753360c20ea606d6,
              0x20d2386ac7c447d9c8c528ce20ad23325a95a4c41c68cd367d94ee14e0f7c501,
              0x9c7d5698fb7456baf4b7aa90c31fbef8d9117d49bf78613d253f7518e4d7b154
            ],
          freelyPackedNat%[
              0x6ed2daac8740582cf31828da6e08347b049c80,
              0x7414053c347d12867f09d03ff38a3f6f5286ae09a26d0aaac30d913b2770af7b,
              0xe70a4d3c87530e2cb0f0e9c14412ac81bd4a5837140b2a6a0d005726a19bbbf4,
              0xa89c92a931a3d24d4560028160969348cd870427253342057229214df62b4900
            ],
          freelyPackedNat%[
              0x54188685ea746cb4de5de97257cb18a4e9cc41,
              0x98e0ac18948d9390a8e67fff55e518add78e11f9d62c8445b8439e154808ebfc,
              0xdcdb169a4c6cfffb1bed8b38dbcc706cd93d02dc9eaa82f22be7bd76340dc016,
              0xde55f3bda9a4a32767c2d7eadc1446c0fb411691627716f1d98f8fd458014022
            ],
          freelyPackedNat%[
              0x2ca10508440a084001124288281731d11035d0,
              0x02ade201d628fc12a3f46ea4a144e8c2902208002b8048aa8c914103386d4d98,
              0x2cbd1c3bfe0c79f02052284104e28082da94804b6670118dea4a79d557dc7fd9,
              0x4c5a4e0ab34e0d5100080801414001bd70680002063184c2bc1fc2eda9520884
            ],
          freelyPackedNat%[
              0xc9ae1800000000001a00000000eea00003484,
              0x79246efd1aacef2102622f40009001d328000000100d0000d140000139cf05a1,
              0x9ba076950008b0000c65e9c801000000b0e001000410440642664910fa200235,
              0xf00d55b441600fd08160000400000122000000000008067930408717d4000000
            ],
          freelyPackedNat%[
              0x10000000000000008000000008000000008d5,
              0xe3ae55a00052000355198000014c820000000000000000000000001052038412,
              0x43108140001300000582000000000000000003a819f09f101d01212a10040030,
              0x7cb9942ad291e000000000000000040000000000100001d001fe180000000000
            ],
          freelyPackedNat%[
              0x4300,
              0x0000000000000000000000000000000000000000000000000000000c84100000,
              0x00000000000000000000000000000000000001efac2ff838f24642808dc9fdca,
              0x0300000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 2 of the table `candidate22Natural48PackedB000`. -/
private def candidate22Natural48PackedB000Chunk2 : BitPlane.Signed :=
  ⟨[0x0,
          freelyPackedNat%[
              0x200000000000000000000000000000002080,
              0x0020008000000000004000000000000000000040140141400000001000000000,
              0x4004005005001000000000000000000000000000008000000000000000000000
            ],
          freelyPackedNat%[
              0x100000000000000,
              0x0000000000000000000000000000000000000000000000000000000404043040,
              0x102001804000000000c020000000000000000040140141402020021000000802,
              0x4084205204001020080000000000000000000000008100000000000000000000
            ],
          freelyPackedNat%[
              0x80,
              0x0000000000000000000000000000000000000000080000000080001800000000,
              0x0004000003000000000000000000000000000000001000000000000000000000
            ]],
        [freelyPackedNat%[
            0xd9664000001f41806ebc40000000006f8712d,
            0xcaeed7f7f56fcbfc0000000003cc9fabef00000037a00300ef7bc00000000000,
            0x00000000000000040000000001790800af7bf000000000000000000000000000,
            0x000000000000000000000006b8200285dd820000000005396fdbdebbbce00600
          ],
          freelyPackedNat%[
              0x52619955092e0b453904ba862daaaab1008c50,
              0x7404290802c0a001bc597c6d8431485400255d26a91e342100840d2aaaaa8a2a,
              0xaa8aaa2aaa8aaaa955155555548694a550940915415414155555554555555555,
              0x15515505505545555155a9e906c4207a622891b52a2aa8ce9024016c630aa894
            ],
          freelyPackedNat%[
              0x3158010005000001200ac02108040000,
              0x0000000000001000408488805000000000c19001001e74040000101a10c00400,
              0x4504a028081541508810011512000096000000b4012812104b09004710040120,
              0x3e100c0108108046855d8420030699000041001a112020000000000000106102
            ],
          freelyPackedNat%[
              0x40000000000000000000020000000040000000,
              0x0000000000000000c69488c00400000000000210800180400000010020010008,
              0x000002000017c1d0000040080000000000000000000200100000000080100000,
              0x000180000002000004a288000000000000040000040000000000000000000004
            ],
          freelyPackedNat%[
              0x285320b520000000000000000000040000000000000000000,
              0x0000000000029480000000000000000000000000002000000000000000000000,
              0x0000000000000000000800000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x20000000000000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 3 of the table `candidate22Natural48PackedB000`. -/
private def candidate22Natural48PackedB000Chunk3 : BitPlane.Signed :=
  ⟨[],
        [freelyPackedNat%[
            0xffffe000001fe181ffffc0000000007f87fff,
            0xfffffffffffffffc0000000003ffffffff0000003fe00300ffffe00000000000,
            0x00000000000000040000000001ff0c00fffff000000000000000000000000000,
            0x00000000000000000000000ff86007ffff820000000007ffffffffffffe00e01
          ],
          freelyPackedNat%[
              0x1fe000000000000000300ffffe0000000,
              0x00000000000000000000000000000000000ff000000000000000001fffffffff,
              0xffffffffff8000003ffffffff8000000000003ffffffffffffffffffffffffff,
              0xfffffffffffffffff8000000000000000001c0007ffff8000000000000000000
            ]]⟩

private def candidate22Natural48PackedB000 : BitPlane.InitialBatch :=
  ⟨
   ⟨candidate22Natural48PackedB000Chunk0, candidate22Natural48PackedB000Chunk1,
    candidate22Natural48PackedB000Chunk2, candidate22Natural48PackedB000Chunk3⟩,
    [freelyPackedNat%[
        0x3ffffe019999ff99fffffccc33000007f9ffff,
        0xfffffffffffffffc00000000cfffffffff300330ffe00f33ffffe66000000000,
        0x00000000001ffffcc000000007ff3cccfffffc00000000000000000000000000,
        0x000000000000000001ff333ff9e667ffff8e38e3800007ffffffffffffe38fc7
      ],
      freelyPackedNat%[
          0xf00001fffffe01ffffffffffffffffffff8000,
          0x0000000000000003fffffffffc00000000ffffffc01fffffffffffffffffffff,
          0xfffffffffffffffffffffffffffff3ff00000fffffffffffffffffffffffffff,
          0xfffffffffffffffffffffff007fffffffffffffffffffffffffffffffffff1ff
        ],
      freelyPackedNat%[
          0x9aaaaaab4b4aab4b2aaaa9a56955554d54d555,
          0x555555555555555555555555a6aaaaaaaa6aa969954aa669aaaaad3555555555,
          0x55555555552aaaaa6aaaaaaaad5599a555555aaaaaaaaaaaaaaaaaaaaaaaaaaa,
          0xaaaaaaaaaaaaaaaaad55696aacad2d55552b52b55555555555555555554ada95
        ],
      freelyPackedNat%[
          0x49999866d92666d919999b6f24ccccdccdcccc,
          0xcccccccccccccccccccccccc9266666666d99b2773266d2466667b6ccccccccc,
          0xcccccccccc999999199999999accb49333333666666666666666666666666666,
          0x6666666666666666653324d665849ccccce7318cccccccccccccccccccd9c98c
        ],
      freelyPackedNat%[
          0xad2d2d4af42cb50bd2d2d17a85696976909696,
          0x969696969696969569696969e8b4b4b4b452de869a4b457ab4b4abc969696969,
          0x696969696952d2d152d2d2d2d49615e95a5a574b4b4b4b4b4b4b4b4b4b4b4b4b,
          0x4b4b4b4b4b4b4b4b4e5a85a4b0af4e9696b5a5291696969696969696969292d6
        ],
      freelyPackedNat%[
          0x1ce3072ffd1380bfce31e8005718e7f1f6718,
          0xe718e718e718e71a718e718e00c738c738531ff82393857fc738d4118e718e71,
          0x8e718e718e031ce15ce31ce31ee7ea019c6394738c738c738c738c738c738c73,
          0x8c738c738c738c738e63fa08c0aff718e748012d98e718e718e718e718ff6d20
        ],
      freelyPackedNat%[
          0x54a56b285554955eaa56b555502b5ad2b52d4a,
          0x52b5ad4a52b5ad4ad4a52b5aaa5295ad6af6b55556a9502aad6a5554a52b5ad4,
          0xa52b5ad4a556b5abca56b5a94bad5554b52942d6a5295ad6a5295ad6a5295ad6,
          0xa5295ad6a5295ad6a4d6aaaa55faad4a52db6c9b4a52b5ad4a52b5ad4a492492
        ],
      freelyPackedNat%[
          0xa9364c4d0000d80aac9b2555554d937cdfb66c,
          0x9b26c99364d9366c99364d93fc9b26c9b3ab2aaaa4d26a80364c8019364d9366,
          0xc9b26c993604d9315364d9326ac95555264d949b364d9364c9b26c9b364d9364,
          0xc9b26c9b364d9364ce9bfffc9f55566c9b6db6d26c9b26c99364d9366c924924
        ],
      freelyPackedNat%[
          0xe3870700000e00ab0e3c555558e1c7f1fb870,
          0xe3c70e1c78e1c78f1e3871e3ff1c38f1c3fc3ffff8fc7fff3870fffe3871e387,
          0x0e3c70e1c7e71e3ea3871e3c750eaaaa3871e8e3c78e1c78f1c38f1c3871e387,
          0x0e3c70e3c78e1c78f11c0000e000078f1c00000070e3c70e1c78e1c78f000000
        ],
      freelyPackedNat%[
          0x5a952b2aaaabaaa015a9500000a54ad2b5152a,
          0x56ad5ab52a54ad594a952b56a94a95ab56a56aaaaa552aaa952a554a952b56ad,
          0x5a952a54ad52b56aa952b56ad55aaaaa6ad4a9a952a54ad5ab56a54a952b56ad,
          0x5a952a56ad5ab52a554aaaaa5555555ab524924955a952a54ad5ab52a5492492
        ],
      freelyPackedNat%[
          0xa3264c4d5554cd5546cd9aaaaa366c8320264c,
          0x9b366cd9b366c9926cd9b264026cd932640640000c864000264c800cd9b264c9,
          0x93264c993604d9b03264d9b3606c0000b366c13264c99366cd9b366cd9b264c9,
          0x93264c9b366cd9b3606c00036000019326492492193263366c993264c9924924
        ],
      freelyPackedNat%[
          0xc3870700000f00018f1e00000c78f03c03870,
          0xe3c78f1e3c78f1e38f1e3c78038f1e3c780780000f078000c78f000f1e3c78f1,
          0xe3c78f1e3818e1c03c78e1c380700000c38701c3870e1c78f1e3c78f1e3c78f1,
          0xe3c78f1c3870e1c3807000038000061c3800000061c3843870e1c3870e000000
        ],
      freelyPackedNat%[
          0x3f81800001000000fe00000007f00400407f,
          0x03f80fe03f80fe000fe03f80000fe03f800800003018000007f000101fc07f01,
          0xfc07f01fc000fe00007f01fc0180000003f80203f80fe07f01fc07f01fc07f01,
          0xfc07f01fc07f01fc0180000c0000001fc000000001fc07c07f01fc07f0000000
        ],
      freelyPackedNat%[
          0xfc00000000000001f00000000f80000007f80,
          0x03fff0003fff00000fffc000000fffc00000000000000000f800001fe0007ffe,
          0x0007ffe0001f0000007ffe0000000000fc000003fff0007ffe0007ffe0007ffe,
          0x0007ffe0007ffe0000000000000007e0000000007e0007ff8001fff800000000
        ],
      freelyPackedNat%[
          0x3ffffffc0000003f000000003f0000000000000000000000000000000007fff,
          0xfff80000000000003f8000000000000000000003ffffff80000007ffffff8000,
          0x0007ffffff800000000000000000000000000000000007fffffe000000000000
        ],
      freelyPackedNat%[
          0x7fff,
          0xfc00000000000000000000000000000000000000000000000000001fffff8000,
          0x00000000000000000000000000000000000003fc00000000000007ffffffffff,
          0xfff8000000000000000000000000000000000000000000000000000000000000
        ],
      freelyPackedNat%[
          0x3fffffffffffffff80000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x57fffefeaaaafeaaaffffd55557fffebfabfff,
        0xfffffffffffffffdffffffff55ffffffff57f5555feff5557fffeaafffffffff,
        0xffffffffffaffffd5ffffffffaff55557ffff5ffffffffffffffffffffffffff,
        0xfffffffffffffffffaff5557faaaabffffb6db6dbffffbffffffffffffedb6db
      ],
    [⟨0x8, [false, true, false, true]⟩]⟩

private theorem candidate22Natural48PackedB000_checked :
    candidate22Natural48PackedB000.check candidate22Natural48PackedCoeff
        candidate22Natural48PackedStep =
      true :=
  by decide +kernel

private def candidate22Natural48PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate22Natural48PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate22Natural48PackedWhich (r : Fin 588) : Fin 1 :=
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

private def candidate22Natural48PackedStart (r : Fin 588) : ℕ :=
  (if r.val < 294 then
    (if r.val < 147 then
      (if r.val < 73 then
        (if r.val < 36 then
          (if r.val < 18 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6] : Array (ℕ)).getD
              r.val 0
          else
            (#[6, 6, 9, 9, 12, 15, 15, 15, 15, 15, 15, 15, 15, 15, 18, 18, 18, 21] :
                  Array (ℕ)).getD
              (r.val - 18) 0)
        else
          (if r.val < 54 then
            (#[75, 75, 75, 75, 75, 75, 75, 95, 98, 98, 98, 101, 101, 101, 101, 101, 101,
                    101] :
                  Array (ℕ)).getD
              (r.val - 36) 0
          else
            (#[101, 101, 104, 104, 104, 107, 107, 107, 107, 107, 107, 107, 107, 107, 110,
                    110, 110, 113, 113] :
                  Array (ℕ)).getD
              (r.val - 54) 0))
      else
        (if r.val < 110 then
          (if r.val < 91 then
            (#[113, 113, 113, 113, 113, 113, 113, 116, 116, 116, 119, 119, 119, 119, 119,
                    119, 119, 119] :
                  Array (ℕ)).getD
              (r.val - 73) 0
          else
            (#[119, 139, 139, 139, 141, 141, 141, 141, 141, 141, 141, 141, 141, 143, 143,
                    143, 145, 145, 145] :
                  Array (ℕ)).getD
              (r.val - 91) 0)
        else
          (if r.val < 128 then
            (#[145, 145, 145, 145, 145, 145, 147, 147, 147, 149, 151, 151, 151, 151, 151,
                    151, 151, 151] :
                  Array (ℕ)).getD
              (r.val - 110) 0
          else
            (#[153, 153, 153, 155, 155, 155, 164, 164, 164, 164, 164, 164, 166, 166, 166,
                    168, 168, 168, 168] :
                  Array (ℕ)).getD
              (r.val - 128) 0)))
    else
      (if r.val < 220 then
        (if r.val < 183 then
          (if r.val < 165 then
            (#[168, 168, 168, 168, 168, 170, 170, 170, 172, 172, 172, 172, 172, 172, 172,
                    172, 172, 174] :
                  Array (ℕ)).getD
              (r.val - 147) 0
          else
            (#[174, 174, 176, 176, 176, 176, 176, 176, 176, 176, 176, 185, 185, 185, 187,
                    187, 187, 187] :
                  Array (ℕ)).getD
              (r.val - 165) 0)
        else
          (if r.val < 201 then
            (#[362, 362, 362, 362, 362, 364, 364, 384, 386, 386, 386, 386, 386, 386, 386,
                    386, 386, 388] :
                  Array (ℕ)).getD
              (r.val - 183) 0
          else
            (#[388, 388, 390, 390, 390, 390, 390, 390, 390, 390, 390, 392, 392, 392, 394,
                    394, 394, 396, 396] :
                  Array (ℕ)).getD
              (r.val - 201) 0))
      else
        (if r.val < 257 then
          (if r.val < 238 then
            (#[396, 396, 396, 396, 398, 398, 398, 400, 400, 400, 400, 400, 409, 409, 409,
                    409, 411, 411] :
                  Array (ℕ)).getD
              (r.val - 220) 0
          else
            (#[411, 446, 446, 446, 446, 446, 446, 446, 446, 446, 448, 448, 448, 450, 450,
                    450, 450, 450, 450] :
                  Array (ℕ)).getD
              (r.val - 238) 0)
        else
          (if r.val < 275 then
            (#[450, 450, 450, 469, 469, 469, 471, 471, 471, 471, 549, 549, 549, 549, 549,
                    551, 551, 551] :
                  Array (ℕ)).getD
              (r.val - 257) 0
          else
            (#[553, 553, 553, 553, 553, 553, 553, 553, 553, 555, 555, 555, 557, 576, 576,
                    576, 576, 576, 576] :
                  Array (ℕ)).getD
              (r.val - 275) 0))))
  else
    (if r.val < 441 then
      (if r.val < 367 then
        (if r.val < 330 then
          (if r.val < 312 then
            (#[576, 576, 578, 578, 578, 580, 580, 580, 580, 580, 580, 580, 580, 580, 582,
                    582, 582, 584] :
                  Array (ℕ)).getD
              (r.val - 294) 0
          else
            (#[584, 584, 584, 584, 586, 586, 586, 586, 588, 588, 588, 597, 597, 597, 597,
                    597, 597, 597] :
                  Array (ℕ)).getD
              (r.val - 312) 0)
        else
          (if r.val < 348 then
            (#[606, 606, 608, 608, 608, 610, 610, 610, 610, 610, 610, 610, 610, 610, 610,
                    610, 610, 612] :
                  Array (ℕ)).getD
              (r.val - 330) 0
          else
            (#[612, 612, 612, 612, 612, 612, 612, 612, 614, 614, 614, 616, 616, 616, 616,
                    616, 616, 616, 616] :
                  Array (ℕ)).getD
              (r.val - 348) 0))
      else
        (if r.val < 404 then
          (if r.val < 385 then
            (#[616, 618, 618, 618, 620, 620, 620, 620, 620, 620, 620, 620, 628, 630, 630,
                    630, 632, 632] :
                  Array (ℕ)).getD
              (r.val - 367) 0
          else
            (#[632, 666, 666, 666, 666, 666, 666, 668, 668, 668, 670, 670, 670, 670, 670,
                    670, 670, 670, 670] :
                  Array (ℕ)).getD
              (r.val - 385) 0)
        else
          (if r.val < 422 then
            (#[672, 672, 672, 706, 706, 706, 706, 706, 706, 706, 783, 783, 785, 785, 785,
                    787, 787, 787] :
                  Array (ℕ)).getD
              (r.val - 404) 0
          else
            (#[787, 787, 787, 787, 787, 787, 795, 795, 795, 797, 797, 797, 797, 816, 816,
                    816, 816, 816, 818] :
                  Array (ℕ)).getD
              (r.val - 422) 0)))
    else
      (if r.val < 514 then
        (if r.val < 477 then
          (if r.val < 459 then
            (#[818, 818, 820, 820, 820, 820, 820, 820, 820, 820, 820, 822, 822, 822, 824,
                    824, 824, 824] :
                  Array (ℕ)).getD
              (r.val - 441) 0
          else
            (#[824, 824, 824, 824, 826, 828, 828, 828, 830, 830, 830, 830, 830, 830, 830,
                    830, 830, 832] :
                  Array (ℕ)).getD
              (r.val - 459) 0)
        else
          (if r.val < 495 then
            (#[832, 832, 834, 834, 834, 834, 834, 853, 853, 853, 853, 855, 855, 855, 855,
                    855, 855, 855] :
                  Array (ℕ)).getD
              (r.val - 477) 0
          else
            (#[855, 855, 855, 855, 855, 857, 857, 857, 859, 859, 859, 859, 859, 859, 859,
                    859, 859, 861, 861] :
                  Array (ℕ)).getD
              (r.val - 495) 0))
      else
        (if r.val < 551 then
          (if r.val < 532 then
            (#[861, 863, 863, 863, 863, 863, 863, 863, 863, 863, 865, 865, 873, 875, 875,
                    875, 875, 875] :
                  Array (ℕ)).getD
              (r.val - 514) 0
          else
            (#[875, 875, 875, 875, 877, 877, 877, 879, 879, 879, 879, 879, 879, 879, 879,
                    879, 881, 881, 881] :
                  Array (ℕ)).getD
              (r.val - 532) 0)
        else
          (if r.val < 569 then
            (#[883, 883, 883, 883, 883, 883, 883, 883, 883, 885, 885, 885, 887, 887, 887,
                    887, 887, 887] :
                  Array (ℕ)).getD
              (r.val - 551) 0
          else
            (#[887, 887, 887, 889, 889, 889, 897, 897, 897, 897, 897, 897, 897, 916, 916,
                    918, 918, 918, 920] :
                  Array (ℕ)).getD
              (r.val - 569) 0)))))

private theorem candidate22Natural48PackedChecks :
    ∀ j,
      (candidate22Natural48PackedBatches j).check candidate22Natural48PackedCoeff
          candidate22Natural48PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate22Natural48PackedB000_checked

private def candidate22Natural48PackedRow (r : Fin 588) : Prop :=
  BitPlane.rangeCheck 1 588 (candidate22Natural48PackedTail.cost r) r.val
        (candidate22Natural48PackedStart r)
        (candidate22Natural48PackedBatches (candidate22Natural48PackedWhich r)).edges
        (candidate22Natural48PackedBatches (candidate22Natural48PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 588)

private instance (r : Fin 588) : Decidable (candidate22Natural48PackedRow r) := by
  unfold candidate22Natural48PackedRow; infer_instance

private theorem candidate22Natural48PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 588, candidate22Natural48PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural48PackedRows001 :
    ∀ t : Fin 128,
      ∀ h : 128 + t.val < 588, candidate22Natural48PackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural48PackedRows002 :
    ∀ t : Fin 128,
      ∀ h : 256 + t.val < 588, candidate22Natural48PackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural48PackedRows003 :
    ∀ t : Fin 128,
      ∀ h : 384 + t.val < 588, candidate22Natural48PackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural48PackedRows004 :
    ∀ t : Fin 128,
      ∀ h : 512 + t.val < 588, candidate22Natural48PackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural48PackedCover (r : Fin 588) :
    candidate22Natural48PackedRow r :=
  by
  let b : Fin 5 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 5,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 588,
          candidate22Natural48PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate22Natural48PackedRows000
    · exact candidate22Natural48PackedRows001
    · exact candidate22Natural48PackedRows002
    · exact candidate22Natural48PackedRows003
    · exact candidate22Natural48PackedRows004
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate22Natural48Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate22Natural48Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate22Natural48PackedTail.universal_of_bitplane_sf_rows_comp
      candidate22Natural48PackedCoeff (by decide +kernel)
      candidate22Natural48PackedBatches candidate22Natural48PackedStep (by decide)
      candidate22Natural48PackedChecks candidate22Natural48PackedWhich
      candidate22Natural48PackedStart candidate22Natural48PackedCover _ hc f hf
  have admissible :
    ∀ j, (candidate22Natural48PackedBatches j).admissibleExceptions = true := by
    decide +kernel
  intro j e he
  exact BitPlane.InitialBatch.admissibleExceptions_sound (admissible j) he

end Freely290
