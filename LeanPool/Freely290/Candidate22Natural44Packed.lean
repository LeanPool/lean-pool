/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate22Natural44Core
public import LeanPool.Freely290.BitPlaneSquarefreeRows

/-! # Candidate 22 natural 44 packed

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private def candidate22Natural44PackedTail :=
  candidate22Natural44Tail.toPeriodicShiftTail

private def candidate22Natural44PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 7, 0, -2, -1, -2, -1, 0⟩

private def candidate22Natural44PackedStep : List Bool :=
  [false, false, true, true, false, false, true, false, false, true]

/-- Chunk 0 of the table `candidate22Natural44PackedB000`. -/
private def candidate22Natural44PackedB000Chunk0 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
      0x3bd3fb4599998f99ef21dccc33bd5600e1f644,
      0x8b67e07e7aaef164000000008b91cb489c39f330d4a00e332bdb267732a11ceb,
      0x1b624390d49cff68d48b293a278f3c4890246cefa8d0e06da4f8da31fcf1cc95,
      0x4df691534913d82911ff333a59e46387198ff8e3b0fdf7326f2f4733dd2385c6
    ],
          freelyPackedNat%[
              0x90dfe446c3d041c2b65d3da44a5d22eecc03ec,
              0xe224bb5b277a0b585544511028fcfac1dd78aa49974aa2294d8fea0010c4303b,
              0x584aa37789a4246e91c87c92804f3d613035d1ee120370a6018b5e03ad2f1e4c,
              0xb997819e75913446f0904019048d6e1449a13a90214e755e9222f384b5e85694
            ],
          freelyPackedNat%[
              0xd11f37e3994bb468a05b9db273b6c5d1330a5,
              0x037ae80b50f1d43aeaa6008008c8ba9c4dcc11ca79882ca160a3b0643a0fa349,
              0x1589f09cf85c9f45d2fd693bcaa217605315c55e678951234ffefbb166707b7a,
              0xb6979fcc3c51a4bc03a60007e580772139860f89c145bf69fb240f8068df0590
            ],
          freelyPackedNat%[
              0x71fe8839b54d1314d482b2a29fca8ce953001,
              0x5d43fd24f84486282f0821b8295a6225274ab9e2da241204c5cd6e774a5ce68b,
              0x032f6cf77cac0e0640c14f32f9c9431b9b11fe60fdfa839b2e0a4de04dd8ae3b,
              0x748c76f05c81c74561362013b82d0350287d84d10ae226116f53ab9430c34104
            ],
          freelyPackedNat%[
              0x35c3176135f4e3d76f21cc2612a66ee3d75745,
              0xe4927e8125a77d4c7d44d1100ad7b2a17ebf26ae18ca23107a1854c202fca2b6,
              0x658b405c21482a6a8eea4ed331f22a281d866a3d57a2134c3b07454dd97664e2,
              0xbfe396aedcfa9c9ea18422a4145150f80d0896da0f8330d5988e1bb33e986512
            ],
          freelyPackedNat%[
              0x8c5b29e00000fc001001f00080156f07203405,
              0xda7d7810ff58c7e0ae8820a80259c105f00fc0001b028000400e801432e3f843,
              0x8c7baf94f4188f00016fb001c0fc0000e11781effdfdaab8684373dc23c22423,
              0x0678f8007c99600440900005c0000410320020005003c1390c173e843e000820
            ],
          freelyPackedNat%[
              0x9840000000100000ffe000000e290000048be,
              0x09975811a75f2002f8e6500002dd74ea00000000201000009e200018c5003183,
              0x0dee7f2b000440002fe7fdec00000000fee8001004208238684f71cffebf5f89,
              0x028090017cf1fbe000000008000007ef800000007f7800000cdb953200000000
            ],
          freelyPackedNat%[
              0x7ffb,
              0xd66887ea00000000000000000120000000000000000000000000000affff4a7c,
              0x720000000000000010000000000000000000020036a012286b097bff2ff57adc,
              0xed7d6fee82000000000000000000000000000000000007e0f320000000000000
            ],
          freelyPackedNat%[
              0x1ed8857694794b0800000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x4400000000000000000000000000000000000000,
            0x0000000000030090000000000000008400000000000000000000000000000000,
            0x0000000000000000000000000002000000000000000000000000004000000008
          ],
          freelyPackedNat%[
              0x200000000000000000000000000,
              0x0000000000000001001104450400000000000000000000400000010000000000,
              0x0000000000000000000000000000800000000000000000000000000000000000,
              0x0000000000000000040008400000000000000004000000000000000000000000
            ],
          freelyPackedNat%[
              0x40000000000000000000000000000000000000,
              0x0000000000000000000000001400000000000000000040000000000000000000,
              0x0000000000030090000000000000000400000000000000000000000000000000,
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

/-- Chunk 1 of the table `candidate22Natural44PackedB000`. -/
private def candidate22Natural44PackedB000Chunk1 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x288600000024080c8c480000945105001452,
          0x30032114621334200000000002004c858c0020001a0000002405a00248900091,
          0x84802c6000000000125942a8088d000034e9222d002803119000008180050102,
          0x6202082000180000200000000000021af402000000040203d0414a0601200800
        ],
          freelyPackedNat%[
              0x8aa400000000081880600000805001000040,
              0x20882150a232000000000000001048819e0400001200000060000013a1034494,
              0x2001206012000000084140a8218000007021001148948801c830001c10040010,
              0x606846400a048309200000002000000bb4020000080002014849081348400000
            ],
          freelyPackedNat%[
              0x28220200004408100d200000040121405050,
              0x10803010c00030000000000000100004940c2000080000004401800249924017,
              0x008224401000000009d15aaa818500000440221450b00b21c028400910010508,
              0x804a04202308a209600000002800021cc0000000000c02118801421519400800
            ],
          freelyPackedNat%[
              0xaaa002000000080e80400000141001405450,
              0x00c90240023104000000000002006c850e088000100000000505000200122415,
              0xa4812140820000001b885a00810000003441808010000091480000811007051a,
              0x9a0a40041b08000a200000020000023ff400000008042110c009021219400000
            ],
          freelyPackedNat%[
              0xa20400000000000e00000000100100401050,
              0x10090200e80114000000000002185481080400000200000045050003e1832400,
              0x24000840120000001190420020000000446001b8483c19301008408010040400,
              0xa9024860011400000000000020000026340000000800010288c0420541000000
            ],
          freelyPackedNat%[
              0x288000000000000080000000944004001000,
              0x1082216482021000000000000208340480000000000000004100000088c34494,
              0x840000608800000001800202010000000000000118a412314038008c80040410,
              0x426a06401c00830b800000020000021040000000000400134801030540000000
            ],
          freelyPackedNat%[
              0x1000000000080000000440,
              0x0083301448200000000000000004090000000000000000002000000228102483,
              0x80c10000000000000a1800000000000000000390402882a0c808000100010410,
              0xeb030000210c00000000000000000000000000000000021300c8480000000000
            ],
          freelyPackedNat%[
              0x2000000000000000000000000000000000000000000000000000001100000000,
              0x0000000000000000000000000000000000000210508890900000001090020102,
              0x1000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0xf75150d1ffff1be7e06213fdff40249a1f8aa4,
            0x4904888b15c8834bfffffffffd21026221f05fffc4fffdff92c21fe010040908,
            0x5210900704ffffffc404a4014662f7ff88104c002100400424c18c0200282284,
            0x0090909000e310f407fffffcd7fff9000afcbfffb28000e425263028849ff7f6
          ],
          freelyPackedNat%[
              0xc70011f892e51b37c15092d7c522881a2e8801,
              0x8f300480108080819a9f119bd983803220d3002e20b3b011009240cc16288348,
              0x1134508860c447dde026a14550422b328b0604008540444c0284296042f0e025,
              0x0490a011806158900cb7aa94d31fbc8008907d49e631884c0022b480a497b154
            ],
          freelyPackedNat%[
              0x6340192887400034e15280d96e2186da2cab04,
              0x06200480008c8a167f09d03ff002025040804e09a08d0aaa98da512812040120,
              0x0a00129600d30e28842225441430a8810a105802a200040a22032c406360aa24,
              0x00040099400118c015600281c0d695c000044427637290400316a420820b4100
            ],
          freelyPackedNat%[
              0x5400514dea7518b4c172817357022c02398084,
              0x8a30c00904cc0110a8e67fff54a18052018151f9c42c844508101e0810089140,
              0x59341092046cfffb2424210102627c6c030040028600444c0680024260c8a8e5,
              0x0404a091808000240fc2d7ecc45445000b41169110800400253034c004814022
            ],
          freelyPackedNat%[
              0x2c51110c440a0040005002882861a090002881,
              0x413080881404c912a3f46ea4a00300124020080001c048aa8ac2010c00208a28,
              0x4238d280010c79f020200510040080820a060002a701604a26443c6044688001,
              0x0090900b408200701008080501000040086900026090c06c00160480a0120084
            ],
          freelyPackedNat%[
              0x4504090000000000000000000410000800b04,
              0x8b0480000000ca8102622f400040005800000000040d000090d0000806209b28,
              0x102050944008b000000480100000000001100000a640004601c6040223304a45,
              0x00900010400018100160000000000180000000002480004c201000a080000000
            ],
          freelyPackedNat%[
              0x2000000000000000000000000000000002304,
              0x0d144801108000035519800000828200000000000000000000000000100c9100,
              0x091480000013000024000000000000000000004205024408200130020d403045,
              0x00849111006204000000000000000000000000000000048c0404a04800000000
            ],
          freelyPackedNat%[
              0x400000000,
              0x00000000000000000000000000000000000000022300040003460e2040088020,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 2 of the table `candidate22Natural44PackedB000`. -/
private def candidate22Natural44PackedB000Chunk2 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x4000000000000000000000000,
          0x0000800100420000000000000000000000000000000000001000800000020000,
          0x0000000000000000000000000000000000000000000000000000024000800008,
          0x0000000108000000000000000000000000000000000000000000000000000000
        ],
          freelyPackedNat%[
              0x8000000000000000000000000000000000000,
              0x0000000000000000000020000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x8000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x779d72e00013a080cee5802002b8a67181ef6,
            0x7907299e7799b7680000000003214ee7ad0f80001ee00100a6c7201da769f666,
            0x296f4398fb00000429a21956b0ef0400bcf961d2ded7bcea4b3e713c7f52dc71,
            0x9d6d674ef704ef0bd800000cd060031afe8340004d7bfae7f5677a2e85a00e08
          ],
          freelyPackedNat%[
              0x599620d1092e8155231186842dd44590e0e10d,
              0x87f8574088044085bc597c6d8496a11042207d26a11e362145384d2050154198,
              0xc610bc660c8aaaa94419c2811c9098a503021b0d2020431194414c8300386384,
              0x471438b002a210542155a9e326c42445002811b5322005180a9484d1780aa094
            ],
          freelyPackedNat%[
              0x158000005000101200a000008040000,
              0x0000000000000000408488805000000000c00001001e74040000100200000000,
              0x0000000000154150800000000200009600000000000000000000000000000000,
              0x0000000000000000055d8420030698000040001a000000000000000000106102
            ],
          freelyPackedNat%[
              0x40000000000000000000020000000000000000,
              0x0000000000000000c69488c00400000000000210800180400000010000000000,
              0x000000000017c1d0000000000000000000000000000000000000000000000000,
              0x000000000000000004a288000000000000040000000000000000000000000004
            ],
          freelyPackedNat%[
              0x285320b520000000000000000000040000000000000000000,
              0x0000000000029480000000000000000000000000000000000000000000000000,
              0x0000000000000000000800000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x20000000000000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

private def candidate22Natural44PackedB000 : BitPlane.InitialBatch :=
  ⟨⟨candidate22Natural44PackedB000Chunk0, candidate22Natural44PackedB000Chunk1,
    candidate22Natural44PackedB000Chunk2,
      ⟨[],
        [freelyPackedNat%[
            0xffffffe0001fe181ffffc0300ffffe7f87fff,
            0xfffffffffffffffc0000000003ffffffff0ff0003fe00300ffffe01fffffffff,
            0xffffffffff8000043ffffffff9ff0c00fffff3ffffffffffffffffffffffffff,
            0xfffffffffffffffff800000ff86007ffff83c0007fffffffffffffffffe00e09
          ]]⟩⟩,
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
    []⟩

private theorem candidate22Natural44PackedB000_checked :
    candidate22Natural44PackedB000.check candidate22Natural44PackedCoeff
        candidate22Natural44PackedStep =
      true :=
  by decide +kernel

private def candidate22Natural44PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate22Natural44PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate22Natural44PackedWhich (r : Fin 588) : Fin 1 :=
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

private def candidate22Natural44PackedStart (r : Fin 588) : ℕ :=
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

private theorem candidate22Natural44PackedChecks :
    ∀ j,
      (candidate22Natural44PackedBatches j).check candidate22Natural44PackedCoeff
          candidate22Natural44PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate22Natural44PackedB000_checked

private def candidate22Natural44PackedRow (r : Fin 588) : Prop :=
  BitPlane.rangeCheck 1 588 (candidate22Natural44PackedTail.cost r) r.val
        (candidate22Natural44PackedStart r)
        (candidate22Natural44PackedBatches (candidate22Natural44PackedWhich r)).edges
        (candidate22Natural44PackedBatches (candidate22Natural44PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 588)

private instance (r : Fin 588) : Decidable (candidate22Natural44PackedRow r) := by
  unfold candidate22Natural44PackedRow; infer_instance

private theorem candidate22Natural44PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 588, candidate22Natural44PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural44PackedRows001 :
    ∀ t : Fin 128,
      ∀ h : 128 + t.val < 588, candidate22Natural44PackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural44PackedRows002 :
    ∀ t : Fin 128,
      ∀ h : 256 + t.val < 588, candidate22Natural44PackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural44PackedRows003 :
    ∀ t : Fin 128,
      ∀ h : 384 + t.val < 588, candidate22Natural44PackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural44PackedRows004 :
    ∀ t : Fin 128,
      ∀ h : 512 + t.val < 588, candidate22Natural44PackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural44PackedCover (r : Fin 588) :
    candidate22Natural44PackedRow r :=
  by
  let b : Fin 5 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 5,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 588,
          candidate22Natural44PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate22Natural44PackedRows000
    · exact candidate22Natural44PackedRows001
    · exact candidate22Natural44PackedRows002
    · exact candidate22Natural44PackedRows003
    · exact candidate22Natural44PackedRows004
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate22Natural44Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate22Natural44Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate22Natural44PackedTail.universal_of_bitplane_sf_rows_comp
      candidate22Natural44PackedCoeff (by decide +kernel)
      candidate22Natural44PackedBatches candidate22Natural44PackedStep (by decide)
      candidate22Natural44PackedChecks candidate22Natural44PackedWhich
      candidate22Natural44PackedStart candidate22Natural44PackedCover _ hc f hf
  have noEx : ∀ j, (candidate22Natural44PackedBatches j).exceptions = [] := by
    decide +kernel
  intro j e he
  rw [noEx j] at he
  contradiction

end Freely290
