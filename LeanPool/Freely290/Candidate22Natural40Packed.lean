/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate22Natural40Core
public import LeanPool.Freely290.BitPlaneAdmissibleExceptions

/-! # Candidate 22 natural 40 packed

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private def candidate22Natural40PackedTail :=
  candidate22Natural40Tail.toPeriodicShiftTail

private def candidate22Natural40PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 7, 0, -2, -1, -2, -2, 1⟩

private def candidate22Natural40PackedStep : List Bool :=
  [false, false, true, true, false, false, true, false, false, true]

/-- Chunk 0 of the table `candidate22Natural40PackedB000`. -/
private def candidate22Natural40PackedB000Chunk0 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
      0x300000000333332096cdd3f33000,
      0x00000000000000000000000000000000000000066103971ca1106000019878a3,
      0x58000000035e88546ea7b08671980199c064b3e1122aa371e0dd7c0c74b20c00,
      0x000ffffcc033abc091c21eac8c0c01998000000000000000000cc9b238c971f6
    ],
          freelyPackedNat%[
              0x905d5226d587a36a88eb25469ad0,
              0xdeb5d4d5ff1613652c2fc6b5a04e413646bd18e94ab678429050f2472d24d1a9,
              0x4aaa8aaaa8b1376ca79a86453a8603561f9743f4585ee5a1f6f4414860aca1ca,
              0x1c0eb2412201c79fb1ce4b19ade483c06c53adec0d85ebd23553394485e5a4dc
            ],
          freelyPackedNat%[
              0x93b1b9330732b4307aaad276989,
              0x9dd89d88cdc88d9c8dc8d99cd998cd899d8cd8c4e6ded7b170159191b8e52ec0,
              0x3a094eca0ba2fb25badae19424191cb8ded3515cd826f9fafd943c230cb865d9,
              0x99a73e982200fe30e5d858f80ecb22e5b62636662772672276635f35f0596548
            ],
          freelyPackedNat%[
              0xb24095bab36a854ee9ef2acac8c,
              0x5a1d99c161072f9900016f4b96d74e20e98b2fe52b695152505494f18cf1631b,
              0x5835ce4104612255653243009b9b4acc30f48417c6fd9b41237263a0a8581e3f,
              0xcc08ccd880011e7a442f8355a038b41133a8130c3b7f233e6ccb19a834b440d4
            ],
          freelyPackedNat%[
              0x3d6ccff7ce6be8bdf9ef2ef093a7,
              0xf8cbbe01b00b80a5efbbace106070120e64fa40240f069f398176e208357041b,
              0x92890eaa88c31814c1098c22153655541fc062f68a0c5ced83e1c82a6d986a71,
              0x91032610802a3c82faf3431a2a8165544703a42834077a3dae024d8d86e345e2
            ],
          freelyPackedNat%[
              0x81bfb913b0000054f00d80000f1e,
              0x5d111013348bdc3f9442bdd171ea8004d8a1af1010007e03e000102560001542,
              0xe2a28a20a05dd0555de0e5800002200061b780e80006fec65a0041c4b09c8118,
              0xfe0ae24032003ffd12fc03e00001d8002737bbf0e00350d67f8489f000b80988
            ],
          freelyPackedNat%[
              0x1bfb6e8000003aa000000000005,
              0xd8d13815b04fda92fbfc4a8d08028105f76e500001ff800400000ed000001a84,
              0x0621d54400c0d054fcce1000000000005e08000000104000050489acdd200366,
              0x0005100000003fffed0004000002000048d024a02c237e69800f720000000000
            ],
          freelyPackedNat%[
              0x20000000000000000000000024d,
              0x98e07897f1dfcbfe1f86f27047fd7e5200000000000000000000000000000000,
              0x00000000003e0baa000000000000000000000000001ebfb7f8f3140000000000,
              0x000000000000c00000000000000000001fefd355d35880000000000000000000
            ],
          freelyPackedNat%[
              0xdb2,
              0x210e876008200000000000000000000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x88000000000000,
            0x0000000000000000000000000000000000000000210000000000001002010000,
            0x0010000000000000000000004000000000000000000000000000000000000000
          ],
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000000000000000000000000000208000800000000,
              0x0000200000000000000000080040000000000800000000000000000000000000,
              0x0040000008840000000000000000000200000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000028000000000000,
              0x0100201010000000000000000000000000000000010000000000000000000000,
              0x0010000005400000000020001000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40000040000000000000000040000000000000000000000000000000000000,
              0x0010000208800000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x400000000000000,
              0x0100201010000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 1 of the table `candidate22Natural40PackedB000`. -/
private def candidate22Natural40PackedB000Chunk1 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x1000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000401000000400000000000000
        ]],
        [freelyPackedNat%[
            0xf3fffffffffffd9270fc5fefffff,
            0xffffffffffffffffffffffffffffffffffffeffffece6ffb97fffffffffff47e,
            0xffffffffff4e59bb5844ffbfefffff7f97974fbcffe33e941272bc4758211fff,
            0xffffffffffffbf09fbc4fee7ffbbffffffffffffbfeffffffbff5aa7ffe1fdff
          ],
          freelyPackedNat%[
              0xc3106fc68125c879d3909fab5868,
              0xd0dc524621cfa5ca32760c10684d1d2e6080e998b741cd6b07b1a4e1f017181c,
              0x6edc8cd4ec9bb790168fe84220317dbe2c0d1224ccaf2d94d5e53a9ff8a0d508,
              0x944972de80a910215b4db663f7d7edb5b6b1576e24236ab401d954cf7bde5504
            ],
          freelyPackedNat%[
              0x6d634290710e82b2be1a59e36ff6,
              0x90d29c048a9a48c0bdbda02d3806808d0f70486dce1e424b07e704cbd704c249,
              0x17fd592b4254e2010e1a8255444f9d1702f74ab4205f3bd643fed35318257ad4,
              0xf446ed802428fa7388e40cf2d28c000b2ed55e8d0d0621d26340aa50b49e4020
            ],
          freelyPackedNat%[
              0x5c4ade2337d4e85c1c517995c027,
              0x18f9aba28ff7cd56c77c956e732e7a4f3841afaae83c701f6ea90a0688fce528,
              0x806113fb2183249c12856808bf865760d82e97b71b1f16638fad5a2f64d22132,
              0x0bfc870b437e7015aab047fa8803f9417c03df501bc74b287a868970144408ca
            ],
          freelyPackedNat%[
              0x20700b8c08881763ce24400a23ad,
              0xa73f5c520f3b282a7e8778ac7a84b91ca7266ac5054e3400014046c9d4000d72,
              0x04de62901258c225040b0455404040010d4768d820b85b51d184c3f82558c04d,
              0x800a0820008019acb4c210800021a0000dd05b3e0d27b85fa1688c49209e2104
            ],
          freelyPackedNat%[
              0x1132d14400003d5000200000a0c,
              0x193b49d0c64cb62d0b0428cd7b2176e437418000018000000000082e00000ff9,
              0x032159bb408325901805ea000005800001f0000000044643861a21ac60c70219,
              0x600eed803c00234212000000000000001719ac8e00802a165009a40000400030
            ],
          freelyPackedNat%[
              0xc04000000000000000000004f4,
              0x7e041839b04442ac040298bd3c1281a908900000000000000000110000000000,
              0x05de200000e1f441a33000000000000020000000000ae170270cea5302000080,
              0x00100000000000000000000000000000103c6cab2ca405800000000000000000
            ],
          freelyPackedNat%[
              0x249,
              0xc6f1608e47903541e07905028000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000002100080000000000000000,
              0x0000000000000000000000000000000060000000000000000000000000000000
            ]]⟩

/-- Chunk 2 of the table `candidate22Natural40PackedB000`. -/
private def candidate22Natural40PackedB000Chunk2 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x1000000000000000000000080000,
          0x0000000000001000200000000000000000000000000000000000800800000000
        ],
          freelyPackedNat%[
              0x10404401000000000000000028a,
              0x82a8a82a28aa82a8aa228aa8a0aa028aa2aa8a20100000000000001400000000,
              0x0000000000000000000000000005500000000000000000000000000000000080,
              0x00000000000000003000000000020a0020a88a82a82aaa8aa2a0000000000000
            ],
          freelyPackedNat%[
              0x4400001800000800091248002000004201000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000100,
              0x000000000000000000000000000000000081408049100000a400000000000000
            ],
          freelyPackedNat%[
              0x108001000000000000000000000000000020000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000080000000000000000000
            ]],
        [freelyPackedNat%[
            0x40000370000000,
            0x000000000000000000000000000000000000000000062006f8000000000000c0,
            0x0000000000f35edbf54efbe000000000101040b50004c0308082100100808000,
            0x0000000000000004000805ec00040000000000000000000000010800007f8000
          ],
          freelyPackedNat%[
              0x5c51511546125ff5e1a48a7a1820,
              0x2802028082002802008820020a00a82008002085a5b7ef09030e5541569356f5,
              0xecbdaf278d0cb128083186042b4801ab5ff3e94a294ff93fe9d6d2bbebe1da2a,
              0xaa955556919e83a4cffbe81084e0a12b0a02202802800020080f78f6aa84255c
            ],
          freelyPackedNat%[
              0x8080202b0000008080a048860,
              0x280203014254294300c804520a046830190121814200004000a1828880008000,
              0x05adbfbf9d000000000000008400201280000000258004800200000000000054,
              0x014dd5762642000000003200d300e0044b02105c0280503009000001060040a2
            ],
          freelyPackedNat%[
              0x4000000000000000000000080000,
              0x0001008090000000000020000000800000000000000000000008002001084000,
              0x0242404060000000000000080040000000000000000000000000000000000000,
              0x00422a8a18800000000000000008000000002020000000000000000000000114
            ],
          freelyPackedNat%[
              0x400000000000000000000000000000000000000400000000000000,
              0x01003a9810000000000000000000000000000000000000000000000000000000,
              0x0008c02009000000000000000000000000000000000000000000000000000040
            ],
          freelyPackedNat%[
              0x10000000000000000000000000000000000000000000000000000000000000,
              0x0010000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 3 of the table `candidate22Natural40PackedB000`. -/
private def candidate22Natural40PackedB000Chunk3 : BitPlane.Signed :=
  ⟨[],
        [freelyPackedNat%[
            0xc000000000003ffff0ff0300000,
            0x000000000000000000000000000000000000000001ffff87f806000000001fff,
            0xf800000000ffffffffffffe0180000807ffff0ff003ffffffffffffffffff000,
            0x000000000000ffffffff87fc00c400000000000000000000000ffffe00ff8009
          ],
          freelyPackedNat%[
              0x3fffffffc000000000000000fff,
              0xffffffffffffffffffffffffffffffffffffffe01800000000001ffff8000000,
              0x0000000000000000000000000007f806000000000000000000000000000003ff,
              0xff80000000000000000000000003fe007ffffffffffffffffff0000000000000
            ]]⟩

private def candidate22Natural40PackedB000 : BitPlane.InitialBatch :=
  ⟨
   ⟨candidate22Natural40PackedB000Chunk0, candidate22Natural40PackedB000Chunk1,
    candidate22Natural40PackedB000Chunk2, candidate22Natural40PackedB000Chunk3⟩,
    [freelyPackedNat%[
        0x3c000000033333ffffcff3f33000,
        0x000000000000000000000000000000000000000661ffff9ff99e600001987fff,
        0xf800000003ffffffffffffe679980199fffff3ff333ffffffffffffffffffc00,
        0x001ffffcc033ffffffff9ffccccc01998000000000000000000ffffe38fff1ff
      ],
      freelyPackedNat%[
          0xf3fffffffffffc0000ffffffffff,
          0xfffffffffffffffffffffffffffffffffffffffffffffff807f9ffffffffe000,
          0x07ffffffffffffffffffffffffffffffffffff00ffc000000000000000000fff,
          0xffffffffffff000000007fffffffffffffffffffffffffffffffffffff007fff
        ],
      freelyPackedNat%[
          0x955555555696955555a556669aaa,
          0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaad3355554aab4cd55554b4d555,
          0x52aaaaaaa95555555555554d2b4d534b555559aa695555555555555555555aaa,
          0xaad55555aa96aaaaaaaacd55a5a6ab4b2aaaaaaaaaaaaaaaaaa55554adaaa555
        ],
      freelyPackedNat%[
          0x40cccccccdb24f333363322db666,
          0x666666666666666666666666666666666666666496ccccd99925accccd93accc,
          0xc99999999b333333333333249edcc926cccccb9924f333333333333333333666,
          0x664ccccca64d666666665b30936d99269999999999999999999ccccd9c6662cc
        ],
      freelyPackedNat%[
          0xaa96969695e85a5a5a8a5785eb4b,
          0x4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b50bd69690d2bd0a9696f435696,
          0x92d2d2d2d1a5a5a5a5a5a5af4af6942d6969612d7a5a5a5a5a5a5a5a5a5a54b4,
          0xb4e9696a0b5a4b4b4b4b0da5e9792c2d2d2d2d2d2d2d2d2d2d29696929b4b496
        ],
      freelyPackedNat%[
          0x318e718e5ffa0639c0397fa038c,
          0x738c738c738c738c738c738c738c738c738c7380bf8e71f63400ae718ffc0718,
          0xe31ce31ce139c639c639c62ff500e02ff18e7ece80639c639c639c639c6394c7,
          0x38ee718ff3a0738c738c09c5fe82302fce31ce31ce31ce31ce3e718ff6c74918
        ],
      freelyPackedNat%[
          0x56b5ad4a50aaa9294aa6bd5556a5,
          0x295ad6a5295ad6a5295ad6a5295ad6a5295ad6aa14a52b529555e52b5aaab2b5,
          0xaeb5a94a546b5294ad6b52855552557aab5ad5a555294ad6b5294ad6b52941ad,
          0x6a452b5a96aa295ad6a55caf55556a85256b5a94a56b5a94a56ad4a492ad254a
        ],
      freelyPackedNat%[
          0xa8d9366c9a0001b26c04d55554c9,
          0xb26c9b364d9364c9b26c9b364d9364c9b26c9b2abf364dfcdfff564d955544d9,
          0x34d9326c9a4d9b26c9b264d00003602ab26c95c9554d9364d9b26c9b264d9536,
          0x4ce9b26fe4ff4d9364c9f6caaaaa4d50364d9326c9b26cd9364366c92436486c
        ],
      freelyPackedNat%[
          0x31e3870e000023c7007155558f1,
          0xc38f1c3871e3870e3c70e3c78e1c78f1c38f1c2abe3871ff1fffe78e1fffe71e,
          0x38e1c38f1f71e3c70e3c78fffffc7fd53c70ea0eaa8e1c78e1c38f1c3871e9c7,
          0x8f0e3c70070071e3870e00f0000070003871e3c70e3c70e1c78c78f000380070
        ],
      freelyPackedNat%[
          0x554a952a5555556ad55d40000a54,
          0xa95ab56ad4a952a56ad5a952a54ad5ab56a54a8014952b52b5554d5ab5554d4a,
          0x95ab56a54a2b56ad5a952a555552d5556ad5aa5aaa9ab52a54a95ab56ad4ab52,
          0xa55a952a92aad4a952a555aaaaaad5556ad4a952a56ad5ab52a52a549295252a
        ],
      freelyPackedNat%[
          0xa993264c9aaaa9b366a66aaaac99,
          0x326cd9b366cd9b364c993264c99366cd9b366cd540d9b2032000099320000993,
          0x213264c990b264c993264c80000360003366c06c0013264c99326cd9b366c19b,
          0x360cd9b01b0066cd9b360130000098003366cd9b364c993264c64c992426484c
        ],
      freelyPackedNat%[
          0x21c3870e000023c780780000f1e,
          0x3c70e1c3870e1c3870e1c3870e1c78f1e3c78f00011e3c03c00011e3c00011e3,
          0xc63c78f1e03c78f1e3c78f0000038000438700700023c78f1e3c70e1c387021c,
          0x3810e1c01c00870e1c3801c00000e00043870e1c3870e1c3870870e000380070
        ],
      freelyPackedNat%[
          0x1fc07f0000003f800800000fe0,
          0x3f80fe03f80fe03f80fe03f80fe07f01fc07f000001fc004000001fc000001fc,
          0x003f80fe00c07f01fc07f0000004000003f800800003f80fe03f80fe03f8001f,
          0xc000fe00200007f01fc006000003000003f80fe03f80fe03f8007f0000c00180
        ],
      freelyPackedNat%[
          0x1fff80000003c0000000000fff,
          0xc000fffc000fffc000fffc000fff8001fff8000001e0000000001e0000001e00,
          0x003fff0000ff8001fff80000000000007c000000003c000fffc000fffc0003e0,
          0x001f0000000007ffe0000000000000007c000fffc000fffc000f800000000000
        ],
      freelyPackedNat%[
          0x3e0000000000000000000000fff,
          0xffff0000000fffffff0000000ffffffe00000000000000000000000000000000,
          0x07c0000000fffffe0000000000000000000000000000000fffffff0000000000,
          0x000000000000f800000000000000000000000fffffff00000000000000000000
        ],
      freelyPackedNat%[
          0xffffffffffffff000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000003ffff00000000000000000,
          0x000000000000000000000000000000007ffff000000000000000000000000000
        ],
      freelyPackedNat%[
          0xfff,
          0xfffffffffff00000000000000000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]],
    freelyPackedNat%[
        0x55fffffffd5555ffff57f55557ff,
        0xffffffffffffffffffffffffffffffffffffffeaaaffffabfaaaaffffaaaafff,
        0xfbfffffffd7fffffffffffeaaaabfaaabffff57f555ffffffffffffffffff5ff,
        0xffaffffd5fd57fffffffabfd5555feaabffffffffffffffffff7fffedb7fb6ff
      ],
    [⟨0x200, [false, true, false, true]⟩]⟩

private theorem candidate22Natural40PackedB000_checked :
    candidate22Natural40PackedB000.check candidate22Natural40PackedCoeff
        candidate22Natural40PackedStep =
      true :=
  by decide +kernel

private def candidate22Natural40PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate22Natural40PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate22Natural40PackedWhich (r : Fin 588) : Fin 1 :=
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

private def candidate22Natural40PackedStart (r : Fin 588) : ℕ :=
  (if r.val < 294 then
    (if r.val < 147 then
      (if r.val < 73 then
        (if r.val < 36 then
          (if r.val < 18 then
            (#[0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 12, 12, 12, 12, 12, 12, 12] :
                  Array (ℕ)).getD
              r.val 0
          else
            (#[12, 12, 15, 15, 24, 27, 27, 27, 27, 27, 27, 27, 27, 27, 30, 30, 30, 33] :
                  Array (ℕ)).getD
              (r.val - 18) 0)
        else
          (if r.val < 54 then
            (#[52, 52, 52, 52, 52, 52, 52, 127, 129, 129, 129, 131, 131, 131, 131, 131,
                    131, 131] :
                  Array (ℕ)).getD
              (r.val - 36) 0
          else
            (#[131, 131, 133, 133, 133, 135, 135, 135, 135, 135, 135, 135, 135, 135, 137,
                    137, 137, 146, 146] :
                  Array (ℕ)).getD
              (r.val - 54) 0))
      else
        (if r.val < 110 then
          (if r.val < 91 then
            (#[146, 146, 146, 146, 146, 146, 146, 148, 148, 148, 150, 150, 150, 150, 150,
                    150, 150, 150] :
                  Array (ℕ)).getD
              (r.val - 73) 0
          else
            (#[150, 152, 152, 152, 154, 154, 154, 154, 154, 154, 154, 154, 154, 156, 156,
                    156, 158, 158, 158] :
                  Array (ℕ)).getD
              (r.val - 91) 0)
        else
          (if r.val < 128 then
            (#[158, 158, 158, 158, 158, 158, 160, 160, 160, 162, 171, 171, 171, 171, 171,
                    171, 171, 171] :
                  Array (ℕ)).getD
              (r.val - 110) 0
          else
            (#[173, 173, 173, 175, 175, 175, 208, 208, 208, 208, 208, 208, 210, 210, 210,
                    212, 212, 212, 212] :
                  Array (ℕ)).getD
              (r.val - 128) 0)))
    else
      (if r.val < 220 then
        (if r.val < 183 then
          (if r.val < 165 then
            (#[212, 212, 212, 212, 212, 214, 214, 214, 222, 222, 222, 222, 222, 222, 222,
                    222, 222, 224] :
                  Array (ℕ)).getD
              (r.val - 147) 0
          else
            (#[224, 224, 226, 226, 226, 226, 226, 226, 226, 226, 226, 245, 245, 245, 247,
                    247, 247, 247] :
                  Array (ℕ)).getD
              (r.val - 165) 0)
        else
          (if r.val < 201 then
            (#[266, 266, 266, 266, 266, 268, 268, 342, 344, 344, 344, 344, 344, 344, 344,
                    344, 344, 346] :
                  Array (ℕ)).getD
              (r.val - 183) 0
          else
            (#[346, 346, 348, 348, 348, 348, 348, 348, 348, 348, 348, 350, 350, 350, 352,
                    352, 352, 360, 360] :
                  Array (ℕ)).getD
              (r.val - 201) 0))
      else
        (if r.val < 257 then
          (if r.val < 238 then
            (#[360, 360, 360, 360, 362, 362, 362, 364, 364, 364, 364, 364, 383, 383, 383,
                    383, 385, 385] :
                  Array (ℕ)).getD
              (r.val - 220) 0
          else
            (#[385, 387, 387, 387, 387, 387, 387, 387, 387, 387, 389, 389, 389, 391, 391,
                    391, 391, 391, 391] :
                  Array (ℕ)).getD
              (r.val - 238) 0)
        else
          (if r.val < 275 then
            (#[391, 391, 391, 393, 393, 393, 395, 395, 395, 395, 403, 403, 403, 403, 403,
                    405, 405, 405] :
                  Array (ℕ)).getD
              (r.val - 257) 0
          else
            (#[407, 407, 407, 407, 407, 407, 407, 407, 407, 409, 409, 409, 411, 413, 413,
                    413, 413, 413, 413] :
                  Array (ℕ)).getD
              (r.val - 275) 0))))
  else
    (if r.val < 441 then
      (if r.val < 367 then
        (if r.val < 330 then
          (if r.val < 312 then
            (#[413, 413, 415, 415, 415, 417, 417, 417, 417, 417, 417, 417, 417, 417, 419,
                    419, 419, 421] :
                  Array (ℕ)).getD
              (r.val - 294) 0
          else
            (#[421, 421, 421, 421, 472, 472, 472, 472, 474, 474, 474, 507, 507, 507, 507,
                    507, 507, 507] :
                  Array (ℕ)).getD
              (r.val - 312) 0)
        else
          (if r.val < 348 then
            (#[525, 525, 527, 527, 527, 529, 529, 529, 529, 529, 529, 529, 529, 529, 529,
                    529, 529, 531] :
                  Array (ℕ)).getD
              (r.val - 330) 0
          else
            (#[531, 531, 531, 531, 531, 531, 531, 531, 533, 533, 533, 535, 535, 535, 535,
                    535, 535, 535, 535] :
                  Array (ℕ)).getD
              (r.val - 348) 0))
      else
        (if r.val < 404 then
          (if r.val < 385 then
            (#[535, 537, 537, 537, 539, 539, 539, 539, 539, 539, 539, 539, 557, 559, 559,
                    559, 561, 561] :
                  Array (ℕ)).getD
              (r.val - 367) 0
          else
            (#[561, 563, 563, 563, 563, 563, 563, 565, 565, 565, 567, 567, 567, 567, 567,
                    567, 567, 567, 567] :
                  Array (ℕ)).getD
              (r.val - 385) 0)
        else
          (if r.val < 422 then
            (#[569, 569, 569, 571, 571, 571, 571, 571, 571, 571, 579, 579, 581, 581, 581,
                    583, 583, 583] :
                  Array (ℕ)).getD
              (r.val - 404) 0
          else
            (#[583, 583, 583, 583, 583, 583, 601, 601, 601, 603, 603, 603, 603, 605, 605,
                    605, 605, 605, 607] :
                  Array (ℕ)).getD
              (r.val - 422) 0)))
    else
      (if r.val < 514 then
        (if r.val < 477 then
          (if r.val < 459 then
            (#[607, 607, 609, 609, 609, 609, 609, 609, 609, 609, 609, 611, 611, 611, 613,
                    613, 613, 613] :
                  Array (ℕ)).getD
              (r.val - 441) 0
          else
            (#[613, 613, 613, 613, 780, 782, 782, 782, 784, 784, 784, 784, 784, 784, 784,
                    784, 784, 786] :
                  Array (ℕ)).getD
              (r.val - 459) 0)
        else
          (if r.val < 495 then
            (#[786, 786, 788, 788, 788, 788, 788, 790, 790, 790, 790, 792, 792, 792, 792,
                    792, 792, 792] :
                  Array (ℕ)).getD
              (r.val - 477) 0
          else
            (#[792, 792, 792, 792, 792, 794, 794, 794, 796, 796, 796, 796, 796, 796, 796,
                    796, 796, 804, 804] :
                  Array (ℕ)).getD
              (r.val - 495) 0))
      else
        (if r.val < 551 then
          (if r.val < 532 then
            (#[804, 806, 806, 806, 806, 806, 806, 806, 806, 806, 808, 808, 826, 828, 828,
                    828, 828, 828] :
                  Array (ℕ)).getD
              (r.val - 514) 0
          else
            (#[828, 828, 828, 828, 830, 830, 830, 832, 832, 832, 832, 832, 832, 832, 832,
                    832, 834, 834, 834] :
                  Array (ℕ)).getD
              (r.val - 532) 0)
        else
          (if r.val < 569 then
            (#[836, 836, 836, 836, 836, 836, 836, 836, 836, 838, 838, 838, 840, 840, 840,
                    840, 840, 840] :
                  Array (ℕ)).getD
              (r.val - 551) 0
          else
            (#[840, 840, 840, 842, 842, 842, 874, 874, 874, 874, 874, 874, 874, 876, 876,
                    878, 878, 878, 880] :
                  Array (ℕ)).getD
              (r.val - 569) 0)))))

private theorem candidate22Natural40PackedChecks :
    ∀ j,
      (candidate22Natural40PackedBatches j).check candidate22Natural40PackedCoeff
          candidate22Natural40PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate22Natural40PackedB000_checked

private def candidate22Natural40PackedRow (r : Fin 588) : Prop :=
  BitPlane.rangeCheck 1 588 (candidate22Natural40PackedTail.cost r) r.val
        (candidate22Natural40PackedStart r)
        (candidate22Natural40PackedBatches (candidate22Natural40PackedWhich r)).edges
        (candidate22Natural40PackedBatches (candidate22Natural40PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 588)

private instance (r : Fin 588) : Decidable (candidate22Natural40PackedRow r) := by
  unfold candidate22Natural40PackedRow; infer_instance

private theorem candidate22Natural40PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 588, candidate22Natural40PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural40PackedRows001 :
    ∀ t : Fin 128,
      ∀ h : 128 + t.val < 588, candidate22Natural40PackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural40PackedRows002 :
    ∀ t : Fin 128,
      ∀ h : 256 + t.val < 588, candidate22Natural40PackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural40PackedRows003 :
    ∀ t : Fin 128,
      ∀ h : 384 + t.val < 588, candidate22Natural40PackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural40PackedRows004 :
    ∀ t : Fin 128,
      ∀ h : 512 + t.val < 588, candidate22Natural40PackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural40PackedCover (r : Fin 588) :
    candidate22Natural40PackedRow r :=
  by
  let b : Fin 5 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 5,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 588,
          candidate22Natural40PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate22Natural40PackedRows000
    · exact candidate22Natural40PackedRows001
    · exact candidate22Natural40PackedRows002
    · exact candidate22Natural40PackedRows003
    · exact candidate22Natural40PackedRows004
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate22Natural40Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate22Natural40Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate22Natural40PackedTail.universal_of_bitplane_sf_rows_comp
      candidate22Natural40PackedCoeff (by decide +kernel)
      candidate22Natural40PackedBatches candidate22Natural40PackedStep (by decide)
      candidate22Natural40PackedChecks candidate22Natural40PackedWhich
      candidate22Natural40PackedStart candidate22Natural40PackedCover _ hc f hf
  have admissible :
    ∀ j, (candidate22Natural40PackedBatches j).admissibleExceptions = true := by
    decide +kernel
  intro j e he
  exact BitPlane.InitialBatch.admissibleExceptions_sound (admissible j) he

end Freely290
