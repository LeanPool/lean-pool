/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate22Natural38Core
public import LeanPool.Freely290.BitPlaneAdmissibleExceptions

/-! # Candidate 22 natural 38 packed

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private def candidate22Natural38PackedTail :=
  candidate22Natural38Tail.toPeriodicShiftTail

private def candidate22Natural38PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 7, 0, -2, -1, -2, -2, -1⟩

private def candidate22Natural38PackedStep : List Bool :=
  [false, false, true, true, false, false, true, false, false, true]

/-- Chunk 0 of the table `candidate22Natural38PackedB000`. -/
private def candidate22Natural38PackedB000Chunk0 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
      0xf855603,
      0x1f3fd1980000cc000000000000000000000000000000000000019bcdf0045d0c,
      0x330e6453c9c65afbe4df9d1a90ced9951b72e759980000da300e34b340a1c484,
      0x0c00000000000000001980000001986dc4523008c0000000ccc0131945d9bff6
    ],
          freelyPackedNat%[
              0xd84c6bf,
              0xf855fb4f833928ff5be4ee157075ad840562d9e3bd2b170539eac2184c81489f,
              0xa4982dbd3141512939d3c6e140a7d1102459d40a8687311aa7e3366c8cf09614,
              0x4020e2967c7bbeda9e82554155100d360a06b53e712be121e017d867ff74b8d4
            ],
          freelyPackedNat%[
              0x25b40d7,
              0x76d213b4ee4c9fb3911399993bb193b139991313b319b39b199730182c005f31,
              0x1ca738a827a206c3ec08dfa03a868a27bb911dac1f6626d07b14164da6f87603,
              0x1623626367376627333005001910057d8b8038a8e6664ce472f30e1dd3542540
            ],
          freelyPackedNat%[
              0x67581f0,
              0x7a2a1e5143c8a5cdaf01d2a052ddcdd514826b5afa52e0a4c09b5597a9c15693,
              0x9e2d58ab462b301e9e3da219a8128444b9b63fcb982f0d819da34e4ea6c071b5,
              0xbe5b3877b5a164254f91544144000819b8368103bc30d32a08a522091901b8d4
            ],
          freelyPackedNat%[
              0xc2a66fd,
              0x73efd04d938449f26fcb24cf8d80cddfd266e0521738bc6f1790f5b3c8805cee,
              0x6ae36647a588b3f1a07143c1cc429c1c1131b41530f99a9aae2227fcb8ee2286,
              0x2b3a037e4121a5313201122a2801550c1828a9c83a9070d2aa3888b61f44afea
            ],
          freelyPackedNat%[
              0x7800030,
              0x4c02a00003f2033c52bbe1cdad556c048260379d219ebdd397600651f1401b00,
              0x00037ce899c86fdc10ce0001f001745d40f23560012780c00fc007b542fd0007,
              0xc2b967402126d1207c00158099900000dfc001f03fa5519c003e00001c808d80
            ],
          freelyPackedNat%[
              0xca,
              0x00000005fc00028653d8c3d8c7f6a2fa8ba8d00311a4ef9c680001a800000000,
              0x000293008188e3eeaf0003fe000064457fc580000440000000000ffbfd000008,
              0x02209341893fe8de8000526b6000001f2000020033efae0000000037e0010000
            ],
          freelyPackedNat%[
              0x60270e3fcfdfff6ff595f2fecc84000000000000000000000,
              0x0001a8fe3e2700000000000000038ba200000000000000000000000000000000,
              0x00db6cbc56c00000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x41ac0418000000000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x22000,
            0x0000000000100000000000000000000000000000000000240000000000000840,
            0x0000000000000000000000000000000000010000000000000000000000004001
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

/-- Chunk 1 of the table `candidate22Natural38PackedB000`. -/
private def candidate22Natural38PackedB000Chunk1 : BitPlane.Signed :=
  ⟨[],
        [freelyPackedNat%[
            0x1bfffbbf,
            0xdcfcf7fffffffffffffffffffffffffffffffffffffffffffffff8ffb3ffff7f,
            0xffffd274c59f2ed182287af0cbfff0556e4a401ffffffffefffff283b38cfff9,
            0x3ffffffffffffffffffffffffffffbf6188fff7fffffffffffffffd0029dfff7
          ],
          freelyPackedNat%[
              0x1694e1d6,
              0x13f8fda84a4317c0476abb04c309a7e9a136027982bf7907e8f66c3c7cdecf74,
              0x02e17b0053da45870444e64b7c458f4540eaec6830fa86f771312ea29956332f,
              0xa5b8394620fde3c43c5d47b456054cc9683fddcd353bcfa2dafdd7d5ea6ca304
            ],
          freelyPackedNat%[
              0x15dc8104,
              0x389ce9b31b3dbbf93cf56e72a2417b93e89a772ce4c0bdcabaef49a295ff87e0,
              0xe09832f0558417d1e6d4946d8aaa8878a5acb6a44bf7568a2469abd3394b8815,
              0xaa9f08527c3d791c7fc02902812140211e2b4b6cb0a4f52505910a20c3007828
            ],
          freelyPackedNat%[
              0x1f57a750,
              0x1f9b6ae065915d3fdf77fd20489daf44c20eb561769bd4a061981c4217faa4a3,
              0x1f9c112b887c3bac1de709e00116f01bd177d74781830bffcb947cb9f5ab06c3,
              0x43b88fc64d587f128376fd9ca81bf712134a20a0031858d8a0a68212360110ca
            ],
          freelyPackedNat%[
              0x3e01827,
              0x90004510e868a04557efcfbb9910ad40a72cce51d83b0817e2c5054d01250408,
              0x80028b73e6099f22bb48113402aa6b99d0725910459a907c000880c29fe28820,
              0x0018f3080887c9e320002a20d6040045d38000023c8a2c80000920108310b30c
            ],
          freelyPackedNat%[
              0x35,
              0xa00100040000004571df069bce63400bda31d4d6ee40010b9400045602000000,
              0x00033b83627c202210b00000000013a551366a8005bc60000000014a02100000,
              0x0261d43bb30729a94000026397e00012c4000000010ad160000000200000de30
            ],
          freelyPackedNat%[
              0x2000003bc8250c35048a34625d277d83337bf52600000020000000000,
              0x00021315c1d0dc114000040000007458ae080000020000000000080400000000,
              0x02e29bc3a818160000006d9400000000000000000c5000000000000800000000
            ],
          freelyPackedNat%[
              0x3ba51ab24273208190024800000000000000000000000000000,
              0x0000440000000000000000000000000000000000000000000000000000000000,
              0x0104000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 2 of the table `candidate22Natural38PackedB000`. -/
private def candidate22Natural38PackedB000Chunk2 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x10800000000,
          0x0000001000200000000000008000010000000000000000000000000080000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ],
          freelyPackedNat%[
              0x10040000050010045110501004400444514101100050000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x02a80a0000802002208000000000000000000000001111140008000000000000
            ],
          freelyPackedNat%[
              0x1000100000000000000100000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0200000000000000000000000000000000000000000000040000000000000000
            ],
          freelyPackedNat%[
              0x220000000000080080000000001000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x270043d,
            0xdb03b00000000000000000000000000000000000000000000000804778001740,
            0x0002bdcd749e7790af79834f740396b2b7f46ba800000001000204e73bd8400c,
            0xd000000000000000000000000000041ee57001bc400000000000103779e00009
          ],
          freelyPackedNat%[
              0x1d893880,
              0x24a50d0d4550b5555055455104450545511551110414544555050e20036c280a,
              0xd26902040350802d048268b1008408050a1b10534aaaa8aa5559990000a68a53,
              0xa802a0aaaa2a8aa88a0d4a1dcc8cf3a10a0210021544444195a2898004155554
            ],
          freelyPackedNat%[
              0x10000,
              0x00a0024002202803004802080200002c2882023022248a008022400000028030,
              0x0010000000000000000068000010000000000004000600542804000800000960,
              0x0001048521601854084c3132333210c000034c000b008820021400800000caa2
            ],
          freelyPackedNat%[
              0x10000000,
              0x0000040020000000002000000000800000000880000000000200000002002000,
              0x2108000000000000000000000100000000000000410010740000000000000000,
              0x0000000000000100015444c5c0c4000000000000800000000000000000005514
            ],
          freelyPackedNat%[
              0x2900000,
              0x0000000000000000000000000000000000000000000000200000000000000000,
              0x000000000000004000000ec80c48000000000000000000000000000000010040
            ],
          0x100000000000000000000000000000000000006000]⟩

/-- Chunk 3 of the table `candidate22Natural38PackedB000`. -/
private def candidate22Natural38PackedB000Chunk3 : BitPlane.Signed :=
  ⟨[],
        [freelyPackedNat%[
            0x7f004ff,
            0xff03f8000000000000000000000000000000000000000000000187fffc001fc0,
            0x0003ffffffffffffffff87fffc03fffffffffff80000000100030fffffffc00f,
            0xf000000000000000000000000000061ffff003fc400000000000303fffe00009
          ],
          freelyPackedNat%[
              0x80000,
              0x00000007fffc03fffffffffffffffffffffffffffffffffffff8000000000003,
              0x000000000000000000000000000000000000000007fffc000ff0000000000000,
              0x03ffffffffffffffff80000000000000000000003fffffff003fc00000000000
            ]]⟩

private def candidate22Natural38PackedB000 : BitPlane.InitialBatch :=
  ⟨
   ⟨candidate22Natural38PackedB000Chunk0, candidate22Natural38PackedB000Chunk1,
    candidate22Natural38PackedB000Chunk2, candidate22Natural38PackedB000Chunk3⟩,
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
    [⟨0x20000, [false, true, false, true]⟩]⟩

private theorem candidate22Natural38PackedB000_checked :
    candidate22Natural38PackedB000.check candidate22Natural38PackedCoeff
        candidate22Natural38PackedStep =
      true :=
  by decide +kernel

private def candidate22Natural38PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate22Natural38PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate22Natural38PackedWhich (r : Fin 588) : Fin 1 :=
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

private def candidate22Natural38PackedStart (r : Fin 588) : ℕ :=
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

private theorem candidate22Natural38PackedChecks :
    ∀ j,
      (candidate22Natural38PackedBatches j).check candidate22Natural38PackedCoeff
          candidate22Natural38PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate22Natural38PackedB000_checked

private def candidate22Natural38PackedRow (r : Fin 588) : Prop :=
  BitPlane.rangeCheck 1 588 (candidate22Natural38PackedTail.cost r) r.val
        (candidate22Natural38PackedStart r)
        (candidate22Natural38PackedBatches (candidate22Natural38PackedWhich r)).edges
        (candidate22Natural38PackedBatches (candidate22Natural38PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 588)

private instance (r : Fin 588) : Decidable (candidate22Natural38PackedRow r) := by
  unfold candidate22Natural38PackedRow; infer_instance

private theorem candidate22Natural38PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 588, candidate22Natural38PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural38PackedRows001 :
    ∀ t : Fin 128,
      ∀ h : 128 + t.val < 588, candidate22Natural38PackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural38PackedRows002 :
    ∀ t : Fin 128,
      ∀ h : 256 + t.val < 588, candidate22Natural38PackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural38PackedRows003 :
    ∀ t : Fin 128,
      ∀ h : 384 + t.val < 588, candidate22Natural38PackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural38PackedRows004 :
    ∀ t : Fin 128,
      ∀ h : 512 + t.val < 588, candidate22Natural38PackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural38PackedCover (r : Fin 588) :
    candidate22Natural38PackedRow r :=
  by
  let b : Fin 5 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 5,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 588,
          candidate22Natural38PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate22Natural38PackedRows000
    · exact candidate22Natural38PackedRows001
    · exact candidate22Natural38PackedRows002
    · exact candidate22Natural38PackedRows003
    · exact candidate22Natural38PackedRows004
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate22Natural38Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate22Natural38Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate22Natural38PackedTail.universal_of_bitplane_sf_rows_comp
      candidate22Natural38PackedCoeff (by decide +kernel)
      candidate22Natural38PackedBatches candidate22Natural38PackedStep (by decide)
      candidate22Natural38PackedChecks candidate22Natural38PackedWhich
      candidate22Natural38PackedStart candidate22Natural38PackedCover _ hc f hf
  have admissible :
    ∀ j, (candidate22Natural38PackedBatches j).admissibleExceptions = true := by
    decide +kernel
  intro j e he
  exact BitPlane.InitialBatch.admissibleExceptions_sound (admissible j) he

end Freely290
