/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate22Natural43Core
public import LeanPool.Freely290.BitPlaneSquarefreeRows

/-! # Candidate 22 natural 43 packed

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

private def candidate22Natural43PackedTail :=
  candidate22Natural43Tail.toPeriodicShiftTail

private def candidate22Natural43PackedCoeff : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 7, 0, -2, -1, -2, -1, -1⟩

private def candidate22Natural43PackedStep : List Bool :=
  [false, false, true, true, false, false, true, false, false, true]

/-- Chunk 0 of the table `candidate22Natural43PackedB000`. -/
private def candidate22Natural43PackedB000Chunk0 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
      0x3b6afdefff3333760ace93d33804,
      0xeee75029106e57848bc4516c182bd90f1e6e9a2679558e9bc916799339986bfc,
      0x200000000345ea28cf8f5cc6799d899f84c5438c1205a8b6d5110ded4e838de9,
      0x280ffffcc033ccb556f69b148c0989999fc27b27c927081305da990638c971fe
    ],
          freelyPackedNat%[
              0x9eb272e98987a167dce535769972,
              0x472c8269dac9940ced6a7e79b53b6c72bc357c095afc09c3f856e2f7e524cf90,
              0x92aa8aaaa80686b928202c05328583d450cd730b58598839a46d20500c826029,
              0x278eb241220141ab2e4e4e99ad66a3c06a78e0ec082021905384fc948523a4d4
            ],
          freelyPackedNat%[
              0xe19139524732b96efa0fd0769c1,
              0xb88c21830b3310b947a540c26d19d77b42337a44e7d995b33813869bb0e53d2a,
              0x62094eca0b427f2d236c27d424192c38e0dac163d809e57fb1dba79460f807c1,
              0x9c273e982200c858f89a5a180e4d62e5f79a98f9f4e953b8bc4ff45df0116540
            ],
          freelyPackedNat%[
              0xa043a5a3b36aaa78a92d28ca553,
              0xa4edff3eb6ff07ea690b3fce8e23ab8fef882985334607d058568084d4f16752,
              0x5035ce4104e582085dada9409b9ada4e440db4c4c6cfb1841cc319a68c68de6a,
              0x0988ccd88001feceef3b8575a0b93c11744f6f28bbe3c18b89453b80342c40dc
            ],
          freelyPackedNat%[
              0x3eb68aa34e6be8fbbbe74ed09e5c,
              0x163c72f531e81790a47bd81fb12ea25f782e3e6259d029739015676f7b570c93,
              0x9a890eaa8805a820ecb60e6215331554031ee2f08a053bc6775408f8158f0a54,
              0xb9032610802afd06d06b471a2a801554144f388aed2f0d0012e743ed867145e2
            ],
          freelyPackedNat%[
              0x82b3cc2370000020f40780000d3e,
              0xcd080c3df778b767129b5b7df288180abdb0771000003c03e000146580001013,
              0xe2a28a20a00345a5fa40ad800003e000740d00f000179d9dd00009feeca08020,
              0xb60ae24032007d45007407e0000160001c0ff9558b2f8b820f0803f0003e0980
            ],
          freelyPackedNat%[
              0x2bbe7dc000002dc000800000420,
              0x14878f9d73fef1ffffe62c82da465b1ed74f000001ffc00400001a9000001fec,
              0x0621d5440051410cf5f95000000400003be00000000f4c2450028bfef35003df,
              0x400510000000ffdbff80000000020000578248a1a323de59a00ffc0000800000
            ],
          freelyPackedNat%[
              0x140000000000000000000000420,
              0x548c82bdf2f9aebe7875367d24b1a4a000000000000000000000000000000000,
              0x00000000000caa020000000000000000000000000028d1db8dfd740000000000,
              0x000000000000000000000000000000006bdd975c54d000000000000000000000
            ],
          freelyPackedNat%[
              0x9cf,
              0xab70704208000000000000000000000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0x88000000000000,
            0x0000000000000040000000000000000000000000210000000000000000000000,
            0x0010000000000000000000004000000000000000000000040000000000000000
          ],
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000000000000000000000000000208000000000000,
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

/-- Chunk 1 of the table `candidate22Natural43PackedB000`. -/
private def candidate22Natural43PackedB000Chunk1 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x2d19c8d000000000000000030e,
          0xd0edbda6346409ab7831dc9462f4a4898b6b63c01800000000000ac638000000,
          0x0000000000000000000000000003b80600000000000000000000000000000360,
          0xb7800000000000000000000000012a0035a3d1b736cd0895f270000000000000
        ],
          freelyPackedNat%[
              0x2c09001000011492007000020a,
              0x90c11c8024640923183184042244a081010b01c01096498400000802180010e4,
              0x6800000000842040000000000000308201045040002484805a54120020803260,
              0x900000000000b604512082100005280004821111368d0085a010d09400580000
            ],
          freelyPackedNat%[
              0x800c000000114920820000106,
              0xc060ad24240000a84811400060f020098b49634010046080000002c620000ae0,
              0x000000000014200d108000000000100201061040000108811064120030021220,
              0xb40000000000a20c180002800001080000000015320d0014f020840000180008
            ],
          freelyPackedNat%[
              0x119c080000008880010000300,
              0x002881a2302400283021501460e00488812941c00010a0050004004000000880,
              0x10000000009da10c020100000000008017688021000308005025220000804240,
              0x8400000000000004022200b0000120002521c1b400810815b260001000480008
            ],
          freelyPackedNat%[
              0x4084040000002080060000200,
              0x50c80d82342009010031981400000089026120800006200000000a8420000860,
              0x000000000084a00500010000000280000e60c000002604004238210004006320,
              0xa00000000000042c880002800001080010018103204c00054000210000000008
            ],
          freelyPackedNat%[
              0x21090080000002000000000102,
              0x40200d80344400002001181042e4040082604000008800000000084200000200,
              0x000000000090004410880000000000000c02000000270c010228010014820120,
              0x000000000000300c00000000000000003402c0a2100000145000800000400000
            ],
          freelyPackedNat%[
              0xc100000000100000000000200,
              0x0041008400000088481008004254000108000000000000000000000000000000,
              0x000000000099014902000000000000000000000000278c005a00020000000000,
              0x00000000000082a00000000000000000340240a3220c00800000000000000000
            ],
          freelyPackedNat%[
              0x200,
              0x508d8d20040409010000c0800000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000200000000000000000000000000000
            ]],
        [freelyPackedNat%[
            0xf3d2e6372ffffc0000f00fcffcf1,
            0x2f124259cb9bf65487ce236b9d0b5b7674949c3fe600007807f9f539c7ffe000,
            0x07ffffffff0000000000001fe7fc477980000f00ffc000000000000000000c9f,
            0x487fffffffff000000007803ff3ad5ffca5c2e48c932f76a0d800001ff007ff6
          ],
          freelyPackedNat%[
              0xc090a6222525c88025940f9b5821,
              0x2f024241888bc60405ca23699d0a497234101c38a620006807b1a1314017000a,
              0x06dc8cd4ec0006a028202e423830053840012284cc8872460102c89b437d8409,
              0x004972de80a9481220143403f71281b5ca182a480820212a018408017b845504
            ],
          freelyPackedNat%[
              0x64822635290e8040451209d36c90,
              0x041200484b10060402400043000a01061494082dc721064a27e111100704c509,
              0x87fd592b42405400a9162c55544c451100002a8220484340848000c148508800,
              0x0846ed802428095104580842d288400b4a4802088020712a01040a2ab4044020
            ],
          freelyPackedNat%[
              0x599280360bd4e840005589a5c800,
              0x2f0002490a0af65082862368050a08127410900ae16002184eab053140fce102,
              0x006113fb2160102020064008af804760a08007041b007164a102c8250a2c0019,
              0x087c870b437e09500048450a8802d14102082a400100054001890240148008c2
            ],
          freelyPackedNat%[
              0x21102003008816e12024002a20f0,
              0x2900421880091040850e204a09031320401494050501020201405508c4000101,
              0x04de6290122242200526c01540400001009108862090003ca082801e0900009a,
              0x080a082000800150045c14400020500008402c400100a5420084020920002104
            ],
          freelyPackedNat%[
              0x280602000000221400000000081,
              0x0400020041824604004600439909404040108800002010000000052800000010,
              0x032159bb406214908516a200000000000010000800001038258048400a2d0080,
              0x000eed803c0040122000000000008000001420084932874a0c02000000000030
            ],
          freelyPackedNat%[
              0xd1,
              0x261202194290a610000202229d0a5b5420800000000000000000000000000000,
              0x05de2000006254b0080000000000000040000000000000662002800100000000,
              0x0010000000000000000000000000000008502e00880070200000000000000000
            ],
          freelyPackedNat%[
              0x430,
              0x0002000081035040878801000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000001022000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]]⟩

/-- Chunk 2 of the table `candidate22Natural43PackedB000`. -/
private def candidate22Natural43PackedB000Chunk2 : BitPlane.Signed :=
  ⟨[freelyPackedNat%[
          0x800240000200000000000004,
          0x4000200000001080080000003000000000000200000000000000000000000000,
          0x000000000080a010000000400000000010400000000001000040004000000000,
          0x0000000000004000200000000000000000000200004000000000000000000000
        ],
          freelyPackedNat%[
              0x4000000001000000000000101000000000000000000000000000000000000000,
              0x0000000000000000000000000004000000000000000800000000005000000000,
              0x0000000000000000000000000000000000000008000000000000000000000000
            ]],
        [freelyPackedNat%[
            0xdcc39ec800000936906b0100b28,
            0x16a996719cbd8d67475ef22d8778dad7b9aad98009359f07b0060ed47800171c,
            0xf800000000390f22d6f795a01001e0860a37308f00251ced7b0afa8b0f76521d,
            0xed0000000000b3bd4f7886740087de00269ee5e1ec3b5651bd9fd8de00358208
          ],
          freelyPackedNat%[
              0x523246112e125c6896a94a6a1480,
              0x2912488820426218b08109020805052842542465b40a40884b08412a06934861,
              0x04bdaf278d46404109084a0423481929050849302942201284950000d001a922,
              0x12955556919e0c42900369888460012b516008121280a90642402500aac82554
            ],
          freelyPackedNat%[
              0x2b0000000000a048000,
              0x0000000c000000000000000000000000040000014200004000a1800000008000,
              0x05adbfbf9d000000000000008400001080800000258000000000000200000000,
              0x004dd5762642000000003000d3000004040000000000000000000001060040a2
            ],
          freelyPackedNat%[
              0x4000000000000000000000080000,
              0x0000000000000000000000000000000000000000000000000008000001084000,
              0x0242404060000000000000080040000000000000000000000000000000000000,
              0x00422a8a18800000000000000008000000000000000000000000000000000114
            ],
          freelyPackedNat%[
              0x400000000000000,
              0x01003a9810000000000000000000000000000000000000000000000000000000,
              0x0008c02009000000000000000000000000000000000000000000000000000040
            ],
          freelyPackedNat%[
              0x10000000000000000000000000000000000000000000000000000000000000,
              0x0010000000000000000000000000000000000000000000000000000000000000
            ]]⟩

private def candidate22Natural43PackedB000 : BitPlane.InitialBatch :=
  ⟨⟨candidate22Natural43PackedB000Chunk0, candidate22Natural43PackedB000Chunk1,
    candidate22Natural43PackedB000Chunk2,
      ⟨[],
        [freelyPackedNat%[
            0xffffffffc0003ffff0ff0300fff,
            0xffffffffffffffffffffffffffffffffffffffe019ffff87f8061ffff8001fff,
            0xf800000000ffffffffffffe01807f8867ffff0ff003ffffffffffffffffff3ff,
            0xff8000000000ffffffff87fc00c7fe007ffffffffffffffffffffffe00ff8209
          ]]⟩⟩,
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
    []⟩

private theorem candidate22Natural43PackedB000_checked :
    candidate22Natural43PackedB000.check candidate22Natural43PackedCoeff
        candidate22Natural43PackedStep =
      true :=
  by decide +kernel

private def candidate22Natural43PackedBatches (r : Fin 1) : BitPlane.InitialBatch :=
  (![candidate22Natural43PackedB000] : Fin 1 → BitPlane.InitialBatch) r

private def candidate22Natural43PackedWhich (r : Fin 588) : Fin 1 :=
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

private def candidate22Natural43PackedStart (r : Fin 588) : ℕ :=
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

private theorem candidate22Natural43PackedChecks :
    ∀ j,
      (candidate22Natural43PackedBatches j).check candidate22Natural43PackedCoeff
          candidate22Natural43PackedStep =
        true :=
  by
  intro j
  fin_cases j
  · exact candidate22Natural43PackedB000_checked

private def candidate22Natural43PackedRow (r : Fin 588) : Prop :=
  BitPlane.rangeCheck 1 588 (candidate22Natural43PackedTail.cost r) r.val
        (candidate22Natural43PackedStart r)
        (candidate22Natural43PackedBatches (candidate22Natural43PackedWhich r)).edges
        (candidate22Natural43PackedBatches (candidate22Natural43PackedWhich r)).target =
      true ∨
    ¬Squarefree (Nat.gcd r.val 588)

private instance (r : Fin 588) : Decidable (candidate22Natural43PackedRow r) := by
  unfold candidate22Natural43PackedRow; infer_instance

private theorem candidate22Natural43PackedRows000 :
    ∀ t : Fin 128, ∀ h : 0 + t.val < 588, candidate22Natural43PackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural43PackedRows001 :
    ∀ t : Fin 128,
      ∀ h : 128 + t.val < 588, candidate22Natural43PackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural43PackedRows002 :
    ∀ t : Fin 128,
      ∀ h : 256 + t.val < 588, candidate22Natural43PackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural43PackedRows003 :
    ∀ t : Fin 128,
      ∀ h : 384 + t.val < 588, candidate22Natural43PackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural43PackedRows004 :
    ∀ t : Fin 128,
      ∀ h : 512 + t.val < 588, candidate22Natural43PackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate22Natural43PackedCover (r : Fin 588) :
    candidate22Natural43PackedRow r :=
  by
  let b : Fin 5 := ⟨r.val / 128, by omega⟩
  let t : Fin 128 := ⟨r.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : 128 * b.val + t.val = r.val := by dsimp [b, t]; omega
  have allRows :
    ∀ k : Fin 5,
      ∀ t : Fin 128,
        ∀ h : 128 * k.val + t.val < 588,
          candidate22Natural43PackedRow ⟨128 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate22Natural43PackedRows000
    · exact candidate22Natural43PackedRows001
    · exact candidate22Natural43PackedRows002
    · exact candidate22Natural43PackedRows003
    · exact candidate22Natural43PackedRows004
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate22Natural43Packed_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate22Natural43Matrix.toQuadraticForm') : Universal Q :=
  by
  apply
    candidate22Natural43PackedTail.universal_of_bitplane_sf_rows_comp
      candidate22Natural43PackedCoeff (by decide +kernel)
      candidate22Natural43PackedBatches candidate22Natural43PackedStep (by decide)
      candidate22Natural43PackedChecks candidate22Natural43PackedWhich
      candidate22Natural43PackedStart candidate22Natural43PackedCover _ hc f hf
  have noEx : ∀ j, (candidate22Natural43PackedBatches j).exceptions = [] := by
    decide +kernel
  intro j e he
  rw [noEx j] at he
  contradiction

end Freely290
