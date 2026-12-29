/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R07Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R07.PosX
/-- Packed bitset 0 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask0 : Nat := sunMask% [
  "2f84cfffffffe0a44fffffffa9fcdf20865f208ccfacecdf60fe4f2f9f6ff19c4f60a6ef64f44fffffff20",
  "846f35955fa0ac5ff284g110/0f046f24f46f44242fafaeaf05043f1f9f3f0f0c2f9dbdbfffffff6f456ff",
  "544ff541f2f04042f44f5ff04246f1f173fb51d3ff4647f2f2f7f00068fc0a60fabaeaf03061f41060f8fa",
  "e8f88ae9fffffff0f076ff1064f500f6f00f61f06070f0f460f9fff9fc4fecff5061f0f0fcf040f8f4426a",
  "fffffff152fdf9c8c8f040c8faeaebf44fc8f1f15g14/04058f262faf04f4af95f59f8c2c8ff4fd9ffffff",
  "ff80f0ff82f0ffffffffdf61ffa0e0ff91f1ffceedffcffffff0f2ff996fffccefff8060fff171ffffffff",
  "f373ffafe8ffc477fff266ff2662fff363fffaeaff366fff7373ffaaeaffaaffffafeafff272ff326fff33",
  "73ff2262ff6272ff2262ff7373ff22e2ffaaebf6f66fff226ff62f6ffabaeff3b37ff2a26ff222ffffffff",
  "f62feffafaffffbaeff6667fff226ff2637ff6666ff37b7fffffffff22fff2f2f4f22a40fe2662fabafaf6",
  "f6f5fffffff222c2feaacbf62fc0fafafffffffff62642f22268faeaf8f33751fffffffaf2c0ff2341ffff",
  "fff00fc5f403d4ffbaeff0f0c5f001c4f400c5f88eeff40fc4f8f0d6ff10c4f4f0c6f001c4f440f4f000cf",
  "f159d5f800c4ff88cdfffcecf8cec8fdffd9fabeeaf89fc9fcfccffffffffc8ee9fc8fcff8fcdaff9dfffc",
  "cccaf88cc8f8cef8f88cd8ffdfd9f88ce9fffffff0f146f889c8f40340fffffff01941f08140f405d8f88b",
  "cff51fd1f0f172ff51f4f40142fca9c8f16150f00149f151d1fd01c0ffc9d9f0ff44f18fc0f4cf40fabfeb",
  "ffdf45f08fc0f08fc0f88fc9f5dfc4ffff5affdf44f49f42f08f42f0cf52fffffff1df53f88fc4ffff51f0",
  "f1f4fffffffc8bf8fabbfff011f9f215f8f405f0f88bf9f40ff0f8f1f2fff1f4f401f6f2a3f2g13/373fff",
  "a23f2ff01f1f5f466f18060f58260fbbafff9d16bf1f06ff584e4f98ae9f5cfecffffffff9274f5c4f6f18",
  "060f1c0f0f1a068f3f373f980e0ff8061f8ff44f88fc8f62f62fabfeaf01f41fffffff1ffdff8afcff4ffc",
  "2f3ff72ffdfccf4ff42ffffffff4f5ff11ff1f55f51f80fc2ff0f43f0f8fff0ff4ffc82cffabaeff898cff",
  "0806ff280cff88afff48fdfffffffff9f5ff4f84ff0824ff0c05ff0804ff1fd5ff8c0cfffc04ffffffff99",
  "9d9fd9bd9fffffff999d9f999d9fffffffb9bdffd9fd9fbf9dbffdddffd99dffffffff9ddd9f999d9f9d9d",
  "9f999dbff99d9f4fc4ff44c44fd5f55fefeeef65cc5f56cf4f4fec4fccecdf6cfc4f4fc56ff5d55f66e66f",
  "44c47f44c54g13/d5ddfff4c45fafaeef888c8fc8ae8g14/8cc8fc89c8fffffffc8fc8fcfcdeffdcccfeaa",
  "eef888c8f8c8d8f99fd9f9dfd9f888c8ff98cbf3f85ef00058f403f8fafaeaff1059ff8048f008c8ff8ff9",
  "fffffff0f0faff105cf4f04af0104af24258f00848f15179fa23eaff004ff2f266f00444f46644fafaeef0",
  "f045f00055f000c4ffffcdf40fc4f0f456ff104cf44c46f080c4f04054fffffff9d9ddfa22e7ff1155f0f0",
  "44fffffff40242fabfeaf0104ff8f8caf0f2c4f8fec9f40fcff8f8dfff1045f41042f40040f05050f22266",
  "f37373f880c0ffcc4df0ffc4f88ff8f40fc1fabfeaf01fc1f31ff1f00fc0f88fc9fc8fe8f0ffdfff1fc4f4",
  "0fc6f00fc0f44fd4ff0fc0f15ff1f80fd0ff2fc1f0f144f1f171fc4340fabbeef01141f021f0f0f1c0f88b",
  "c9f40fc4f8f9ffff11c4fe2142f00340f04550f21144fbf37ff911d1ff5543fff044ffa372ff4240ffbaeb",
  "ffdecdffa262ff00c0ffffffff0fc0ffff52ff544fffffffff4444ff62f3ff1f40ff5d73ff0fc0ff0041f2",
  "f266f22262f62263fefeeefffffff37373f622e2fffffff72fe2f2fa72ff32e6fe2262f67666f2f2f2f222",
  "62f37373fa22e2ff22f3f0f44ff00f42f40640fabeeaff14c1f51571f02cf0f88fc9f41ff0f0f572ff1444",
  "f61442f0f640f04450f00551f1dd5ff884c0ff0441f0f154f04040fffffffabaeaf09061f222e2f800c0fa",
  "aeebfffffff8f8daff51f4f40052f988c8fffffff44644f95f51fc44c4ff0ff9ffff44ff0f40ff8340ffba",
  "eafff263ff0042ff00cfff8fcdfffffffff472ff1044ff00f6ff0840ffdfddff024ffff153ff44c4ffffff",
  "f"]

/-- Packed bitset 1 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask1 : Nat := sunMask% [
  "2f844fffffff60a44fffffffa9fcdf20845f208c4fa8acdf60fc4f2f8f6ff1844f60846f64f44fffffff20",
  "844f35955fa08c5ff084g110/0f046f04f42f44242fafaeaf05043f1f1f3f0f0c2f9dbdbfffffff4f456ff",
  "544ff440f2f04042f44f5ff04042f1f153f951d3ff4447f2f2f7f00060f40260fabaeaf01061f00060f8f8",
  "e8f88ae9fffffff0f072ff1064f400f2f00f61f04070f0f060f9dff9fc4fe4ff0061f0f0fcf040f8f44248",
  "fffffff050f9f8c8c8f040c8faeaebf44fc8f1f15g14/04058f262faf04f48f15f59f840c8ff4f59ffffff",
  "ff80f0ff82f0ffffffff9f61ff8060ff91f1ffceedffcffffff0f2ff906fffccefff8060fff171ffffffff",
  "f373ff8fe0ffc475fff266ff2262fff263fffaeaff326fff3373ffaaeaffaaffffafeafff272ff326fff33",
  "73ff2262ff6272ff2262ff7373ff22e2ffaaebf6f66fff226ff62f6ffabaeff3337ff2226ff222ffffffff",
  "f62feffafaffffbaeff6667fff226ff2627ff6666ff3737fffffffff22fff2f2f4f22240f62240fabaeaf6",
  "f6f5fffffff222c0faaac9f62fc0fafafffffffff62242f22240faead8f33351fffffffaf2c0ff2241ffff",
  "fff00fc5f402c4ffbaeff0f0c5f000c4f000c5f88acff40fc4f0f0d6ff10c4f4f0c6f000c4f040d4f000cf",
  "f151d5f800c4ff88cdfffcccf88cc8fdffd9fabeeaf89fc9f8fccffffffff88ec9fc8fcff8fcdaff9dfffc",
  "8ccaf88cc8f8ccf8f88cd8ffdfd9f88cc9fffffff0f144f889c8f40340fffffff01141f00140f001d0f88b",
  "cff51fd1f0f152ff11f4f40142f889c8f04150f00141f15151f801c0ff89d9f0ff44f08f40f48f40fabfeb",
  "ffdf45f08f40f08fc0f88fc9f4cfc4ffff52ff9f44f48f42f08f40f0cf50fffffff1df51f88fc0ffff51f0",
  "f1f4fffffffc8bf8fabbfff011f1f001f0f001f0f88bf9f40ff0f0f1f2fff1f4f401f2f223f2g13/373fff",
  "a23f2ff01f1f5f464f18060f58260fbbaeff19061f1f06ff180e0f98ae9f5cfe4ffffffff9074f5c4f6f18",
  "060f1c070f18060f3f373f980e0ff8061f0ff44f88fc8f62f62fabfeaf01f41fffffff1ffdff88fcff4ffc",
  "0f2ff72ff9fccf4ff42ffffffff4f5ff11ff1f15f51f80fc0ff0f41f0f0fff0ff4ff4824ffabaeff898cff",
  "0804ff080cff88afff48fdfffffffff9f5ff4f04ff0804ff0c05ff0804ff1f15ff880cfff804ffffffff99",
  "9d9fd9bd9fffffff999d9f999d9fffffff99bdffd9fd9f9f9dbffdddffd99dbfffffff9d9d9f999d9f9d9d",
  "9f999d9ff99d9f4fc4ff44c44f55f55fefeeef45c45f44cf4f4fcc4fccecdf44fc4f4fc56ff5d55f66e66f",
  "44c45f44c54g13/d5ddfff4c45fafaeef888c8fc8ac8g14/88c8f888c8fffffffc8fc8fcfcdeffdcccfeaa",
  "eaf888c8f8c8d8f99fd9f9dfd9f888c8ff88c9f0f04cf00048f402f8fafaeaff1049ff0048f000c8ff8ff9",
  "fffffff0f0faff105cf4f04af00048f04058f00048f15159fa22eaff004ff2f266f00044f44644fabaeef0",
  "f045f00055f000c4ffffcdf40fc4f0f056ff1044f44446f00044f04054fffffff9d9ddfa22e7ff1155f0f0",
  "44fffffff40240fabfeaf0104ff8f8c8f0f0c0f8fac9f40fcff8f8dfff1045f40042f00040f04050f22262",
  "f37373f800c0ff4445f0ffc4f88ff8f40fc1fabfeaf01fc1f11ff1f00fc0f88fc9fc8fc8f0ffdfff1fc4f4",
  "0fc2f00fc0f44fd4ff0fc0f15fd1f80fd0ff0fc1f0f144f1f151f40340fabbeaf01141f001f0f0f1c0f88b",
  "c9f40fc0f8f9ffff1144f40142f00140f04150f00140f3f37ff911d1ff0141fff044ff2262ff0240ffbaeb",
  "ffdccdff2262ff00c0ffffffff0fc0ffff52ff104fffffffff4444ff62f3ff0f40ff5151ff0fc0ff0041f2",
  "f266f22262f62263fefeeefffffff33373f222e2fffffff62fe2f2f272ff3266f62262f66666f2f2f2f222",
  "62f37373fa22e2ff22f3f0f44ff00f40f40640fabeeaff1441f11551f004f0f88fc9f40ff0f0f452ff1444",
  "f40442f0f440f04450f00451f1555ff804c0ff0441f0f044f00040fffffffabaeaf01041f22262f000c0fa",
  "aaebfffffff8f8daff10f4f40052f888c8fffffff44444f15f51fc44c4ff0ff1ffff44ff0f40ff0240ffba",
  "eafff263ff0040ff00cfff8fc9fffffffff052ff1044ff00f2ff0040ffdfd9ff004ffff151ff44c4ffffff",
  "f"]

/-- Packed bitset 2 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask2 : Nat := sunMask% [
  "g28/dffdff5ffffffffdffdfffffffff9g11/bffffdff5fffffffffdf7ffffd5g123/2feffcfcg10/bfaff",
  "ffe3g14/dbdg11/dg15/d7f3ffefdfffc6f6fffff7g13/bfafff3ccfffffffffbg12/dcfffffffffbdeg21",
  "/7ecffffdg10/7fcg21/2fefef8c8g15/1d2fdffccfcfffffffaeefbfdfffffff1dg15/effbffffffffefe",
  "effdfd9g20/dg17/dffffffff5fffffbfffffdg11/3g17/3fffff3g11/3g15/2eeffeeeg16/6fffff7f7ff",
  "efefffeaffffffeffffff7fffffffffbffffe6ffffe3f2fff6fefff3f3g13/7ffefffeaeg10/bfffbf3fff",
  "feeg18/effffbfffffffff7fefffff6fffffffff7e6g29/ag28/efe6fffaeg10/bg10/eeefffeefeffeaff",
  "fffff7g26/efdg14/7ffe7ffefc4ffffeffbffeg20/7ffdfffeffeffeff4f7efffffffdg16/eeefaeeefff",
  "fffffafffefaffedg13/eeefdffffcfffffdg10/ddfffedfcfffffffeeefffffffdg13/7f7feg20/dffdff",
  "cfdcfffffefdcg14/7g14/effcf5e7d4f7c7ffffd7d7g19/1g15/bffdff5ffffdg11/d9ffffdg17/dfffcf",
  "f2g14/dfdg14/afbg15/afbfff9d9fdffdffcffeffeffcffdfdfffffff9fbfffffffeefffffeffag15/bg1",
  "23/afffefbg11/afffff6ffe3g13/affeffeffeffffffbfffffff6ffeg18/7fffff7g13/2fffff6ffeg14/",
  "afbfffffeefffffeffefefffeg17/efaeffff7fffaf2g135/efeeg14/efffffffcedfffff5ffffeffffedd",
  "g19/7ffeffffcg33/afaeefaeaeg27/efeag16/dffffffffeefeffffffffafafafddffffffffbg13/bfbff",
  "fbcddg10/bffffd9g10/efefffdg24/9cfffddfffbfbffffcdeffff9g123/3f3g15/bfffbf1d9g19/bfdff",
  "dffffbdffffffff7f9dffffff1g11/7fffbfbg19/ddg16/5g17/ddffdfdg17/7ffffffdff5f5ffd5ffdff7",
  "ffdg24/dfffffffffefffefffffffffdfcffffeafbdbf9ffffdg14/ef9cffffffcffddd9feddeeg21/bfef",
  "feg12/bg13/7fffff6g11/bg20/effcffeff3fffff6fffdfbg31/efffefffffffff7f7fffff6g11/bfffbf",
  "3fffffffffbeffff7f6f6f7f7f6e7f6fff3f3g13/3f6eff3g11/bfffffff6effff7ffffeffffbffeg10/7f",
  "ffffffff7feeffff6fff3e6ffffeg24/3g36/e6g25/6ffffffecfcfffffff5cfefffdfd5g20/cfeg12/eff",
  "ffffffc7ceffffffffcfcdfffffffff7g10/eeffffeefdffdfddffc6effff7g15/"]

/-- Packed bitset 3 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask3 : Nat := sunMask% [
  "g28/dfffff5g11/dfffffffffbg19/5g11/7g129/2feg39/bg29/7f3fffffffff7f6fffff7g13/bfbfff7g",
  "11/bg23/bg41/7g23/2fefefbfag15/1f2fdfffffcfffffffafffbfdfffffffbg19/bg11/efffff9g47/df",
  "ffffbfffffdg11/bg23/bg11/bg15/2feg21/6fffffff7fffffffffag13/7g15/6fffffbfafff7fffffbf3",
  "g37/bg59/7g31/eg35/ag11/bg23/ag137/efefbfefffffffffafffefafffdg13/efefdg29/cfffffffeff",
  "fffffffdg127/3g15/bfffffdg17/9g29/2g31/bfbg21/bfbfffffffefffffefffffdfffffffffbfbg17/a",
  "g15/bg123/efffefbg11/efffff7fffbg13/afffffefffffffffbg29/7g19/2fffff7g17/afbg15/efefff",
  "eg29/bg137/efeg15/efffffffffdfffffdfffffffffeg29/eg357/3f3g19/bf1fbg19/bfdfffffffbg19/",
  "1g55/5g17/dfffdg29/5fffffdfffff7g37/efffeg11/efffffafbfffbg29/efffffbfeg63/eg11/bg23/c",
  "fffffbfffffeg41/eg11/7fffff6g11/bg21/7f6fffffff7f7f7fff3f7g13/bfffff7g11/bfffffff6g15/",
  "bg13/7g17/efffbg31/3g71/efcfffffff5fffffffff5g35/eg11/eg21/7g25/dfff6fffff7g15/"]

/-- Packed bitset 4 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask4 : Nat := sunMask% [
  "g34/7g38/dff5g17/5g123/2ffffeg65/d7ffffefffffe7g21/bfbfffbeg10/bg48/efffffdg34/afefefb",
  "fag15/9f2g21/dg27/bg17/9g38/dg14/bg17/bg23/bg11/bg128/eag15/bf3g47/eg10/e7g29/ag28/eg2",
  "9/efffffeefffffag34/eg65/effeffeff6ffeg28/bfefffffffffafffffag51/cg17/dg15/7feg20/dg14",
  "/eg17/7g14/effdffe7f4ffc7ffffd7f7g19/bg15/bffdg47/cff2g14/dg16/afbg21/bfbg10/effefffff",
  "ffdfffffffffbg14/effag139/efffefbg11/ag29/efffffffffbg29/7g19/bg23/bfbg51/bfbg589/bf9f",
  "bg21/dg27/1g11/7fffffbg86/dff5fffff5ffdff7g37/efffeg17/eg25/efffffffffcffdff9ffdffeg26",
  "/eg32/eg11/bg20/effcfffffbfffffeg51/7f7fffff7g11/bg21/7fffff7f7ffe7f7fff3f3g15/6g23/6g",
  "47/eg106/eefcg14/dff5g45/7g49/dfff7fffff7g15/"]

/-- Packed bitset 5 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask5 : Nat := sunMask% [
  "g32/cf5fffffefffefdfffffefffffffff9f4fffbfffffff5fffffffffcf6fffdf7fffffffffcg111/1f0f",
  "7f2g11/afbfaf0f1fff1fdfbfffffff9fbfbfffffff6fffffff4fffff9fff0f4f2fffffff0f3f6f1f3f7ff",
  "fffffff6fff2f3fff0f5fffffffffafffafffffffcfdfcfffffff8fbfbfffffff9fbfefff5f4fff9fff0ff",
  "f1f8f9fff0f5f0g15/1fff2f7fff8fcg15/1f6fff9fcf8fbfffbfafefbfffffbf9f7g15/0fff9fffffff0f",
  "ffafffff9g47/2fffff3fffffdg11/2g17/6fffff9g11/3g15/2f7fff6g11/bfbfff6fffff7f7fffffafff",
  "afffffffafff2f3fff6g11/ef2fffafafff3f3fff3f3fffffffffefff7fffffff3g15/bfbfffffffffbg17",
  "/bg19/7fffbfbfff7f7g17/3fff3fffffag11/bfffefeg11/afff6fefffffefffefag17/3fffcfffffcf3f",
  "ff5g25/7g17/3fffff7g11/bg29/bg17/7g19/cfffafefffffffffafffffafffffefcfffffffffefefffef",
  "ffffafeg11/cfffefcfffffffffafcg21/6f1f7fef9g27/efffafefbfffffffff4f7f3fff5f4fffffffcfd",
  "f8fdf9f8f4f1fff7f1f1fffffffffbfff0fff5f3g23/afffffafff2fffff9g17/5fffffff4fff2f8g11/9g",
  "125/5fffff1f1fffffffffbfbfff9f1fff1f5fffffff7fdfbf9g15/3f7fffdfff1f5f1f9fffbfff1f9f3f3",
  "f3fffffffff9fff8fff5fdg11/ag23/8fffffcfffef3fffffffffdg19/9fff5fffff5g13/2fafff3g11/bf",
  "ffffafefff2g11/afefffeg19/afffff7g15/3g13/2fffffffff9fbg15/9f9fffdfff9fffffffbfbffffff",
  "fbfbfbfbfffdg15/9fdf9fdfff9f9f9f9fffffffffdfff6fcfff6fefffffffffefffffffcfff5fefcfffff",
  "ffcfefffefffefffefefffdfdfffffff4fcfffdfcg27/bfag29/cf8fffffafffffffdfffffdfefffffcfcf",
  "ffbfffbfefaf9f8f8f9fff9g15/8fffbfafff9fafffffffffbfffafffafffffef8fbfffafffffbfffffff9",
  "fafafffbfdfffafffffffefbfaf8f9fafff9fbfdfffffffffefffff6f7fff4g13/efffcfffff4f5fffffef",
  "ffffdfffffefff6f6fffffffffcfffff4fcfffcfcfffffffffdfdfffffffff5fff8f8fdg13/afffaf8f8ff",
  "fffffffefffef8fef9fcfffff8fafffffafffffafffcfcfafffffffafafefbfbfbfffffffffefff9fffffd",
  "g17/1fffff3fff1fbfff3fffffffdfffff1fffffffff5g11/1fdfffdfffff1f1g17/bfffffbg15/efaffff",
  "fefff2fafff2fffffbfefffffafffffffff6fffffffafffafafffbfafff6g27/bg13/bfffffffffef2ffff",
  "f6g11/afffffffffcg13/cfffafbfffff4fffdg11/9fffafbfff3f3fffffffffefffefffffffff7f3fefff",
  "2g11/af2fff2fffffefffbfff6f7f6fafbfaf6f7f6f3f3f3fffffffff3g29/6fffff7g23/7fffff6fffffe",
  "fffff6g29/6fffff1f5f3fag33/afefffffffff8fafefff1f4g19/4f6f4f9fff5g45/4feg21/6fefff5fcf",
  "ffcfffffcfcfffffdfff6fffff7g15/"]

/-- Packed bitset 6 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask6 : Nat := sunMask% [
  "g34/5fffffefffffdg21/bg17/dg129/3f2f7g19/0g17/9fbg29/6f2fffffff8fbfefff3f7fffffffff7ff",
  "fbfbg15/bg23/bfbg23/dg15/bfdg21/2f7fffffcg15/1f6fffffffcfffffbfafffbfffffbg23/9g11/aff",
  "fff9g47/7fffff3fffffdg11/bg17/6fffffbg11/3g15/2f7fffeg17/6fffffff7fffffafffbfffffffbff",
  "fff7g15/efffffbfafffbfbfffbf3g37/bg123/7g35/eg55/7g101/bfffffbg43/dfffffdg181/2fffff9g",
  "29/2g247/bfff7g13/bg23/bg41/bfffffffff7g13/2fag15/bfffffag17/efffffeg19/afffff7g29/7g1",
  "1/bg15/dfdfffffffdg21/bg21/9fdf9fffffbfffdfdg13/6feg15/efffffffcfffffffcfffffffcg31/cg",
  "33/bfag31/efffffag37/9f8f8fdfffbg367/5g51/5fdfffdg47/efafffffffff6fffff2fffffbg29/afff",
  "ffbfafffeg53/efffffeg11/bg23/cfffbfbfffffefffdg33/efffeg11/7fffff6g11/bfffff3fffffffff",
  "bfffff7f6fffffffefffefff3f7fffffffff7g29/7g29/7g47/7fffffff7g51/bg27/dfffffffff5g47/eg",
  "21/7g11/efffffefefffffdfffefffff7g15/"]

/-- Packed bitset 7 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask7 : Nat := sunMask% [
  "g34/5g29/5g153/4g21/5f5g27/7fffffff4fffffdfff6fff7fffffffefffff7fff7g31/eg35/dffffffff",
  "f5fffffff6fff5fdfffffefffdg21/7fffffdg15/5f7fffffffdfffffffeg11/dg17/cfffdfffffffeffff",
  "fffffdg47/7fffff7fffffdg11/7g17/7fffffdg11/7g15/ef7g21/6fffffff7g21/7f7fff6g13/7g15/7f",
  "7g21/7g123/eg11/eg39/dfffffdfffffdg347/7g31/efff7g23/7fffffff6fff7g147/7g17/dg13/7fdff",
  "fdg17/7fffdfff7fff7fffffffffdfdf7f7f7g17/7g49/7g33/dfffff5g15/eg21/eg17/eg25/eg21/7g14",
  "3/efffffffcg115/dg19/dfffffffcfdg23/dg21/eg23/eg63/dg257/5fffffffff7fffff7g13/dfffffff",
  "ffdg11/5fdfffdfffffdg43/efffffffff7fefff7g155/dg153/7g29/7g55/5g37/eg19/dg27/dfff5g69/",
  "7fffff5fdfffcfffffffdfffffdfffffffff7g15/"]

/-- Packed bitset 8 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask8 : Nat := sunMask% [
  "g34/5g187/6g11/efffff4f5g41/dfffffff7fffffffefffffffff7fffffffff7fffffffff5g11/eg23/cg",
  "41/eg25/7fffcfdg15/5f7g49/dfffffffefffffffffdg47/7fffff7fffffdg29/7g17/7g15/ef7fffeg17",
  "/efffffff7g41/7g17/7g161/7g35/dg361/7g33/7fffffdg29/7feg183/dg65/7g89/7g19/7g17/efffff",
  "7g11/efffffeg55/7g27/dfdfffffffdg43/dfdg29/cg15/efffffffcfff5fffdfffffffefffffefffffff",
  "eg85/dg21/eg23/cfdg27/efffdfeg17/eg29/eg11/eg17/eg25/7g29/dg11/dg11/7g17/dfffffdg11/dg",
  "127/dg17/5g23/dg27/5fdfffdg49/efffffefff7fffff7g43/eg57/7fffff7g35/dg15/dg149/7g29/7g4",
  "7/7fffff5f5g51/eg37/5g69/6g11/cg13/dfffefffff7g15/"]

/-- Packed bitset 9 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask9 : Nat := sunMask% [
  "g32/ef5fffffffffeg23/bfffffff5g11/6fffff7fffffffffeg111/1f0g21/1g17/9fbfbfffffff7g13/9",
  "fff0f4f2fffffff0f3f6g19/bf3fffff7fffffffffbfffeg11/dg21/bg15/7fff5fffffff7f7f6g19/2f7g",
  "21/1f6fffffcfffbfffffag13/7g85/6fffff3fffffdg11/3g17/6fffffbg11/3g121/7fffffff3g15/bfb",
  "g27/bg25/bfff7f7g17/3g25/eg29/eg23/eg11/7g43/7g85/dg15/bfffffbg29/bg13/dfffffdffffffff",
  "fbfdg21/ef9fffff9g33/efbfffffffffdf7f7g13/cfdfcfff9fdf4f1fffff5f5g17/7g31/efff6fffffbg",
  "25/6fff6fbg245/bg17/bg35/3g29/bfff7fffffdg13/2g17/bfffffag17/efeg23/afffff7g29/7g129/e",
  "fffffffcg25/eg19/dfcfffffdg351/9f9g21/9f9g27/9fbg11/bfffdfdfffffffffbfbfffffbg15/dg23/",
  "5g51/5fffffdfffff7g43/afffffffff2g11/bg29/afffffbfafff6g51/efafffffeg11/ag23/cfffbfbff",
  "fffeg15/9g137/7fffff7g23/7g55/5fffbg45/9fbg27/4fffffffff5g45/4feg21/7g11/cfffffcffffff",
  "fdfff7fffff7g15/"]

/-- Packed bitset 10 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask10 : Nat := sunMask% [
  "g25/dfffff5ff5ffffffffdffdfffffffffdg11/bffff5ff5ffffffffd9ffff5bf7g121/4f0f6ffcg16/4d",
  "g16/ddbfbg19/5f1fff5c4f2fecffff4c3f6fff1f7ffd9fffffffffbf3ffffc3fffffffffbg12/55ffffff",
  "fffbcbfffffffff3g11/7e5fff75ffffbebfff3f5g10/6g10/2f6fefff8g15/1f6fffffcfcfafafafafffb",
  "fdfffffff3g15/7f6fbfffafff8fffafffff9fff3g16/cg17/dffffffffdfffffbffcffdg11/bffffffffe",
  "fffffeffefffffbg11/bfffffag115/6ffffff62g15/3f3ffffeeffff7bfffffffffeeffffbg11/6f6g10/",
  "ebfff666ffff7g18/3f6fffbg28/6bf6fffbffffeffefffbg10/e7ffffeffefffbffff77f7fffffffff3f6",
  "g14/eg16/6ffffffeffeff6ff7feg23/6fffff7eff6ffeffeffeffffffff7g15/cfcfffefffffffffafeff",
  "fag17/efefdfefffffbfdfffffffffefcfffbfefcfafefefafcfffffffdg13/6f3fefffbg15/4dfffffcff",
  "cfeeffafcfbfffffffff7f7f7fffffff6effffdeff9ffebf8f4c3fbffd7f1ffdff7g11/4ffdg14/bffdfff",
  "ffcffcfffffff8fff9ffdg22/1cff2g14/dffbffcff6fffffff2f1f5g13/efffff6f1fffff7fefeeff6fee",
  "ffdfddffffbf1f3fffffff4effff3e7f2g15/3g123/bg17/bfffff5g17/9fffffdfffff3fff7fffffff5g1",
  "7/1fff7fffffdg13/2g23/af8fffffcfffffffffefefffeg17/ef8fffffffffaf8g17/0g16/dbg15/bd9ff",
  "ffddfdfffffffbfbfffddffffbf9fbfffffffffbfffffffffbddf9ffffffffd9f9ffdg12/cffffeeffffff",
  "fffefefefefcfffffdfdfefefffeeeg21/eeefffdccffffccfcg14/ddg333/1f1f7g17/bf9f9fffffdffff",
  "fbf7fffffffddffff9f9fffffffff5f1fffdf5f1ffffffff7ff7ff73f3g13/dffffffcg14/ef55g16/dcff",
  "dffdg16/7effffd4ff4ffdffcff4ff6g23/6g13/afffef67fffff6ff6fafff2ffeffbfeeffeg13/eeffff7",
  "fff2ffeffaf27ff6ffffffff7ff3g14/ebg22/effefffffaffffffffeffafffffbg14/effcfffbfbfffffe",
  "fffdffffeffafffffffff6f6ff62fffffffffefffefffffffff7f7fe7af2ffffffffeffafffbfbg13/776f",
  "6fefefff667f6fff3f3ff62fafffffff2ffffff7g10/efeffff76ffff77fffa7efffefffffefffffff7fff",
  "ffffff6f6g15/bg13/6g13/4ff63fffffffffbfbg15/a7g16/9f9fffffffff4g17/44fffff5ff5g17/cffe",
  "g14/efffeffffc7feff7ffffffffdfffffffff7g10/eeffffcffffffffdff56fffff7ffff46fefffffff"]

/-- Packed bitset 11 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask11 : Nat := sunMask% [
  "g34/7ffffffffdffdg21/bffffdff5g17/7g123/2ffffcg35/dbg28/d7ffffdfffffc7g21/bfbffffdg10/",
  "bg23/bdg10/3g11/7ffffffdg34/2fefefffag15/1f6g15/bfffbfdfffffff3g19/bfffbg13/9g20/dg32/",
  "bfffffdg11/bg23/bg11/bg121/6ffffffe2g15/bf3ffffeeg15/eg17/6feg16/e7g29/bg28/effffffbg1",
  "1/bg10/efffffeffffffbg34/eg16/6ffffffeffefffffffeg23/7ffffffeffeffffffffeg40/bfffffbg2",
  "1/dg47/dg13/7f7g22/dg16/dg11/7fff7g17/dfffffdffd7ffffd7f7g35/bffdg20/9g26/cff6g14/dg16",
  "/afbg21/efbfffffffeffeffefeeffdfdfffffbfbfbfffffffeffffffeffag157/bg35/7fff7g29/7g19/3",
  "g23/bfbg17/eg23/afffffffffbfbg589/bf9fbg13/7fffffffdfffff9fbfffffffff5fffffffff1g11/7f",
  "ff3f3g55/dfffdg19/7fffffffff5fffffdfffff7g37/efffeffffffffeffeg11/bg29/efffffbfefffeg2",
  "6/ebg31/ag11/bg20/effcfffffbfffffeg37/eg21/bg11/bg32/effffffbfbg13/eg17/efffffff6g15/e",
  "g13/7fffffffff6feg93/9fbg34/dff5g45/7g13/dfffffffff7g25/dfff7fffff7g15/"]

/-- Packed bitset 12 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask12 : Nat := sunMask% [
  "g34/7g11/dg21/bg17/bfffffff7g121/df0g21/4g17/dfbfbg19/5f1fffdfcfafffffffef3f6fff9g15/b",
  "fbg15/bg47/7g41/2f7g21/1f6g15/bg13/7g91/bfffffdg11/bg17/efffffbg11/bg121/6fffffff3g15/",
  "bfbg21/eg17/6f7g11/bfffef7g153/6g41/6g43/dfdg13/bfffffbg21/dg21/dfffbfffffbfffffbfdfff",
  "ffffdg13/6fbfffffbg15/6g15/afffbfffffffff7f7f7fffffff6fffffdfffbfffbf8fef3fbfff7f3g17/",
  "5g41/9g25/dfffeg31/af9g15/efffff6f1fffff7fefffff6fffffdfdfffffff3f3fffffff5fffffbfffag",
  "15/3g123/bg53/7g29/bfff7fffffdg13/2g23/ag19/eg21/efafffffffffafag567/1f1f7g17/bf9f9g13",
  "/7fffffffdfffffdfbfffffffff7f7fffdfdfbg11/7fff3f3g13/dg23/5g41/7fffffffffefffffcfffff6",
  "g23/7g19/6fffffffff6g11/bg29/afffffafafff6g27/bg25/efffffag11/bg23/efffbfbfffffefffdg1",
  "23/6g17/efefffff6g21/efffffff7fffffffff6feg47/bg11/bg33/dfbg27/efffffffff5g45/7g23/7g2",
  "5/dfff7fffff7g15/"]

/-- Packed bitset 13 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask13 : Nat := sunMask% [
  "g34/5g11/dg21/bfffffff5g17/7g123/2f6g39/bg29/6f2fffffffff7f6fff3f7g13/bfbg15/bg13/dfff",
  "ffffffbg11/3g13/dg15/7fdg21/2f6feg19/1f6fffffcfcfffffffafffbfdfffffff7g19/bg11/efffff9",
  "g47/dfffffbfffffdg11/bg17/efffffbg11/bg121/7g23/bg59/7g155/6g17/eg67/efefffefffffffffa",
  "fffffag17/efefdfeg19/cfffffefcfffffffefefffffffdg13/7f7feg35/eg13/7fff7g17/dfffffcf7f7",
  "fffff7f5g35/bg23/9g29/2g31/afbg15/efffffef9fffffffefffffefffffdfdfffffbfbfbg17/ag15/bg",
  "123/bg17/bfffff7g17/bg11/7fff7g29/7g19/2g23/ag17/efefffeg19/ag601/bf9f9g13/7fffffffdff",
  "fff9fbg11/9fffffff1g11/7fff3f3g37/5g17/dfffdg29/5fffffdfffff7g37/afffefefffffffffeffff",
  "fafffffbg29/afffffafefffeg59/eg11/bg23/cfffbfbfffffefffdg33/efffefffffffff7f7fffff6g11",
  "/bfffffbg15/7f6fefffff6f7f6fff3f7g13/eg17/efffffff6fffff7fffffffffefffffefffffff7g11/e",
  "g43/7g49/9fbg27/5fffffffff5g35/efffffffff7feg21/7g11/eg13/dfff6fffff7g15/"]

/-- Packed bitset 14 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask14 : Nat := sunMask% [
  "g46/dg21/bg23/bf7g123/3g40/dbg23/3ffffceffffdfffffe7fffffbg15/bfbg15/bg47/7ffffffdg34/",
  "2f6g21/1f6fffffffffbg19/7g17/eg73/bffdffdg11/bg23/bg11/bg121/6g36/7g10/eeg16/6f6g15/e6",
  "7g153/6g12/7g28/6ffffffeffeffffffffeg68/dg47/dg13/7g23/5g17/dg11/7fff7fffffff7g15/dffd",
  "7ffffd7f7g17/6g17/bg19/9fff9ffdg23/cffeg14/dffbg13/afbg21/efbg10/effeffeffdffdffffffff",
  "bfffffffcffffffeffag139/bg53/7g33/7fffffdg13/2g23/afag21/eg17/efafffffffffbfbg589/bf9f",
  "bg11/bf7g13/dg11/5f7fffffffbffffffff7ff7fff3f3g37/dg18/effdg19/7eg14/dff6ff6g37/afffef",
  "eg21/bg29/afffffbfefffeg59/affffffffeffbfffffbg14/effeg11/eg127/eg25/6g10/7efffffffffe",
  "fffffff7fffffffff6feg59/bg64/cfffffdff5g50/7ffffffffdfffffffff7g25/dff7ffffff7g15/"]

/-- Packed bitset 15 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask15 : Nat := sunMask% [
  "ff54cf4f46cf6f6e6f4fff6fcfcdffcff44fcff44f4ffcffefeeefff454f6f666fff544fffffff6f66ffff",
  "ffff5f444fcfcfcf4f445ffffcfffffcg11/cfffffdfffffcfffffcfffffcfffffcfffffdg11/dfffffdg1",
  "1/cfffffcfffffcfffffcffffffff4f4ccf6f666fcfdccf4f45ffffffffcff44f4fd44fffccffffe55f6f6",
  "67fff445f6ff44fffffffcfcfcf6f666fefcccf4f444fffff6f5fffcf6fff7fcfff4f4g11/cfff4fcfff6f",
  "efffefffff4f6fff6fffff4f6fff4f4fffcfcfffcf4fff4fcfffcf4fff4fff766fcf54cf6f76ffff544f4f",
  "55ffeffeefcff44f4f544fefdccfffd5ff7f777fff744fcffccf6f766fcfdfcfffd44feffeef4f5f4fff4f",
  "ffcfc6cf6f66ffffffffcf47ffcffe6fcff74f4f564fcfcfcfff47cf6f6f6fff464f4ffe4f5f575fcfcecf",
  "4f466fcfcecf4f464fff4e5fff47dfff667fff565fff47fffff65fffffffff575fffcedfff475fff6e7fff",
  "46dffffe5fff465fffeeffff4e5fffceffff465fff444f5f54cf6f766f4f544fffffffcff44fcff44f4ff4",
  "4fcfccffffcdcf6f666fff444ffffc4f4f5f4g15/cccf4f644ffff5ff4ff5ff6ff7ef4ff54f4ffdffdff5f",
  "ffff54f4ff5g12/ef6ff77ffffd4fcffdcfffffffcffddfffffffdffdcf4ff5cfffffffffddg10/ddffdfd",
  "dffdfffffdffdffdffdffdfddffffddg10/ddffdffdffffddffffddffdfddffdfdfffffddffffdccfefeee",
  "fffeeefeffeefcfddffcffccffffccfefdccfcfccffffcdg10/eeefcffccfffffffcfdccfffeccfcfcccfd",
  "fddffff666f6f45cfefefff4f745fff65fffff75fdff55f4fd4ffcfecefff475f6f66efff676fcffdcf4f4",
  "4ffcfcdff4f444fcfccefcf44cfff464f4f46cf6f666f4fd64fff47ffcffeffcfff4ffff64fdfffdfffc75",
  "f6f677fff4f4f4ff64f4fc64fcfceffdf4effcfceeg117/cecf6f66ff6f666f4f574f5f47ffdff75fcff64",
  "f4f564fcfcecfff6f4f6ff66fff464f4ff64f6fff4fcfcecf4f464fcffedf4f46cfff444f4f44ef6ff67f4",
  "f554fff4dffcff64fdff55f4f544fcfcecfff676f6f676fff444f4ff4ff4f444fcfeccfff444fefeeff4f4",
  "44fff76ff6f76ffff7fff7f77ffeffffffff7ffeffeffef76ffeffefffff7ff6f76g20/effeff7ff6ffeff",
  "eff6f76ffffffff6f66ff6f667fffffff4f45fffff45fdff45f6f54dfcfcedfff455fef667fff457f4ff4f",
  "f4f4f5fcfcddf5f445fcfccffcfccdfffce4fffffff7f6e6f4f5f4f4fcfffcffe4fffffff4f5ecfcfcecff",
  "f4f4fffffffff4e4fffff4fffffffcfeecf4f4e4fcfcfcf5f4fcg15/eeg17/ccfdffddfdfdccfdfefcfffc",
  "defffeeefffcccfdffccfffcfcfdfecdfdfcccfdfdddfffeeefffef4f4f6ccf6f6e6f6f7c4f4f6dfffffc4",
  "fcffcffffffffdfeccfff6d4f6f7f6fff6c4f4ffc4f4f6f4fcfecffcffe4fefeccf4f6f4fff444f4f44cf6",
  "f666f6f766fcfcdffcff44fcff44f4f544fcfcccfff454g13/5ff55f4f444fcffccfcf4c4fcfcccf4f646g",
  "111/dddf5f5fdf7f777fff555fdf5ffffff55fdff55f7f777fdfdfdfff775fff77ffff555f5ff55f5f555f",
  "dfdddfff555fffdddf5f555fffcecfcf45cfef666fff744fcf45ffcff44fcff45fcf744fcfccffff455fef",
  "66efff444feffe6fffffffdfdddfffffffcfcccfcf444ffff44fffc6effff77fffdc4fffc7fffff44ffff4",
  "4fffd46g15/eeffffcffffffc4fffcf4fffcccfffc4ffffccffffd44fffccff5f46ffefefff4f54ff4f45f",
  "fcff4ffcff4ffffffffcfccffff45ff6f66ffff44ff4ff4ff4f44ffefccff4f44ffcfccff4f4fffff444ff",
  "fc5cfff666fff74ffff55ffffff4fffffffffd44fffcccfff555fffff6fff4f4ffff44g10/dcfff45ffffc",
  "dcfff444fff444fcfcdcffff66f4f5f4f4f47ffcff44fffffff4ff44fcfcccfff454f6f666fff654f5ff44",
  "f6f666fefeeef4f5f4fefeccfdf555fff4f6fff4ccfff666fff54ffff55ffffffcffff54fffffffffdceff",
  "f45cfff777fff4c4ffff44fff4d5fffccefff644fffcccfff444f"]

/-- Packed bitset 16 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask16 : Nat := sunMask% [
  "ff54cf4f46cf6f666f4fff6fcfcdffcff44fcff44f4ff4ffefeeefff454f6f666fff544fffffff6f66ffff",
  "ffff5f444fcfcfcf4f445ffffcfffffcg11/cfffffdfffffcfffffcfffffcfffffcfffffdg11/dfffffdg1",
  "1/cfffffcfffffcfffffcffffffff4f44cf6f666fcfdccf4f45ffffffffcff44f4f544fffccffff655f6f6",
  "67fff445f6ff44fffffffcfcfcf6f666fefcccf4f444fffff6f5fffcf6fff7f4fff4f4g11/cfff4f4fff6f",
  "efffefffff4f6fff6fffff4f6fff4f4fffcfcfffcf4fff4fcfffcf4fff4fff766f4f54cf6f76ffff544f4f",
  "55ffeffeefcff44f4f544fefdccfff55ff7f777fff744fcffccf6f766fcfdfcfff544feffeef4f5f4fff4f",
  "ff4f46cf6f66ffffffff4f47ffcff66fcff74f4f564fcfcfcfff47cf6f676fff464f4ff64f5f575fcfcecf",
  "4f466fcfcecf4f464fff465fff47dfff667fff565fff47fffff65fffffffff575fffcedfff475fff667fff",
  "46dffff65fff465fffeeffff465fffceffff465fff444f5f54cf6f766f4f544fffffffcff44fcff44f4ff4",
  "4fcfccffffcdcf6f666fff444ffff44f4f5f4g15/cccf4f644ffff5ff4ff5ff6ff7ef4ff54f4ff5ffdff5f",
  "ffff54f4ff5g12/ef6ff77ffff54fcffdcfffffffcffddfffffffdffdcf4ff5cfffffffffddg10/ddffdfd",
  "dffdfffffdffdffdffdffdfddffffddg10/ddffdffdffffddffffddffdfddffdfdfffffddffffdccfefeee",
  "fffeeefeffeefcfddffcffccffffccfefdccfcfccffffcdg10/eeefcffccfffffffcfdccfffeccfcfcccfd",
  "fddffff666f6f45cfefefff4f745fff65fffff75fdff55f4f54ffcfecefff475f6f66efff676fcffdcf4f4",
  "4ffcfcdff4f444fcfccef4f44cfff464f4f46cf6f666f4f564fff47ffcffeffcfff4fff764fdfffdfff475",
  "f6f677fff4f4f4ff64f4f464fcfceff5f46ffcfceeg117/cecf6f66ff6f666f4f574f5f47ffdff75fcff64",
  "f4f564fcfcecfff674f6ff66fff464f4ff64f6fff4fcfcecf4f464fcffedf4f46cfff444f4f44ef6ff67f4",
  "f554fff45ffcff64fdff55f4f544fcfcecfff676f6f676fff444f4ff4ff4f444fcfeccfff444fefeeff4f4",
  "44fff76ff6f76ff7f7fff7f77ffeffffffff7ffeffeff6f76ffeffeffff77ff6f76ffff7g15/effeff7f76",
  "ffeffeff6f76ffffffff6f66ff6f667fffffff4f45fffff45fdff45f6f54dfcfcedfff455f6f667fff457f",
  "4ff4ff4f4f5fcfcddf5f445fcfccffcfccdfff4e4fffffff7f6e6f4f5f4f4f4fffcffe4fffffff4f5ecfcf",
  "cecfff4f4fffffffff4e4fffff4fffffffcfeecf4f4e4fcfcfcf5f4fcg15/eeg17/ccfdffddfdfdccfdfef",
  "cfffcdefffeeefffcccfdffccfffcfcfdfecdfdfcccfdfdddfffeeefff6f4f4f6ccf6f6e6f6f7c4f4f6dff",
  "fffc4fcffcffffffffdfeccfff6d4f6f7f6fff6c4f4ffc4f4f6f4fcfecff4ffe4fefeccf4f6f4fff444f4f",
  "44cf6f666f6f766fcfcdffcff44fcff44f4f544fcfcccfff454g13/5ff55f4f444fcffccf4f444fcfcccf4",
  "f646g111/dddf5f5fdf7f777fff555f5f5ffffff55fdff55f7f777fdfdfdfff775fff77ffff555f5ff55f5",
  "f555fdfdddfff555fffdddf5f555fffcecfcf45cfef666fff744fcf45ffcff44fcff45fcf744fcfccffff4",
  "55fef66efff444feff66fffffffdfdddfffffffcfcccfcf444ffff44fffc6effff77fffd44fffc7fffff44",
  "ffff44fffd46g15/e6ffffcffffff44fffcf4fffcccfffc4ffffccffffd44fffccff5f46ffefefff4f54ff",
  "4f45ffcff4ffcff4ffffffffcfccffff45ff6f66ffff44ff4ff4ff4f44ffefccff4f44ffcfccff4f4fffff",
  "444fff45cfff666fff74ffff55ffffff4fffffffff544fffcccfff555fffff6fff4f4ffff44g10/dcfff45",
  "ffffcdcfff444fff444fcfcdcffff66f4f5f4f4f47ffcff44fffffff4ff44fcfcccfff454f6f666fff654f",
  "5ff44f6f666fefeeef4f5f4fefeccf5f555fff4f6fff44cfff666fff54ffff55ffffffcffff54fffffffff",
  "dcefff45cfff777fff444ffff44fff455fffccefff644fffcccfff444f"]

/-- Packed bitset 17 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask17 : Nat := sunMask% [
  "f8fbfcffffffff0306fa2f2ef98f8ff08304f02304f8ab8ef3233ff14ff4f80b04f113f5f00314fffffff0",
  "1704f4132ffffffff447d4fffffff113ff411326ffffff02132ff2732600130c89bb9cf113f44f530408f3",
  "140853f43913159d9bbf0013042f332ff9ff9c1093140c0394fdf3ff4d0f06ffffff0c530ffd0f041d1f15",
  "9dbb9ffd8b8c4c47444f47441f13fd0c0b049d9b9f0c13041c934ffdaf9d1c03141733f5f533ffddbbdf1f",
  "7f7ffffffff573551d33f5fffffff57ff5ddbbdd1d37551533f555f35fdfffdf55775515335ffdffdd1533",
  "55266337fddfff654306ffffff044b4ff4c3040643048ffbacfd531ff663668ccb8c0f43fc0c4304ffffff",
  "04530404530fffefae554b94f8affcf9dfffffc746f8cf26f0c38ff2a326f0f304fceb8cf19304f08304f8",
  "8304f89bfcf08b64f9bb9ff0930ff2d30fff9f9df4d754488f14ffffffcf474f080f360c23fffc674f0803",
  "04c8ab8cfb4f0448030c8803f4ffffff0883049f9b9f081304081b0ff98ffcba2336020316f313ffffffff",
  "4a0f2f9a8b9ffffffff2ab168aff8ff313064243060a03064647ffffffffdb9b9f43170682130fffffff12",
  "0f16001354f1f3ff63f366091f6600134ff01344001344fffffff333664013f41f13ff0053f58cfbcc999b",
  "dff113550f134ff99fcc1f935f222b76f33bff7f3b37fb3ff722fb2ff22b26222bf6aaabfef32b2f632f26",
  "2a2b26222bf6222b26fffffff67f66623b2ffbafaeffffff211f9eff1bff411b9f081ffe0f5b8ff81f8c02",
  "1b8cc8ff8df31b8cc21f8c881b8df01bfd401b8c99bb9f001bcf015b8ff9ff8c101bbc6c0b1eff1bff490b",
  "26ffffff4a0b0ff80b06480f87cfab8effffff4c0b06480b06480bf64a0b06d99b9f481f86489b2ff99f8e",
  "f84fb6000314f11bfff51317191f3700f30ff64fc444474488ab8cf11315f8fb8c880304ffffff40030499",
  "9b9f00130488bb8ff98f8cffffff000316f113ff41432e4f4f664403fff003060003068aab8ef113574407",
  "06c903064447f6a223269b9b9f0013ff1813fffbafae1513170f03f4g12/0f4ff68f8b8fff13350f23048f",
  "ab8cff03146f03044f03242f43f46f0304bffbbfff131f8f9bffff9f9f1f03143f3b75ff1fff7f3f57ff5f",
  "7fff1bdfff1b55bf9bffffbfddff3b557f1bf53f9bd53f1ff5ff9bdfbfdbffffffffbf1b5fffbfffff5b55",
  "0e231ffb33ff4b23062a2f260ae30ffb2384ffffff8aeb8cfbbb9dfa23040af3048a23f40a2304fbbf9fff",
  "ffff0a330ffbaf8c9b3335g108/eccffcfddfffcdcfcecccfeeeccfcffccffccfcfceffffffffcfcccccfc",
  "cdddfddcccffcfccfccdddfdfcfdffcfcdffffdcfcedccfdc000b94f15bff410b8608ffa6400bcff00b84f",
  "fffffc8ab8cf5fba4400bfc4c4fc4801bf4222bf6999b9f08fb848f1b8ff98f8cb26bb6aaabfefbbbffeba",
  "bfeaafffefaeffffabbfeeaabfffffffffbaffefbbfffaaabfeabbbfeeafbfebffbffafbbfeaabbfffbeff",
  "eg114/000714f117ff4907f6180fa6000f0ff8af8cf007048faf8cf32726c88f8c1b17150007f402070499",
  "9fff00174422372fff9f9d988f9c0623f4ff33ff47fb468e6ff606234fffffff06234dfffffff723f5ceaf",
  "cc1ea3450633fffefbccdfbbdf063b46ffffffffbfdd162374385334f913ff611326281f26241f2ff23f64",
  "645774f8bfacf11324f013246a13242233f6a01b24f9dbbf2033642013fff99faf301334fffffffbbbfff9",
  "fb8ef8cfaefccfcffaefaef88b8cf8ab8cf98b9cf88b8cfffb8efffffff88b8cff9b9ff8fb8cfabbaffbaf",
  "fef88b9g109/0003d4f557ff4f67c64e6fef000b9ff01f84a223af88af8cf10384400f840f8f850083f4g1",
  "8/00138ff98f8f12139fc8fbdcf193ff49c30e599f3f6aa3afffffff40fb0cc8af8cf18f0cffffff48830c",
  "40c3fcffffffd99b9fc0930d44930ffdcf8c5f833ff4f35cf513fff5034ffc0f6eff0b6ff4436cf403ccfe",
  "fbccf5034cff474cfc074cff0bfcf5034cff9bdff4174cff1b4ffd8fccfcf3dc"]

/-- Packed bitset 18 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask18 : Nat := sunMask% [
  "f8fbfcffffffff0306fa2f26f88b8ff00304f00304f8ab8cf3232ff00ff4f80304f113f5f00304fffffff0",
  "1304f0130ffffffff44754fffffff113ff411306ffffff00130ff2332600130488bb8cf113f44f130408f3",
  "040013f4111315999b9f0013042f332ff9ff8c1013140c0314fdf3ff4d0f06ffffff0c030ffc0f041d1f15",
  "9dbb9ffd8b8c4c47444f47441f13f50c03049d9b9f0c13040c130ffd8f8d1c03141533f5f533ffddbbdf1f",
  "3f7ffffffff533551533f5fffffff57ff5ddbbdd1d33551533f515f35fddffdf55775515335ffdbfdd1533",
  "55266336fddbff454306ffffff04430ff443040443048feb8cf5531ff663268ccb8c0f43f4044304ffffff",
  "04530404530fffefae144314f88ffcf99fffffc746f88f26f0830ff2a326f0f304f8ab8cf18304f08304f8",
  "8304f88bfcf08304f99b9ff0930ff0930fff9f9df4c754080f14ffffff4f474f080f260803fffc474f0803",
  "0488ab8cf90f044803040803f4ffffff0803049f9b9f08130408130ff98ffc3a2336020316f313ffffffff",
  "0a0f2f8a8b8ffffffff203068afb8ff303064203060a03064647ffffffff9b9b9f02130602130fffffff12",
  "0f16001354f1f3ff63f366081f6600134ff01344001344fffffff333664013f41f13ff0013f588fbcc999b",
  "dff113550f134ff99fcc1f135f222b36f33bff7f3b37fb3ff722fb2ff22b26222bf6aaabfef32b2f622f26",
  "2a2b26222bf6222b26fffffff67f66223b2ffbafaeffffff001f9cff1bff411b8e081ffe0f1b8ff01f8c00",
  "1b8c88ff8df11b8c401b8c081b8df01bfd001b8c999b9f001b8f001b8ff9ff8c101b9c480b16ff1bff490b",
  "06ffffff480b0ff80b06480f06cfab8effffff480b06480b06480bf6480b06d99b9f481f06481b0ff98f8e",
  "580f16000314f113fff11317191f3700f30ff44f4444474488ab8cf11315f8fb8c080304ffffff00030499",
  "9b9f001304889b8ff98f8cffffff000316f113ff4103064f4f660003fff0030600030688ab8ef113174003",
  "060803064447f6222326999b9f0013ff0013fffbafae1113170f03f4g12/0f0ff68f8b8fff13150f03048f",
  "ab8cff03044f03040f03040f03f40f0304bfbbbfff131f8f9bffff9f9f1f03143f1b55ff1fff7f1b57ff1f",
  "77ff1b5fff1b55bf9bffbfbfddff1b557f1bf53f1b553f1ff5ff9bdfbf9bdfffffff3f1b5fffbfffff1b55",
  "0a231ffb33ff4b23060a2f260a230ffa2304ffffff8aab8cfbbb9dfa23040af3040a23f40a2304fbbf9fff",
  "ffff0a330ffbaf8c1b3315g108/cccffcfddfffcdcfcecccfeecccfcffccffccfcfccffffffffcfcccccfc",
  "cdddfddcccffcfccfccdddfdfcfdffcfcdffffdcfccdccfdc000b94f11bff410b8608ffa6000b8ff00b84f",
  "fffff88ab8cf1fb84400bf44c4fc4000bf4222bf6999b9f00fb840f1b8ff98f8c322bb6aaabfefbbbffeba",
  "bfeaafffefaaffffaabfeaaabfefffffffbaffefbbfffaaabfeaaabfeaafbfebfbbffafbbfeaabbfffbaff",
  "eg114/000714f117ff4107f6080f2600070ff88f8cf007048faf8cf32726c88f8c1917150007f400070499",
  "9fff00170422372fff9f9d988f9c0623f4ff33ff47f3460e2ff606234fffffff062344fffffff723f5ceaf",
  "cc0e23450623fffefbcc9fbbdf063344ffffffffbfdd162354201334f113ff611326281f2620132ff01f24",
  "645764f8bfacf11324f013242813242233f6201324b99bbf2013242013fff99faf301334fffffffbbbfff9",
  "fb8ef88faefccfcffaafaef88b8cf8ab8cf98b8cf88b8cfffb8cfffffff88b8cff9b9ff8fb8cfabbaffbaf",
  "fef88b9g109/000394f557ff4f47c64c4fef00038ff00f842223af88af8cf10384400f840f0f850003f4g1",
  "8/00138ff98f8f10039fc8fb9cf193ff41830e599f3f62a32fffffff40f30cc8ab8cf18f0cffffff48830c",
  "4083fcffffffd99b9f40930d40930ff98f8c5f831ff4f35cf513fff5034ffc0f6eff034ff4034cf4034cfc",
  "fbccf5034cff474cfc034cff03fcf4034cff9bdff4134cff134ffd8fccf4f35c"]

/-- Packed bitset 19 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask19 : Nat := sunMask% [
  "g20/afaefffffffff76ffff7fdffafbefffbbffffffdffffffffbfffffeffcg11/cffbf3fffffffffe7feg",
  "108/8f17bdg21/bffff0f2fffffff9fbbbg19/1f13ff8f8ffdbfdbffaf1f6d9f9g15/bf37g14/bg12/7777",
  "fbfbg17/bffdffffff3f37fffdg12/7f77g13/737f72f6g21/1f6bffffffff9f4bg11/bffff73f7ffffff1",
  "f43ffafeg14/6dg51/eff9fbadfcfffdg11/dfffffff8fffffaffeff9fbbfffffaffbffbffffffff4fff6g",
  "108/6ff7g33/6eg14/e7f7ff7ffffff6f67g14/e77ff7g13/eeffeg132/6ffffffeffeff6fffefefffeg10",
  "/7fffffff6fffffeeffeffffffff6fff67fff7g15/dg29/dfffffdg17/dg11/dg17/dg21/6fdg21/4fdfff",
  "fddfffcc5feffffffeffffff7f5f77ffffff6cffffffdffefddfffec5fe7g13/c7fff6fff7g13/bbffbfff",
  "fffffeffeffcff6f9afbbg25/ccffefb9fbffffffff99ffbg13/2f173eg12/efffee6f1ffff377aff05366",
  "9affbefffbffff17f7ffffff5cf7ffaabfaeffffffa05fff1f1g10/513f7g108/bg53/7ffff7g48/2g23/2",
  "feffffbafffffffffbefbfefffbffff33ffffffffafabfffffffffbbfffffffff3bg13/7f7g126/efefefe",
  "fcfffffdfffcfcfeeg10/efdfdffdffffffeeeffffccffcfddg22/ddg327/4f4f7g14/befae8fcfffffefa",
  "fff6724g10/aedfdffdffffff5c57ff8fcfacb9dfffa27f663b7f3ffffffffecffedffffcg17/edg11/d7f",
  "ffdg11/ddffffdfffffffeg17/6ff6g14/efff6ffff3cg12/abffef6ffffff6ff6ffffffff8ffbcffffacg",
  "12/aaf7ffefffbffbffbfa8ff64g37/bffeefffffffaefaffb8badfbfbfcfffbbcffdbbdg13/effecfffff",
  "ffaffecfbg11/b8bg110/2ffffeg18/7f6bfffbffffa36fffffeffffffffe7f7fffffffff2ff7g20/3g12/",
  "7g24/bfff6fb3ffffffffeffbfefffffcg36/efdf6dffff7fffffffffbffffff7feg14/efeeff4ffffe47e",
  "ff757fdfffffdffffffff57fdffffffffcffffffffcffdffff77feeff5g12/7fe"]

/-- Packed bitset 20 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask20 : Nat := sunMask% [
  "g46/bfffffbg41/3g126/dg83/dg18/bg17/bg69/77g18/2g23/3g11/bg108/bffbffcfffdg19/eg14/bff",
  "fffaffbffbg121/6g36/7g28/6g17/e7fff7g150/6g12/7g20/7fffffff6g22/7ffff7g121/6g23/6g11/e",
  "eg16/7fff7fffffff6eg16/ecg26/7g14/bffbg19/beffbg61/6g17/efffff6g12/3ff6fbbffbg19/7g17/",
  "a1g130/bg53/7g53/2g23/ag41/eg603/bg17/7g25/7g18/7ff77g23/dg47/dg13/eg17/6ff6g37/afffef",
  "6g18/cffbfffffedg28/bfedff65g37/bg17/bffeg44/bffeffbg124/3g35/a3g28/6g130/dffff7g50/7g",
  "47/7g22/"]

/-- Packed bitset 21 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask21 : Nat := sunMask% [
  "g20/afaeg10/efffffffffeffeffffbg15/bg20/effbf3fffffffffeffeg140/0feg33/1g17/9feg19/bg1",
  "7/bg12/77f7fbfbg17/bg11/3g17/7f7g15/bff72g23/3g11/bfcg20/7ffffff7g75/effdffbffcfffdg19",
  "/cg26/bffffffff6fff6g108/eg36/7g16/7f7ff7ffffff6f7g16/7g17/efffeg132/effffffeffeff6fff",
  "ffefffeg10/7fffffff6g18/7fffe7fff7g15/dg29/dfffffdg17/dg11/dg17/dg21/efdg21/7g11/ec5fe",
  "g25/7dg11/ddffffd5g16/cg22/bfffbg11/efffff6g67/7f7f7g19/7f5ffff77ffff75f7g25/7g18/75ff",
  "f7f7g10/75ff7g108/bg53/7ffff7g48/2g23/2feffffbg11/efffeffffffff3fffffffffefag11/bfffff",
  "ffff7g16/7g126/efefffffcfffffffffefcfeg11/eg13/efeg11/dg22/ddg346/bffeeeg15/eg12/eg13/",
  "eg10/bfffffafffeg14/efffeg23/eg43/eg17/6ff6g14/efff6fffffcg18/effffff6ff6ffffffffcfffc",
  "ffffecg12/eag14/bfb9fffdg41/efffffffaeffffb8ffffffffcg37/ag18/ag111/3ffffeg20/7g17/eff",
  "ffffffe7f7fffffffff7g23/7g12/7g24/bfffffbg20/cg40/6dffff7fffffffffbffffffffeg14/effeff",
  "fffffe4feff75g17/5g11/cg11/dffff77ffeff7g14/e"]

/-- Packed bitset 22 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask22 : Nat := sunMask% [
  "g34/7g11/bfffffbffffffdffffffffbg20/dffff3g121/8f1g29/9f7fffffff9fbg21/5f1fff8fdffffff",
  "fffaf3f6fbg17/bf3g15/bg12/77f7fbfbg17/bffdffffffff7ffffdg12/7f77g18/2f7g21/1g11/bg19/7",
  "ff7ffffffff7g20/7dg51/efffffbffcfffdg11/dfffffffefffffeffeg11/afffffbffffffff4fff7g108",
  "/6g36/6g28/6f6g15/e77ff7g13/eeg135/6ffffffefffff6fffffeg22/6fffffeeg11/efff7g20/dg65/d",
  "g17/dg21/6fdg21/6g11/eeffeg15/7f7fffffff6effffffdfffffdffffd5g16/cg35/eg10/9effbg25/cc",
  "ffeffdg10/99ffbg13/6f5f7g13/efffff6f5ffff77feff7ff6fdg23/5fffffefffefffffffe7dfff7f7g1",
  "0/75ff7g108/bg53/7ffff7g48/2g23/afeffffbg11/eg22/efag11/bfffffffff7g16/7g126/efefffffc",
  "fffffdfffeg15/eg13/eeeffffcdffffddg22/ddg327/5f5f7g17/bf9fdfffffffbfffff7g13/dffffdfff",
  "fff7f7fff9fdfbfffffffb77f777f7f3fffffffffdfffdffffdg18/dg28/ddffffdfffffffeg17/6ff6g14",
  "/effffffff7g19/6ffffff6ff6ffffffffaffbfffffeg13/eaffffffffbfffffbfabffeg38/bg11/aefaff",
  "bbfag11/bfffffbdg25/bffeffbg12/ag111/2g25/6g27/7f7fffffffff6g23/3g12/7g24/bg15/eg10/dg",
  "36/effffdffff7fffffffffbg23/eg10/e7feff7g18/7ffdffffffffeg16/7ffffff7g15/"]

/-- Packed bitset 23 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask23 : Nat := sunMask% [
  "g22/bg29/bg41/3g317/7g19/2g23/3g11/bg108/9ffaffffffdg19/ag11/dg14/bg121/eg36/7g16/7g11",
  "/6g18/7g154/eg12/7g28/6g27/7g121/6g23/6g11/ecg28/7g12/dfffffdg40/bfffbg85/7fff7g19/7g1",
  "2/1ff7g25/7g17/b1ffff3g125/bg53/7g53/2g23/2g41/ag23/3g597/3g25/7g21/7f7g22/cg17/eg13/7",
  "g47/7ff7g23/7cg12/abffefeg18/cfffcffffacg28/bfb9fffdg37/bfffeg13/bfffffffffcg37/afffcg",
  "126/3ffffeg18/7g11/b3g15/e7g11/3g23/3g64/cg41/dffff7g50/7g47/7g22/"]

/-- Packed bitset 24 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask24 : Nat := sunMask% [
  "g20/affeffafbfffff67ffffbfffefeefff77ffffff7ffab66ffbffffffff7ffffffffb73fffb73fffffff",
  "ffe7f7g12/6333afffffffa3b7bfff7fffeb3fag10/3f77ffbff6ff3f7fbffff3b33f7fffbffefffefff7f",
  "efffffff33b7fffff3g22/7fbfffafafff3f3g10/bff7fff7f6f676fffffff3g11/ef776f3fff6g13/77f7",
  "g14/7f7g11/7f77ff7g11/7ff7ffffff7f7777ffffff77f7fffffffff7777f7f777ffffffff777772ef3g2",
  "0/3fff7fffeb37aeefbg10/77ffffb77eeebfefffffffff3f7fffffffff33f7ff77g32/effbefffffffffb",
  "3ff7ff3ffefffefffffff7fffffefbfefffbfff7fbg27/6ff7f6fff7effffffeff76f3ffff72ff7ffffff7",
  "fafff6g11/777ffb7feff3f6ffffff3ff7ffbffbfffffffeffff6fffffffbff777f2337g13/6ffffffabg1",
  "0/3bf3ffeffeffff33f73fb3f6f3b7g15/bbfff7f72fbfbfafffffffbabffff63ffefffffff3fff6ff3ff6",
  "fa3fffff3ff7f27g11/7ff7fffff7ff3g17/bfffff3fffff3g11/bfffaa2b7fffffff7f3b37fbbff7b3ff3",
  "fffefefb23ffffeefffff7b3f73ff3feb2f67fabfffb33bf7ffffffff7f6f7f3f2g13/3f3ffeffffffffbf",
  "bf3f3ffeff7fffff3fafbf3fafffffffff7bbfffffffffbfffffbbff7f3bffbfbbffbfbbef3f7fefffffff",
  "3f7ffffeefffffffff7f6f66ffffff7e6f7fff7f77ff7fffffffeg11/77feefeeg20/7g16/eeg16/73337b",
  "f3fb7g10/eff76f6g10/337ffffbffbf367g14/bbg26/afabffffffffefefeeefefefeeafffffabefffafe",
  "ffeeffeg12/ebabeefeefffffffffbfbbffeebbffffbfffffffffbfbfffafabg16/efffafafbfffbfbffff",
  "fffffefeeffffbffffbbfffabeeffebffffbbfffffbffffffffbfbg15/3fff7fffffff7ffff7g15/bf7bg1",
  "4/bf77ffbf7fffbg14/bffbg26/2ff37fffffff6f33366a2fa62ae73fffag10/eefeeffffbffbff3feffbe",
  "efeafff7b73f7ffbg12/73fffffffff7777g216/3f2bfeffffffff2bf63ffff67f2fffff2fa7ffffffffef",
  "eeffffbf7ffbff7f6fe6ffbbff3f3bg11/baeg12/bfeff7baaffeg12/aafffffaefffffbffffaag16/bfff",
  "feffffefbbffffbffffbg137/bbg10/ebffffbfffefeaag11/afeg14/bfffffbbfffffffffbbbfffbfbfff",
  "afffffbfffefffffffbaaffffee7fffffffff7ff76fe7ffefeeg10/effefffffffff77g11/777g19/67f6e",
  "g13/e6f77bafbfeffffffffbbffffffffbebfbfffffeffffffffeffefffffbfffffffefbbeefafbfffbfbf",
  "ffffbffbfbbffbfbg28/bffeffeefeefeefffffefaffaafaffeefeefffffffbffffffffeefffffffbbffff",
  "fbffffeffffffbfaffffffffag112/bafffeffffff7ff7f6feffff33fffffffff7fffffffefffffffff777",
  "ffff7ffff7fafbg20/3ff7ffffffff33f7g27/eeg13/effeeffeg13/eefeg20/6ff6ffff76g11/7ff6f77f",
  "fffffff7f76ffe6g11/6f6ff66g11/777fffff7fff777fffeg16/7776fffff7ffffffffeffff"]

/-- Packed bitset 25 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask25 : Nat := sunMask% [
  "g20/efffffeg17/efeeg16/eeg38/eg114/bg28/efeg16/bg12/eg19/efffffbfffeg124/bg20/bfffffff",
  "ebffbeeg18/bfffefffeg64/bg10/bbfffffbg79/efffefbfffffbg11/bg20/bfffffffeg12/bg15/effff",
  "fffbg23/eg102/bfffefffffeg87/bg20/bfffffffefefbafffffeeg22/ag26/ag64/bg17/bg40/eg11/ef",
  "fefffffffeg35/efffeg60/bfffbg11/efffefeg11/bg11/eg45/eg15/efeffffeeg11/eg26/efeeffffff",
  "fffbffffffeg16/bg170/bg20/bffbg352/eg11/effeffffffffefffffefag11/eeffffbg11/eeg23/eg14",
  "/efffffeg15/abfffffaeg10/eeg26/efbg160/ebg11/ag14/eg43/ag17/bfffffffeg14/efffffefeg11/",
  "effeg63/eg37/eg11/efffffbg12/efbg16/bfffffbg30/bfffffffffeffeg10/beg26/eg174/bbg64/bg1",
  "1/bg52/eg16/eg29/eg33/eg11/effffeeg29/eg39/"]

/-- Packed bitset 26 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask26 : Nat := sunMask% [
  "fffffeffffffffaf2effafaeffafffffef6fffbfbfffafaeffffbfffffffffbf6effbfffffbf3fffffffff",
  "bf2effff2fffffffffeg111/1d0ffffdffff4d2f2ffffffffd5fffff0fag19/5fff7f4f4f6fff1fff0c1f3",
  "fffffff2c1f2f3fff6g13/b73ffff5ffffdfbfff3g12/57f751f3ff7fffffffdfffddfbffd9d3f75ff3fff",
  "55ff7fdfffff7f7f75g12/153ff52f7f7fffdfff6f6fa6ffffff1f7fffffcf252f5f27afffaeffffffff7f",
  "778fcfecff7ffdff7f2dg10/340fff2g20/dffffffff66ffffa6fffffff6ff2ff5ff37fcffecfdffffffff",
  "35fcfff6fcfffcf7ff7ffffffff6ff6fffff2ffffffff4fff56baf7eg13/bafbfee6fffff7f7febffafeea",
  "faefbffaf7f3f3fea2ff6fffffffbbf27ffbfbf6a3f26ef7f2ffffffffaafff6f7ffff37g15/bbbg10/2bf",
  "36bbffbffbffafffffbf2fbf76ff7g11/bfbf677f66afbfafffffffb23ff705fffcf1ffffe3ff663fffe60",
  "g11/02fff6fffffffbffef7ffff7fffffff8fff58cffedddffffffff75g25/33fff7f3f3fffffffa2fffff",
  "67f6772fff6eaaffefbffaf7f3f3ffa2f66ff2ff6a23f3ffffffff67f666f3f2g15/5ffeff7fffefffff2f",
  "fffe2f5fffffdfff2fdfeeefffefffffefff7fffaf5fffff5fff6f7fefbfffff2fdfefffffefffffff3f5f",
  "ffef8fffff9fff4d2f6fffffff7a2fffffffff595fffefafefffffffdf7f7f481f6ff80fffff9f6fdf9fff",
  "791fff4f9f6ffffffffccfffabff7ef9fffffdff3ffffff7fefffffefffddcff678cffacfdffbdffffff88",
  "ff74ffffffd8ff25fdg10/dg17/677f7ef7ffff477f6e6fffe6cedffff67fe7465f67dg11/dfffffcf5f66",
  "fe5ff6e67f67ffffff665fff5f5fffffffff575ff7g108/3fff7fffffff7ffff7g35/d7ffff7bffffdffff",
  "f7ffffffbg15/7g12/52faf7fff3fff6f2f662befe72aeffffbg10/aeefecfbfffdff3f7faaffecff2ff4f",
  "a3ff7ffbfffffffff6fff6fffffffff7ff5g126/efeffefccfffffefffcfdfeeg10/edffffffdddffdfeef",
  "fefcdffddddfffefdffcffdfffffffffdddffdbf9ffdffffffcdafbeffffffdd9ffffccfadffffffcfafac",
  "fdffaddffffdcccfecfebffeaebfffffffffacffbcg12/bfefffbbaffefbbffffffffebffffefaefffffbf",
  "fffag11/bffffffbfffbfaffefbfffefeffffbfffffbfbffebfbg123/899ffff99fffc9bffebbbfee888g1",
  "1/bfeefffffffbffffdfbffffbfffffaaffe8a9fef9fdfffaa9feeafbfefffffffdccfff17fffcffffff57",
  "ff76bffffe17g10/17ffeg12/ddffffd1fff75g10/eddfffff37ff66g12/17fff5bbfffeffffff77ff77ff",
  "ffff26fffff2ff6f66ff76faffaefbffefffffff7aff66fafff6ffff27ffffbf33ff77g31/9ffaeffffeef",
  "ccffffaefaff89feff8fffcf9ffbfffbffdfffffefffffffdffbdffbfbff8ffeg15/ag111/33fffef77fff",
  "7f6ff6ffeffff36ffff37ff7ffffffffeffefbffff7f7ff7bfeff7ffeff6g18/7g11/337fffc9fffcf19g1",
  "5/6aafffffffffebffeef8affcfffffdffffff4c8fedfffffdffffffdd9fffffffff4fff6fffffffffbfff",
  "f5fffeffdffffdffefffeffefffffff44fedf75g10/dffffff7ffdfc5fedff4ffffddfedffdffff47ffdff",
  "5g15/"]

/-- Packed bitset 27 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask27 : Nat := sunMask% [
  "g20/afag11/6fffffffffafbfffffbg15/bfffffff7g11/afffff3fffffffffeg111/9f0ffffdg24/9fbg1",
  "9/5g13/1fff0c1fffffffffac3f6fbg17/bf3ffff5g10/bg12/77f7g21/bg11/3fff75ff7fffffffff7f7g",
  "14/73fff2f7g21/1f7fffffffffbfffffbg13/7g17/7g40/dg26/6fffffbffcg14/bffffffffcffffffff7",
  "g11/6fffffbffffffff4g112/7ffffff77g28/6g30/7g16/77g16/eg149/7g35/7g16/7g19/dg15/bfffff",
  "bfffffffdfffbg31/dfffffffffbfffffbfdg17/dfffef9fffffbg15/7bbg10/bffffffbfffffffffdf7f7",
  "ffffffff8ffffff9fffff9ffff91g16/cg11/9g23/efffffeff6f9dffbffdg22/dcff6ffdg10/dg17/6f7f",
  "7ff7g10/efffffcedffff77feff6ff6fdg29/ee7f6fffffffe6ffff7f7g10/75g111/bg53/7g53/2g17/bb",
  "ffffaaeffffbg10/beeffffbg18/affffa3fffffbfffffffff7g13/7g129/efeffffccg25/eg14/efffffc",
  "dffffddg22/dg328/8fdg16/bffef8acg13/effffffffbffffdg12/befffcfdfefbfdfffaaffefbg12/ecf",
  "ffdg23/d7g11/7ffeg13/dg21/effffffff7ff6g43/67fffff2ff6ffffffffaffbffbffeg14/affffffff3",
  "fffffbfbbg53/aefaffbffeffffffffbffbg27/bfbffbffeg15/ag111/7ffffff7g12/effff36ffff77g11",
  "/effffbffff7f7g11/eg21/7g12/7g11/7g16/6abg16/8bg45/dfff7fffffffffbg23/eg10/e4feff7g18/",
  "7g11/cg11/dffff67fffff5g15/"]

/-- Packed bitset 28 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask28 : Nat := sunMask% [
  "g20/afaeg10/6fffffbfffeffeg14/bf7fffbg17/bffeffff3fffffffffeg111/bg11/efafafffffffff7f",
  "ffffafag25/7f7f7fff3fff3f3fffffffffef7f6fbg17/bg17/bg12/77f7fbfbg20/dffffffff3fff75g12",
  "/7f77g13/73ff72g23/3g11/bfdg20/7bg28/6g40/aeg10/6ffdffbffcfffcg11/dfdfffffcfffff7g14/7",
  "fffffbffffffff6ffff7fff7g19/efffffffff7fefffeg13/7fff7g30/6ffff7g50/6ff7g11/eg11/7fff7",
  "g15/e7g17/eg136/eefffffeffeff6fffffeeffeffffefffff7fffff7ffffffff7g14/667fff7g15/7g29/",
  "dfffffdfeg11/eg15/5fffff7g11/dfeg21/eg10/defefffffff7f6g10/d5g22/dg12/dfffffdffffd5g16",
  "/ccg19/bg23/6g19/bfff7g43/ef7f7eg12/efffefeedffff77feff65f6g21/df7ffefffff77ff7ffffffe",
  "65fff7f7g10/75ff7g108/bg53/7ffff7bg47/2fff7fffffffffbffffbffff2aeffffbg11/efffeg10/7ff",
  "fffffffaffffb7ff7ffbfffffffff7fff7fffffffff7ff7g126/efefffffcg11/dfeg11/effffffffddffd",
  "feeffffddffdfddg22/ddg327/ag11/e9fffefffffeeacg13/eg20/bfffffeffffbfffffbfdfffafffffbg",
  "12/ccg20/efffffeg16/eg18/dffff7g12/dfffffff7ff6g18/7fffffeg18/eefffff2ff6ffffffffefffe",
  "ffffeg11/7ffag14/bfbg39/afffffeefffffffaefaffa9feffefffcffffbffffffdg17/dffbfbffeg18/a",
  "g111/3ffffeffffffffeffefffffffb7fffff7g11/efffffffff7fffffbg29/7g12/7g51/cg17/dg28/7g1",
  "8/eg10/efffeffefffffffe4feff75g20/dffffffffcg11/dffff67g21/"]

/-- Packed bitset 29 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask29 : Nat := sunMask% [
  "g22/bg11/efffffbfffffeefffbbg11/66g23/cffffbg10/7f6g24/7g18/dfffffffffd7ffff7fffff7fdg",
  "11/dfffffffffdg12/7ffff7aff3ffffffffefffeg17/ag17/eg10/76f7ffbg14/afffafbfffeg13/3ff7g",
  "14/bg15/7fbg48/5ff7fbg17/2ffbg20/2g11/bg20/bf7fffbfeg23/d7g16/eg22/eg11/2ffaffag20/eff",
  "e6fafbg24/ag11/767fff7g19/bfffffffff7fbg15/bf7ffbfffffbf7g12/bfffbffffffdffff3fffffffb",
  "ffff7effffeg31/7g15/e7ffff7fff7f66g18/7fffeg17/eg112/7g29/eff6fffffeg10/7fffffffff676g",
  "21/6f7fff6g28/bg35/bg17/bg38/6g12/dfffeffffff6g11/ecg23/efffe7dg11/dfffffdg37/bffbfffb",
  "g11/eff7ff6fffffeg16/32g16/bbff3ff3g19/bffbg20/7ff7ffffff3ff9ff3g10/bfffffffffbfbbf7dg",
  "10/bfffbfb9g16/bfff77g108/bg52/d7ffff7g18/bg29/2ff37g10/bffffffff2fffffffffag11/eeffff",
  "bffffbfffffbaeeg23/7fff2fffffffbff777g552/e9fffeffffffeg12/0ff2g11/aefffffffbf7376cg11",
  "/dffffafff6f3g11/bffffeg17/efffffeg39/77g20/7ff7g18/6bff77cfffffff9ffefa9ffffeffffffff",
  "f6ffffffffcffecffffacg10/2e6ag14/bfb9fffdg31/bfbfffbfffeg13/afffffefffcg17/eg19/afffcg",
  "126/3ffffeg18/3g28/e7g10/77g23/3g11/3g20/bfeg29/cg16/eg23/6dffff6g11/7ffff7g12/eg17/ef",
  "f6g14/effffffffef7eg20/7ffefffffeg13/"]

/-- Packed bitset 30 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask30 : Nat := sunMask% [
  "g51/bbg41/bg10/7g113/3g48/eg58/7g81/5g22/bg23/3g11/bg20/bg31/dg55/bffag26/ag26/bg158/7",
  "g16/7g11/6g18/7fffeg17/eg145/7g28/6g27/7g28/bg92/7g12/dg10/6g11/ecg28/7g12/dfffffdg37/",
  "bffbfffbg23/eg34/bfff3g238/bg53/7g53/3fff7g10/bffffffff2g21/eeffffbffffbffffffffeg23/7",
  "fff3g10/7f7g552/effffeffffffeg15/ag26/eg16/efffffbg34/efffffeg61/7g21/6fffffdfffffffdf",
  "fffabffffeg18/cffecffffacg28/bfb9fffdg33/bfffbfffeg13/bfffffffffcg37/afffcg126/3g23/3g",
  "28/e7g11/7g23/3g11/7g20/bfeg29/cg41/dffff7g16/7g33/7g47/7g22/"]

/-- Packed bitset 31 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask31 : Nat := sunMask% [
  "g46/eeg16/eeg85/dfffffffffdg13/dg40/affbg30/eg29/eg19/efffffbfffeg98/dg22/affbg20/bg11",
  "/bg20/bfffffbfeg64/eg11/bffaffag91/bg32/bfffffbg14/bg23/bg255/effffffffeg50/eg64/bg73/",
  "eg43/efffeg60/bfffbg11/efffffeg23/ag104/bfffffdg10/bffffffdg130/bg52/dg24/bg29/affbg11",
  "/bffffffffeg21/eeffffbffffbfffffbaeg28/ag565/ebg10/eg15/eg20/bg17/dffffag40/efffffeg84",
  "/bg15/efedg14/eg11/edffffbdg10/befbg16/bdg35/bfffffffffeg13/bg27/eg23/eg126/bg23/bg65/",
  "bg11/bg22/eg29/cg16/eg29/eg50/eg23/eg46/"]

/-- Packed bitset 32 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask32 : Nat := sunMask% [
  "g22/bg11/efffffbfffffeeg41/effffbg10/7g113/3g30/eg34/bg18/eg19/bff7g14/bg15/7fbg48/5ff",
  "7g19/2g23/3g11/bg20/bf7g70/eg11/affbffbg26/ag26/bg12/7ffff7g29/7g19/7ffbg36/7g12/7efff",
  "feg31/7g16/7ffff7ffffff7g18/7fffeg160/eff6fffffeg22/6g21/6f7fff7g28/bg35/bg17/bg38/eg1",
  "2/dg10/6g12/dg28/7g12/dfffffdg40/bfffbg11/eff7ff6g91/7g12/9g28/7dg16/b9g21/7g108/bg53/",
  "7ffff7g48/2ff37g10/bffffffff2g21/eeffffbffffbffffffffeg27/3g10/7f7g552/eg11/eg15/eg38/",
  "dffffafffffbg34/efffffeg61/7ff7g18/7fffffcfffffffdg10/efffffffff6ffffffffeffecffffbdg1",
  "2/6ag14/bfb9g45/eg13/afffffffffcg37/afffeg126/3ffffeg18/3g29/7g11/7g23/3g11/3g52/cg40/",
  "6fffff7g16/7g33/7g47/7g22/"]

/-- Packed bitset 33 in the quad geo3r07pos x certificate. -/
noncomputable def certificateQuadGeo3R07PosXMask33 : Nat := sunMask% [
  "g40/bg53/bg10/7f7g43/dfffffffffdg13/dg34/7ffff7fff3g104/7ff7g81/5g22/bg23/2g11/bg20/bf",
  "7g47/eg37/affag53/bg158/7g16/7ffff7g25/7fffeg17/eg112/7g32/7g28/6g23/7fff7g145/6g11/ee",
  "g28/7g59/bfffbg14/7ff6g41/bff3g238/bg52/d7ffff7g48/3ffb7g10/bffffffff2g21/efffffbffffb",
  "ffffffffeg27/3fffffffbff77g553/eg11/eg12/ag41/dffffefffffbg34/efffffeg61/7g21/6fffffdf",
  "ffffff9ffffedffffeg21/ecffffbdg28/bfb9g35/bfffffbfffeg13/bg47/afffeg126/bg23/3g29/7g11",
  "/7g23/3g11/3g20/bfeg29/cg46/7g11/7ffff7g33/6g47/7g22/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R07PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R07PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R07PosXMask2
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R07PosXMask3
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := certificateQuadGeo3R07PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo3R07PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo3R07PosXMask6
private noncomputable def m9 : Nat := certificateQuadGeo3R07PosXMask7
private noncomputable def m10 : Nat := certificateQuadGeo3R07PosXMask8
private noncomputable def m11 : Nat := certificateQuadGeo3R07PosXMask9
private noncomputable def m12 : Nat := (sunMask% ["g3240/"])
private noncomputable def m13 : Nat := certificateQuadGeo3R07PosXMask10
private noncomputable def m14 : Nat := certificateQuadGeo3R07PosXMask11
private noncomputable def m15 : Nat := certificateQuadGeo3R07PosXMask12
private noncomputable def m16 : Nat := certificateQuadGeo3R07PosXMask13
private noncomputable def m17 : Nat := certificateQuadGeo3R07PosXMask14
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := certificateQuadGeo3R07PosXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo3R07PosXMask16
private noncomputable def m20 : Nat := (sunMask% ["g3240/"])
private noncomputable def m21 : Nat := (sunMask% ["g3240/"])
private noncomputable def m22 : Nat := (sunMask% ["g3240/"])
private noncomputable def m23 : Nat := (sunMask% ["g3240/"])
private noncomputable def m24 : Nat := certificateQuadGeo3R07PosXMask17
private noncomputable def m24c0 : Nat := certificateQuadGeo3R07PosXMask18
private noncomputable def m25 : Nat := certificateQuadGeo3R07PosXMask19
private noncomputable def m26 : Nat := certificateQuadGeo3R07PosXMask20
private noncomputable def m27 : Nat := certificateQuadGeo3R07PosXMask21
private noncomputable def m28 : Nat := certificateQuadGeo3R07PosXMask22
private noncomputable def m29 : Nat := certificateQuadGeo3R07PosXMask23
private noncomputable def m30 : Nat := certificateQuadGeo3R07PosXMask24
private noncomputable def m31 : Nat := (sunMask% ["g3240/"])
private noncomputable def m32 : Nat := (sunMask% ["g3240/"])
private noncomputable def m33 : Nat := (sunMask% ["g3240/"])
private noncomputable def m34 : Nat := certificateQuadGeo3R07PosXMask25
private noncomputable def m35 : Nat := certificateQuadGeo3R07PosXMask26
private noncomputable def m36 : Nat := certificateQuadGeo3R07PosXMask27
private noncomputable def m37 : Nat := (sunMask% ["g3240/"])
private noncomputable def m38 : Nat := (sunMask% ["g3240/"])
private noncomputable def m39 : Nat := certificateQuadGeo3R07PosXMask28
private noncomputable def m40 : Nat := certificateQuadGeo3R07PosXMask29
private noncomputable def m41 : Nat := certificateQuadGeo3R07PosXMask30
private noncomputable def m42 : Nat := certificateQuadGeo3R07PosXMask31
private noncomputable def m43 : Nat := certificateQuadGeo3R07PosXMask32
private noncomputable def m44 : Nat := certificateQuadGeo3R07PosXMask33

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 32219, 25461, 47167, 25329, 115789, 198464, 25526, 189177, 8260, 277982, 74582, 92310,
    192631, 76718, 198484, 198507, 27463, 47116, 94445, 309, 198524, 50805, 203229, 27374, 79830,
    519, 198537, 79607, 51951, 175145, 74660, 256034, 39395, 150880, 50784, 95892, 198544, 163195,
    222343, 198592, 8725, 192696, 231933, 100260, 198620, 154497, 8837, 31816, 283505, 211169,
    724, 249741, 9669, 70950, 198656, 9022, 76839, 116330, 25641, 48567, 237483, 137790, 60072,
    9986, 229255, 198707, 28885, 9554, 28772, 131099, 180806, 28677, 82917, 21110, 145642, 70703,
    21015, 143743, 128988, 198730, 110272, 118214, 70901, 76854, 145330, 80291, 28924, 228210,
    47634, 9925, 154586, 70933, 1185, 185684, 145314, 60451, 219250, 21325, 175196, 29146, 198793,
    75070, 26347, 1063, 228318, 103078, 9650, 75995, 230685, 145545, 116055, 52368, 70927, 1158,
    33199, 71209, 92405, 27670, 47624, 198815, 1654, 141243, 21295, 1175, 151084, 1670, 218179,
    3116, 168818, 72406, 198873, 96217, 269249, 198911, 82476, 107600, 198825, 198949, 10962,
    228881, 110556, 204996, 26161, 110586, 110867, 152137, 271521, 152153, 49606, 71937, 175297,
    168863, 38882, 198857, 258736, 124213, 40410, 154858, 274205, 137202, 124012, 109439, 194226,
    21773, 143065, 77928, 124243, 72570, 10359, 27765, 254049, 23036, 275953, 41214, 3369, 131237,
    119858, 147502, 229496, 47748, 184509, 145788, 61499, 47456, 155252, 29293, 198847, 219562,
    131433, 166693, 166718, 33755, 116296, 46097, 53118, 278001, 175325, 222444, 212996, 199644,
    219392, 232151, 163914, 129384, 163942, 131531, 240276, 205793, 122152, 13958, 4986, 50113,
    137964, 244817, 107715, 204350, 104859, 37651, 204941, 139027, 14002, 72997, 266461, 87058,
    151736, 147669, 22824, 26264, 63596, 199385, 41581, 29986, 116742, 83946, 156461, 46286,
    61207, 21725, 1719, 198886, 198940, 71813, 110670, 2188, 244801, 50945, 246081, 76245, 116900,
    23050, 11784, 75371, 199062, 136102, 199171, 247980, 124634, 61128, 199219, 248290, 39001,
    221731, 146267, 184460, 86056, 221744, 3622, 199610, 119059, 204843, 75523, 131830, 138670,
    53871, 158587, 29870, 193331, 87257, 182183, 80938, 3974, 131932, 218003, 62386, 147108,
    199286, 13415, 107694, 36001, 199097, 49002, 206436, 40848, 81132, 240958, 12498, 158111,
    63481, 199701, 311397, 86733, 235597, 199724, 146504, 112530, 219702, 86744, 93258, 112566,
    41031, 109502, 254097, 104937, 169648, 169140, 271930, 86786, 3044, 116758, 11646, 196373,
    63069, 2255, 48770, 75339, 71400, 28976, 61982, 23067, 163382, 198107, 30143, 166664, 192809,
    117040, 105056, 117079, 75497, 41305, 2608, 3738, 3744, 102420, 163679, 169393, 3798, 34243,
    3850, 199654, 62260, 199084, 37548, 111036, 79994, 199270, 107863, 46338, 194088, 63867,
    26802, 249192, 175545, 163707, 199296, 141411, 4970, 131946, 123236, 72832, 61671, 4229, 4298,
    199318, 138441, 199340, 12470, 86613, 199673, 11499, 199369, 179182, 33952, 4448, 199437,
    129337, 52970, 10122, 29249, 118272, 182052, 158272, 199859, 4887, 37028, 265409, 119221,
    97287, 55174, 175480, 118358, 105207, 107676, 97341, 2812, 40721, 61659, 155295, 72229,
    246298, 87047, 83863, 80040, 188522, 41866, 274284, 327490, 98020, 324731, 143878, 318795,
    221862, 236836, 276660, 200191, 196426, 206212, 142597, 200223, 200234, 200243, 78338, 14479,
    164221, 5287, 64658, 285357, 14553, 225412, 316772, 64773, 78380, 319800, 200272, 147778,
    64876, 261905, 159451, 263960, 327624]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [310781, 311656, 225496, 314316, 193560, 197708, 293175, 176203, 194579, 65114, 35782, 266836,
    325972, 200387, 186487, 148003, 286617, 106099, 301667, 289940, 108227, 200435, 188592,
    191767, 250139, 193391, 200457, 282919, 200490, 242530, 148146, 42424, 306831, 200501, 257924,
    73333, 200540, 27966, 291009, 154218, 200566, 200585, 246544, 186591, 159946, 73396, 191875,
    109715, 274626, 268367, 272234, 200736, 200762, 200787, 106565, 42678, 246689, 281856, 250392,
    252143, 298076, 279629, 193294, 130648, 125768, 295257, 128524, 281910, 324495, 300746,
    314822, 240721, 314241, 137600, 164613, 309383, 92933, 278439, 293294, 278452, 267231, 327324,
    73628, 321749, 27979, 209499, 125940, 285492, 308775, 287794, 200931, 299115, 6468, 200970,
    140175, 200976, 6562, 276869, 201033, 206871, 254720, 276884, 113247, 215214, 36285, 193030,
    209585, 294606, 201097, 113317, 201107, 299376, 310497, 187052, 201164, 304398, 201168,
    201197, 136685, 292807, 275793, 307016, 212713, 201210, 197480, 148738, 321262, 148846,
    246853, 309601, 201276, 197811, 265320, 177279, 275022, 250730, 170551, 201331, 269907,
    201344, 277812, 201375, 43790, 153341, 265799, 28094, 267295, 313838, 328635, 271598, 84464,
    117659, 67303, 113572, 113606, 67333, 67395, 149185, 272925, 140692, 220724, 38179, 277416,
    57130, 34719, 201573, 67832, 311844, 328647, 305606, 184246, 201594, 201612, 134192, 259058,
    34744, 205581, 215505, 235869, 201754, 126942, 149343, 313626, 205633, 126959, 68107, 244248,
    201791, 195666, 44400, 17170, 203992, 288024, 17247, 7820, 258413, 198342, 201887, 201909,
    201930, 201946, 313802, 279956, 161727, 201968, 143427, 130249, 201996, 90040, 285108, 127068,
    114717, 173261, 17606, 228916, 210270, 68367, 263135, 153635, 279906, 223316, 174533, 129256,
    202060, 57810, 179907, 202137, 202153, 202170, 301440, 17765, 141100, 202211, 17795, 202236,
    114966, 17812, 114991, 236770, 210351, 202454, 174632, 202488, 92221, 326649, 221199, 165208,
    278991, 99249, 243598, 215933, 99348, 211735, 310542, 239060, 243639, 202591, 313182, 202597,
    196042, 78877, 202656, 127651, 202688, 134915, 99527, 99544, 216046, 202707, 245672, 202742,
    31581, 267823, 269223, 268123, 216095, 202812, 108416, 79009, 69343, 221380, 202838, 253133,
    243752, 135070, 324174, 323407, 202889, 104017, 273705, 202912, 27230, 107188, 202938, 248065,
    183415, 202966, 76624, 190428, 128928, 327993, 286001, 90977, 107244, 210967, 298856, 203002,
    227986, 180225, 315374, 162921, 100046, 45494, 100075, 163038, 178838, 239357, 290498, 192596,
    306679, 163111, 115764, 45644, 203116]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [58931, 74550, 25256, 25273, 49430, 203126, 74529, 25438, 115851, 123723, 51687, 203152, 94354,
    165421, 203151, 203184, 203177, 31679, 109792, 69972, 79173, 154021, 272, 115820, 118667,
    39177, 92703, 20370, 25515, 8545, 51606, 75866, 92340, 70528, 399, 49927, 27378, 27443, 407,
    51918, 102336, 217555, 51770, 8704, 240062, 70076, 691, 52633, 20557, 33302, 554, 85213,
    223820, 92374, 156826, 8291, 59170, 59499, 50907, 130371, 26321, 184393, 45929, 80235, 102901,
    27555, 52418, 151231, 203274, 8324, 95830, 76131, 82849, 1493, 203302, 82936, 107527, 130987,
    116231, 100617, 203379, 207124, 203244, 26032, 9537, 206344, 1300, 82458, 129615, 154663,
    26408, 168764, 9603, 9616, 263662, 70804, 203363, 59604, 52667, 188947, 76875, 241886, 81923,
    70577, 93332, 154650, 77385, 52565, 27610, 93363, 110307, 9134, 203500, 120630, 28613, 82281,
    70737, 33259, 74841, 213097, 59969, 22966, 240423, 232065, 46198, 1545, 45958, 116141, 118171,
    9156, 77164, 165468, 229223, 203510, 218697, 146724, 21782, 26481, 33699, 3443, 175619,
    112280, 185913, 188490, 53881, 4994, 105303, 123475, 37822, 203317, 25693, 71075, 49974,
    91321, 165706, 96207, 110368, 52912, 52738, 52340, 75076, 52782, 248343, 61224, 173499, 60895,
    206614, 4819, 75228, 3305, 93593, 10469, 217508, 146194, 71483, 152209, 185194, 206103,
    224619, 78032, 234983, 97246, 80724, 119242, 111099, 13452, 2828, 72886, 61707, 206585, 63454,
    163978, 117413, 139014, 203646, 112495, 156490, 203464, 49841, 50339, 73077, 199410, 119076,
    198703, 82951, 223838, 144183, 116079, 59626, 25862, 154625, 60543, 246037, 131284, 261137,
    79701, 53306, 205027, 152044, 61053, 203578, 144503, 188310, 37235, 206084, 77524, 23142,
    306269, 246249, 26683, 40548, 55794, 146251, 116201, 13807, 213369, 100907, 54982, 165868,
    33825, 158347, 141598, 128437, 55164, 40284, 97321, 203593, 230526, 189056, 214365, 33896,
    81029, 158620, 175777, 83227, 107702, 22662, 135468, 107967, 158409, 236177, 100951, 81108,
    152473, 219492, 62716, 155313, 121797, 124803, 169427, 63954, 260790, 248389, 256945, 152574,
    245646, 203654, 203445, 104901, 158729, 83323, 54124, 239942, 77767, 179206, 12838, 73062,
    132031, 77800, 328661, 324413, 84046, 64500, 206231, 327747, 325231, 167481, 147827, 205276,
    193546, 327242, 98405, 23818, 250124, 318172, 42271, 323509, 65298, 65526, 324893, 159740,
    246537, 221912, 317544, 132839, 268597, 155532, 301300, 207857, 302327, 98728, 273987, 200735,
    15216, 302344, 267113, 265681, 269789, 236538, 320839, 43350, 319882, 300794, 315294, 259890,
    207798, 203861, 193112, 296251, 277767, 148874, 175024, 92053, 253309, 164677, 38063, 189460,
    155822, 143574, 113713, 67798, 205557, 57297, 114112, 135668, 292276, 67946, 226955, 78753,
    187687, 207773, 295443, 269181, 304075, 177720, 161711, 264737, 210367, 204042, 68550, 18388,
    247504, 18572, 127527, 211770, 319076, 324428, 162711, 234621, 268153, 210999, 115660, 69640,
    234840, 20069, 135280]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [8082]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47, 69880, 69909, 35169, 35562, 204106, 25774, 20318, 25452, 8173, 204293, 91170, 59098,
    118533, 9734, 100292, 115860, 51844, 304241, 154550, 1683, 905, 96180, 100417, 52821, 92420,
    38924, 83422, 51349, 259580, 41321, 12213, 77659, 26926, 107457, 70552, 38774, 208100, 94370,
    96284, 145968, 204149, 22327, 53373, 137097, 110825, 241938, 22444, 45858, 100582, 199579,
    158031, 163640, 3776, 194262, 35270, 96602, 13501, 102156, 257786, 147916, 98382, 198164,
    16353, 195461, 78704, 311976, 84632, 117900, 161932, 227278, 180747, 234411, 290283, 45264,
    45650]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [8082]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [69881, 28288, 240045, 69909, 69937, 35562, 8173, 82187, 75805, 266584, 20318, 102549, 28511,
    145167, 35919, 32237, 8493, 145242, 100292, 115860, 118533, 153979, 47309, 60130, 102382,
    247936, 154550, 247962, 22181, 48095, 304241, 70552, 21128, 52821, 9734, 905, 253256, 189048,
    259580, 136965, 40935, 141190, 48556, 29429, 145378, 208100, 49553, 22167, 1683, 96284,
    145968, 29472, 118589, 118342, 51349, 241938, 22444, 82298, 45858, 86281, 146960, 199579,
    163640, 41650, 37487, 206168, 143489, 14042, 169705, 14944, 246593, 173098, 67178, 16353,
    31206, 78704, 136905, 153433, 311976, 227278, 207786, 275606]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 69880, 74550, 58931, 115793, 51686, 109792, 31675, 204106, 25774, 266584, 51651, 153968,
    8545, 52132, 123723, 107457, 51918, 70528, 51606, 26032, 33551, 163176, 28835, 51921, 91170,
    20370, 289, 59098, 165426, 70072, 294978, 8718, 207929, 695, 554, 184393, 9734, 8274, 141190,
    59499, 204618, 197209, 26140, 118667, 50907, 82281, 80476, 77385, 82458, 52633, 70577, 156668,
    74870, 1418, 52738, 151231, 81923, 102580, 9630, 84908, 9537, 102901, 52821, 52565, 107474,
    100417, 9134, 59610, 28871, 39885, 204607, 94370, 74841, 120364, 249182, 198634, 8991, 21380,
    188491, 83916, 203317, 100727, 80235, 229223, 25902, 163490, 50988, 219445, 146991, 46121,
    185194, 197231, 112256, 199628, 61707, 4994, 22004, 219493, 4511, 96876, 111216, 175829,
    37822, 146678, 22157, 165706, 110368, 207298, 116141, 22167, 83422, 175239, 61222, 151167,
    199440, 129727, 204732, 61069, 40159, 40207, 120505, 91580, 146251, 10766, 116201, 35990,
    199583, 239486, 208502, 199840, 13839, 82020, 100907, 54982, 123193, 55954, 124481, 34330,
    158409, 13457, 5020, 100951, 111150, 218714, 26926, 204959, 13624, 4469, 252512, 197239,
    37774, 4641, 73077, 146702, 198703, 151092, 48057, 203352, 1358, 59618, 206705, 76165, 142521,
    147439, 4819, 75228, 93593, 29504, 53314, 265546, 61303, 77076, 77998, 216883, 274212, 48762,
    10454, 157641, 135968, 3496, 3508, 251897, 138245, 281362, 306269, 10634, 185094, 269271,
    23226, 146314, 206103, 204851, 30351, 29792, 3790, 234983, 206126, 80724, 237815, 163934,
    37507, 55125, 79449, 208221, 111666, 117342, 274237, 205114, 82042, 139014, 22114, 315415,
    84046, 73238, 87708, 168606, 225336, 105830, 206231, 64580, 144361, 98382, 23818, 318172,
    42271, 106089, 191758, 176398, 254572, 148396, 176557, 322882, 186620, 200802, 300416, 217596,
    98925, 27033, 141957, 133274, 291049, 311006, 250479, 278410, 301157, 222792, 165975, 316609,
    192194, 292935, 193112, 16073, 312972, 170665, 155822, 16386, 217356, 56898, 283829, 67496,
    80112, 209926, 67800, 121883, 78704, 268517, 68001, 325650, 32182, 167068, 68131, 211634,
    205722, 149485, 311976, 204013, 123345, 177720, 260333, 210284, 215718, 327128, 78841, 57999,
    218918, 302173, 119610, 327018, 141124, 185271, 171519, 319076, 216102, 109330, 115660,
    102021, 150629, 315937, 273477]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [25273, 115851, 35164, 35169, 8173, 25438, 28376, 203152, 165421, 184037, 203177, 204293, 69972,
    39177, 203151, 75901, 92340, 203184, 115820, 25452, 102336, 33298, 130987, 142164, 8690,
    166046, 20557, 157546, 27555, 1693, 70110, 49927, 28613, 93332, 197997, 45929, 26321, 116231,
    1493, 154663, 59969, 3443, 112280, 123475, 8324, 38856, 115860, 244792, 1300, 45958, 9156,
    156826, 82849, 154650, 165468, 1918, 203555, 2373, 199193, 63454, 105303, 40935, 25693, 70804,
    1545, 50917, 223838, 75076, 100616, 203510, 248343, 79701, 130400, 10469, 144503, 206084,
    22444, 100582, 41321, 78032, 213369, 13452, 2828, 163978, 274268, 112663, 63028, 328661,
    318139, 172685, 42201, 98405, 65298, 273987, 159924, 6139, 259890, 155642, 16353, 195461,
    57233, 205557, 114112, 67946, 78753, 187687, 308368, 121964, 322946, 167848, 290283, 45264,
    239885, 135280]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [81873, 228146, 35169, 35164, 184037, 204301, 28376, 206554, 49460, 27292, 203177, 20160, 440,
    75901, 94355, 39177, 47079, 85103, 109887, 20495, 121679, 8690, 28314, 403, 47309, 197997,
    79335, 52438, 31830, 9773, 36183, 72343, 20223, 70110, 115860, 247965, 45929, 244792, 163264,
    9000, 990, 1565, 39724, 211326, 205920, 13613, 93364, 145471, 151320, 1693, 104214, 143031,
    77824, 50161, 274040, 168940, 206021, 50040, 80851, 3388, 48842, 23158, 54588, 120098, 41321,
    228991, 211377, 103253, 208531, 55114, 111088, 40318, 199134, 71601, 13643, 94749, 65298,
    42798, 291071, 248979, 282984, 322125, 136430, 187258, 241213, 58453, 215916, 202503, 19179,
    45264, 206309]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [81873, 228146, 25273, 35169, 35164, 184037, 204301, 203152, 49460, 27292, 20160, 440, 165421,
    75901, 69972, 130987, 100220, 20495, 121679, 142164, 8690, 166046, 49927, 51828, 102336,
    206361, 74641, 28744, 70110, 206325, 45929, 45958, 151320, 100616, 84782, 228254, 31830,
    197997, 25452, 275742, 9517, 247965, 145381, 27555, 244792, 116079, 156826, 28613, 143031,
    146793, 163658, 71064, 1300, 39692, 223838, 9773, 36183, 203510, 248343, 185727, 168940,
    79701, 211326, 194402, 206393, 36847, 151595, 41321, 158303, 211377, 111088, 117282, 63454,
    62962, 107758, 42201, 98405, 268701, 139973, 6139, 88923, 241213, 167848, 45264]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [25273, 115851, 20160, 8173, 69937, 25438, 35562, 94355, 28376, 286, 203177, 39177, 69972,
    75903, 102336, 70273, 20557, 85103, 20253, 130987, 39636, 70552, 990, 27697, 1693, 9587,
    197997, 70110, 102825, 1565, 93332, 9773, 123473, 22879, 131791, 28314, 38856, 115860, 47309,
    1300, 9000, 77824, 165468, 28957, 219238, 80655, 105303, 40935, 8324, 21223, 192764, 27555,
    45958, 116079, 52438, 173813, 60895, 213667, 22414, 78032, 163640, 103253, 117413, 13643,
    4586, 130968, 26054, 1427, 49974, 223838, 203500, 21274, 36183, 39726, 60673, 1749, 206021,
    53306, 173922, 216325, 30066, 136315, 10469, 53551, 163822, 206090, 241938, 54588, 108618,
    211377, 208531, 55114, 151618, 111088, 13501, 185410, 112663, 87385, 63028, 141839, 159225,
    65298, 301997, 214997, 285487, 238311, 177539, 121110, 187687, 322950, 328672, 281517, 303363,
    117900, 239282, 135280]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [8082]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [69880, 58931, 49430, 25256, 25273, 8173, 25438, 115851, 35562, 69937, 51686, 28376, 203177,
    123723, 25774, 20226, 31675, 266584, 39177, 69972, 51606, 8545, 118667, 272, 107457, 115820,
    25515, 92340, 141190, 70528, 8493, 59098, 102336, 51918, 115860, 102382, 130968, 26017, 20557,
    207933, 70110, 74799, 36472, 39247, 223820, 184393, 26032, 244405, 203274, 104131, 554, 70552,
    1418, 79926, 9734, 52633, 130987, 691, 48724, 9537, 151231, 204121, 9603, 9616, 104602, 9134,
    206501, 76875, 77385, 145679, 50907, 26321, 21158, 1683, 48095, 93332, 154650, 70737, 26140,
    39885, 74870, 52565, 38856, 95256, 48505, 82458, 165468, 229223, 145505, 100292, 219289,
    21493, 1014, 217675, 48556, 26054, 208100, 1427, 39864, 1545, 102825, 223838, 207308, 45958,
    118171, 22167, 52821, 96028, 105303, 203317, 131791, 8324, 151092, 166080, 110368, 52912,
    1300, 138527, 143778, 60895, 135356, 26481, 206395, 53373, 163490, 50988, 239409, 3443,
    175619, 34057, 85938, 4994, 206585, 163978, 40935, 117413, 4586, 63028, 46198, 59718, 21380,
    203500, 116079, 75076, 142237, 50145, 86125, 61224, 173499, 86141, 93593, 144622, 129723,
    204732, 173922, 169535, 131325, 10469, 259580, 53578, 21924, 48842, 45858, 71483, 146960,
    35991, 271282, 78032, 34196, 163640, 136965, 40819, 268754, 135468, 5020, 13501, 26926,
    139014, 219493, 203638, 169427, 112495, 96712, 147688, 83323, 54124, 252512, 77769, 112663,
    97688, 175774, 37774, 199410, 55711, 49974, 165706, 96207, 1358, 52340, 3122, 166613, 142521,
    223601, 46016, 79701, 11018, 53306, 297691, 208046, 36221, 146840, 136244, 71435, 154697,
    157928, 122430, 32845, 241938, 120505, 48822, 26683, 54588, 146251, 108848, 116201, 108618,
    54905, 199579, 13807, 54982, 33825, 37487, 55125, 274143, 2828, 35270, 158409, 81108, 218714,
    207434, 152473, 281611, 175802, 143489, 63954, 105365, 152574, 158140, 249905, 112596, 179206,
    87360, 87385, 14042, 328661, 314538, 169705, 84046, 208855, 172685, 327747, 254318, 98382,
    323509, 325421, 297983, 35361, 14944, 246537, 155532, 301300, 207857, 104330, 254572, 193717,
    66064, 141957, 221955, 6312, 238311, 190857, 80092, 66842, 16073, 155642, 170539, 88688,
    220634, 16153, 173098, 245524, 67170, 190878, 280994, 73712, 78649, 16353, 155822, 267349,
    283816, 31206, 269941, 80112, 308274, 67800, 121883, 78704, 57297, 277085, 67946, 121110,
    226955, 187687, 68131, 211634, 7799, 195713, 24713, 311976, 264737, 277458, 177921, 157329,
    210367, 322183, 297635, 259279, 190383, 69010, 202785, 48262, 162711, 19297, 258785, 282450,
    104051, 268244, 183458, 316753, 207660, 173591, 118095, 69684, 251873, 135280]
private theorem eq13 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [74550, 69909, 74529, 32237, 94354, 85103, 203160, 75903, 27433, 154320, 51770, 188994, 399,
    154021, 75805, 203184, 145167, 28511, 109792, 92703, 27378, 203151, 27443, 118533, 49927,
    59499, 60130, 8291, 79624, 22181, 50825, 247962, 59969, 20370, 25586, 29429, 49553, 156826,
    82849, 37822, 33298, 27555, 144456, 48458, 27697, 120077, 59604, 84838, 28613, 82281, 253256,
    213097, 218697, 111099, 61707, 47309, 8704, 145378, 80235, 206344, 9056, 232065, 25693, 71075,
    8928, 52418, 52667, 188973, 60543, 248343, 146724, 60872, 151166, 83486, 118342, 61053,
    136315, 222713, 207413, 86281, 222401, 152209, 206103, 224619, 158347, 188490, 206168, 72886,
    155313, 37692, 245646, 203654, 203445, 156490, 158729, 203464, 147388, 56057, 248566, 83916,
    208429, 64500, 205308, 65298, 250227, 267113, 233660, 38061, 189460, 315883, 143574, 68001,
    207750, 295443, 177720, 161711, 161905, 303363, 204042, 227278, 247504, 324428, 268153,
    234840, 45650]
private theorem eq14 : m13 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [47, 20160, 74548, 32237, 94355, 51585, 75903, 70273, 203184, 33551, 75805, 118533, 35600,
    52044, 79624, 145167, 109926, 109792, 91170, 163176, 294978, 121679, 59969, 80476, 77824,
    49553, 27697, 21274, 156668, 204607, 36942, 27555, 8991, 990, 84838, 39636, 188973, 248343,
    29504, 136315, 22414, 10766, 185410, 123473, 37822, 102901, 22157, 144456, 9056, 203352,
    204618, 120077, 9773, 121645, 206015, 77076, 10395, 30066, 222713, 40207, 219445, 86283,
    206103, 199628, 82020, 188491, 185390, 97258, 61707, 111150, 96876, 83916, 139086, 91822,
    65298, 176398, 253875, 27033, 267112, 301157, 16386, 68001, 149485, 177720, 303363, 248485,
    268439, 109330, 127852, 293984]
private theorem eq15 : m13 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [47, 74550, 204106, 32237, 94354, 203160, 203151, 51770, 25452, 154021, 203184, 399, 33551,
    27378, 27443, 118533, 109792, 91170, 49927, 294978, 198634, 22181, 59969, 20370, 80235, 1493,
    129615, 75866, 33298, 59499, 82849, 70577, 154663, 204607, 37822, 8704, 27555, 204618, 59604,
    156826, 28613, 82281, 188491, 72886, 61707, 185410, 123475, 145378, 102901, 25693, 71075,
    203352, 52738, 116141, 52782, 52667, 248343, 151167, 131284, 77076, 10395, 144503, 207413,
    206084, 152209, 10766, 206103, 13448, 274237, 111150, 248566, 50339, 64500, 65298, 273987,
    259890, 189460, 195461, 114112, 135668, 295443, 149485, 177720, 161907, 216736, 317788,
    324428, 115660, 45650]
private theorem eq16 : m13 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [20160, 8126, 74548, 20105, 69909, 32237, 51585, 65, 94355, 85103, 75903, 399, 27433, 154021,
    145138, 51770, 25478, 70273, 28511, 203151, 203160, 145167, 27376, 27443, 35600, 109926,
    52044, 22181, 21305, 77824, 8291, 26313, 275742, 39443, 184925, 79624, 990, 27414, 27697,
    47236, 59969, 248343, 121679, 27555, 1123, 144456, 84838, 253256, 204607, 188973, 93082,
    182009, 23010, 207852, 10766, 25586, 33298, 47309, 29429, 9056, 45948, 39691, 52667, 146724,
    151166, 136315, 222713, 22414, 219447, 222401, 245437, 224619, 82020, 158351, 185390, 206168,
    37692, 199401, 119272, 139086, 208429, 159653, 159839, 267112, 265337, 295831, 303363, 265058,
    268439, 324428, 127852, 45650]
private theorem eq17 : m13 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [8082]
private theorem eq18 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, -1, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [81873, 20, 47, 35164, 115793, 80366, 51570, 92361, 184037, 51602, 266584, 49460, 109792,
    204301, 204104, 165421, 27292, 20370, 8274, 75866, 198507, 47116, 206325, 70214, 109827,
    79302, 33551, 20495, 27360, 153968, 79828, 51951, 59219, 94445, 59139, 20436, 95892, 82214,
    8690, 8718, 100235, 207929, 271492, 180361, 157617, 48591, 93416, 237483, 85607, 122341,
    137790, 91170, 102580, 59946, 181590, 84782, 143031, 197209, 198703, 100727, 1402, 22149,
    74841, 94501, 45929, 38882, 3108, 151092, 244792, 54252, 71224, 100616, 28744, 52376, 109958,
    145381, 80235, 71064, 1285, 203352, 141243, 100417, 116079, 85445, 168828, 107474, 163264,
    71075, 28871, 213642, 35950, 27581, 21295, 198634, 82953, 151320, 208111, 27597, 103078,
    80831, 214191, 50169, 61215, 1719, 142521, 21599, 86822, 22261, 50040, 129710, 53223, 110590,
    252219, 208042, 213110, 53426, 21897, 36847, 205027, 152115, 147524, 156968, 141322, 61895,
    50938, 41631, 274205, 173813, 198914, 61237, 151877, 168940, 191230, 1789, 173831, 196373,
    146793, 3388, 147502, 38973, 163490, 71937, 48846, 23166, 248300, 23226, 146267, 53118,
    214300, 230916, 146314, 35990, 199013, 86056, 199583, 206103, 87223, 3652, 55924, 4887, 34243,
    208654, 211377, 86539, 188491, 92592, 206126, 122118, 55954, 96485, 199084, 2690, 101808,
    55174, 224999, 147066, 175329, 55238, 175507, 129795, 138672, 81045, 206378, 34330, 13624,
    4469, 72343, 169140, 37822, 83916, 83946, 146678, 14048, 189269, 137189, 185727, 147439,
    52970, 118322, 83046, 116296, 46121, 2502, 197231, 271075, 239486, 12101, 82624, 199610,
    185888, 30351, 75523, 12115, 261549, 92617, 37489, 228996, 144674, 86973, 206154, 40284,
    206427, 103332, 3940, 138955, 80922, 55274, 41423, 30487, 96539, 214394, 13359, 199310,
    214505, 79435, 50992, 208582, 242178, 62510, 22706, 199134, 96645, 22025, 295229, 4377,
    107993, 108024, 61750, 55503, 13613, 4448, 224701, 12914, 182360, 41581, 62962, 146702,
    182246, 158756, 1973, 110670, 11287, 269271, 240150, 97125, 223452, 4938, 212178, 248378,
    33864, 4011, 55342, 166784, 96554, 141637, 13593, 252526, 72312, 179204, 51079, 3044, 3061,
    199437, 56109, 119076, 87601, 87646, 307599, 290811, 132273, 259332, 168606, 137395, 214736,
    208813, 200131, 225336, 139387, 159181, 30884, 310039, 296081, 250061, 299854, 200268, 254185,
    147712, 137426, 225412, 147733, 263890, 232733, 214821, 78380, 214842, 159386, 108117, 200272,
    103651, 284830, 298525, 159424, 323997, 159456, 206842, 319810, 311656, 200339, 311691,
    321545, 65013, 186443, 152872, 144361, 214880, 147917, 266832, 266870, 257588, 308581, 65292,
    191730, 291468, 159615, 273553, 250146, 182481, 268619, 141902, 304622, 164444, 311761,
    132916, 73398, 190106, 269117, 271969, 200774, 91971, 215020, 300430, 268705, 268701, 128497,
    186801, 298076, 88396, 310658, 192011, 324754, 112971, 186841, 262128, 113015, 236887, 160419,
    250479, 278410, 314836, 113087, 325360, 301157, 15676, 285494, 215129, 200976, 113165, 287829,
    66701, 215190, 215210, 326308, 215226, 140227, 215251, 201074, 295732, 113288, 126031, 192194,
    177054, 212685, 153100, 293347, 209610, 148546, 215285, 215301, 303969, 206469, 256756,
    215327, 292055, 180513, 66870, 201226, 239649, 148763, 254907, 43839, 34681, 6953, 265799,
    160788, 293399, 136430, 187258, 16386, 67303, 273438, 113608, 160950, 283829, 167781, 299253,
    296814, 165177, 162311, 253637, 215916, 202503, 219099, 259202, 99304, 167848, 312066, 215951,
    230120, 279001, 313182]
private theorem eq19c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [211786, 215990, 327566, 216012, 46841, 188880, 18788, 244296, 69103, 178224, 244306, 210700,
    216026, 210707, 188167, 58592, 216038, 118889, 202727, 216058, 178333, 290094, 31588, 178340,
    216095, 213324, 118015, 202838, 227633, 309802, 45264, 212942, 46917, 293854, 216131, 216154,
    216172, 284205, 118046, 227815, 202912, 19381, 193675, 129079, 216198, 211842, 19818, 69736,
    91103, 102307, 150695, 171766, 216229, 306679, 118143, 268051]
private theorem eq19c450 : m19c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1, 1)
  c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1, 1) (c19c0
  ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat := [8082]
private theorem eq20 : m19 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, 3, -1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [8082]
private theorem eq21 : m19 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, 1, -3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [8082]
private theorem eq22 : m19 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, 3, -3) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [8082]
private theorem eq23 : m19 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, 1, -1) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [20129, 38700, 20147, 20160, 25438, 94355, 92361, 25774, 115781, 85103, 28314, 31675, 20253,
    203177, 70195, 141190, 309, 115860, 70072, 130968, 20236, 59039, 25776, 51686, 28376, 70110,
    25586, 207702, 27360, 519, 26032, 104131, 47964, 51642, 79828, 403, 59200, 166073, 47309,
    94461, 212075, 85277, 84811, 211183, 198544, 163176, 193236, 59435, 85186, 52044, 283505,
    93323, 8883, 32343, 1418, 26054, 1427, 9176, 207308, 21679, 9537, 93364, 39518, 94501, 145624,
    21305, 204607, 10015, 110343, 219254, 154346, 228210, 166080, 48057, 82458, 131127, 196341,
    39636, 110368, 151084, 27716, 82996, 213086, 110322, 39875, 9630, 219238, 204624, 1693,
    154804, 52556, 156668, 241848, 60355, 151121, 1670, 9562, 76885, 79926, 33248, 77824, 287159,
    166493, 48556, 45958, 28936, 76813, 118306, 9650, 21493, 145471, 33607, 198739, 35671, 33674,
    166513, 39726, 219289, 27502, 8991, 151231, 52821, 32411, 121645, 74870, 95905, 9925, 217673,
    50023, 217485, 151092, 70901, 9000, 131029, 71209, 71224, 178980, 102901, 116328, 990, 104214,
    276498, 163401, 48842, 54588, 166693, 45900, 219445, 276315, 141259, 76971, 108811, 21725,
    154856, 169229, 86131, 86152, 77884, 21599, 110458, 25902, 297691, 198988, 163490, 144482,
    71400, 136594, 213667, 120505, 228337, 175297, 10766, 36809, 269249, 1973, 166613, 265268,
    131255, 86162, 191172, 120662, 22261, 204998, 259514, 72562, 23010, 205017, 208042, 275953,
    130501, 241780, 173753, 198060, 244801, 274212, 235016, 75339, 29249, 206077, 3496, 199179,
    32845, 259580, 182082, 228388, 11186, 240993, 10165, 37326, 30210, 157667, 120098, 53118,
    74969, 219577, 41297, 184587, 2608, 54982, 12148, 194262, 3850, 212548, 12372, 23593, 83800,
    155297, 204933, 154123, 112423, 147190, 124970, 154150, 61787, 4511, 4551, 87360, 87385,
    60673, 197012, 31978, 172135, 138381, 141330, 76165, 206015, 138527, 142521, 61222, 198914,
    86822, 21773, 206021, 77964, 229476, 30066, 216385, 199062, 137097, 124634, 116201, 53692,
    122531, 96947, 78014, 32017, 54783, 120733, 97125, 75497, 53801, 204851, 163679, 29792,
    158351, 199652, 163934, 72846, 205920, 50113, 236973, 218137, 184103, 4331, 151667, 4384,
    237768, 163713, 37661, 130525, 40935, 219493, 86613, 259667, 93770, 62742, 112470, 155053,
    193700, 86733, 96712, 179182, 185976, 246031, 182227, 118629, 96876, 152660, 223506, 131243,
    189309, 245912, 228909, 219590, 62060, 230740, 119042, 169557, 11951, 219461, 11365, 103151,
    94228, 172454, 54763, 34132, 172497, 13153, 12061, 2502, 71555, 116612, 158036, 48886, 103217,
    82020, 12143, 37028, 131842, 208531, 185390, 37473, 119221, 237815, 96485, 37507, 55125,
    37548, 41419, 46323, 46338, 111586, 236139, 244760, 129795, 131922, 175545, 219484, 249517,
    104801, 268764, 49015, 205793, 163964, 79449, 96602, 4984, 4298, 22025, 82042, 111767, 22759,
    281611, 219507, 26945, 143489, 12642, 146488, 138787, 249828, 199724, 13579, 105379, 154417,
    93778, 147688, 141663, 147375, 252512, 97669, 72343, 55585, 199385, 4586, 37774, 116742,
    83916, 139086, 199433, 12951, 219322, 219605, 97001, 163604, 172067, 213137, 182141, 269303,
    131830, 29862, 124924, 189838, 41404, 219695, 183756, 107863, 214477, 193816, 27898, 103361,
    108953, 80745, 214365, 103000, 211267, 124764, 87320, 197655, 12348, 141411, 4153, 79433,
    119925, 147210, 86624, 152533, 175819, 23657, 254097, 248763, 94393, 225102, 142346, 291895,
    219740, 241016, 30779, 143864, 303570, 199939]
private theorem eq24c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [139216, 139251, 175875, 290769, 97996, 219802, 219817, 73238, 41956, 91822, 164197, 141839,
    189994, 159181, 125217, 276128, 82536, 64586, 219875, 188583, 328688, 179472, 176319, 268236,
    318172, 314000, 132706, 264098, 148094, 194076, 5692, 191758, 290961, 197143, 220118, 14961,
    311751, 292626, 297847, 148251, 301288, 203726, 209155, 87928, 148329, 200659, 132890, 182606,
    327253, 170138, 287759, 98925, 225896, 274187, 215057, 139838, 229736, 135556, 125700, 245256,
    223991, 220252, 186815, 267112, 141957, 88437, 220259, 300753, 311006, 309989, 220330, 164615,
    220351, 246742, 88571, 193020, 220364, 261268, 282984, 140242, 130941, 220380, 201182, 78568,
    220448, 222011, 207577, 192307, 187114, 140311, 148722, 313563, 239649, 193411, 16035, 289380,
    316493, 94005, 220534, 297117, 275020, 250711, 250722, 174785, 140442, 148942, 88769, 209737,
    220634, 16153, 220672, 213949, 201344, 140509, 235444, 173109, 133744, 244488, 128591, 294913,
    113532, 313850, 197177, 67395, 289419, 113685, 67498, 80112, 129657, 67800, 220724, 38179,
    220762, 78704, 182888, 57297, 220780, 313006, 34744, 128650, 297202, 119450, 49185, 318990,
    308939, 256194, 7525, 57660, 50554, 215563, 140862, 167044, 292319, 275458, 291575, 80342,
    293563, 177539, 44283, 220879, 140921, 222061, 7645, 205647, 50601, 220880, 204413, 189581,
    17111, 68107, 260180, 68131, 323038, 211634, 31283, 205722, 17218, 273102, 205734, 256811,
    260211, 119562, 149485, 223310, 17266, 210195, 311976, 7825, 220956, 17305, 220972, 123345,
    129771, 7849, 68215, 221008, 78781, 263358, 303675, 259437, 221103, 89987, 306648, 262636,
    297335, 227075, 288037, 282232, 283347, 212047, 174535, 155981, 202090, 202112, 260329, 78786,
    322946, 323372, 78802, 197422, 306501, 215718, 327128, 328672, 44755, 258508, 295909, 44816,
    303363, 301440, 313362, 127212, 267659, 322183, 68550, 308395, 104372, 305790, 101270, 221141,
    58270, 278891, 213955, 328714, 202422, 90521, 318359, 296814, 308055, 181566, 221199, 221231,
    99343, 99348, 178165, 190383, 298818, 180747, 178194, 180908, 248485, 202597, 293819, 327566,
    248051, 188880, 69095, 221258, 178225, 134925, 90760, 271382, 227568, 202707, 221296, 221322,
    117999, 297889, 31581, 299612, 123003, 115369, 252383, 216102, 268439, 19179, 19196, 294871,
    279038, 162734, 275678, 27205, 206309, 322006, 247740, 227838, 244392, 306179, 288167, 244737,
    234740, 74398, 210967, 156251, 247844, 173636, 107328, 268161, 58660, 129079, 193221, 312130,
    107345, 289792, 49783, 319440, 298882, 267996, 19864, 135240, 293979, 309109, 231176, 171742,
    308126, 190532, 20027]
private theorem eq24c450 : m24c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  c24c450 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1) (c24c0
  ++ c24c450) = m24 := (fastChain eq24c0 eq24c450)
private noncomputable def c25 : List Nat :=
  [25273, 58931, 8141, 69937, 65, 35562, 25461, 115851, 74548, 20105, 39177, 51585, 51606, 8173,
    8260, 25478, 198464, 47167, 118932, 26313, 38856, 27376, 25526, 266584, 35146, 102382, 35224,
    277982, 25329, 76657, 107457, 189177, 50805, 20557, 118667, 203229, 49484, 173, 51651, 70528,
    75903, 70273, 184393, 92692, 76718, 94445, 95181, 47118, 8493, 8545, 115973, 221520, 163195,
    184438, 198524, 29088, 121679, 577, 80369, 51904, 256034, 35600, 70552, 79624, 207933, 229255,
    82917, 208100, 27697, 9134, 9603, 9986, 198537, 36472, 76089, 192764, 249182, 39864, 185684,
    28772, 9773, 175166, 49553, 229223, 47236, 28469, 184925, 110364, 21110, 49974, 102825, 85374,
    118171, 204121, 77385, 1088, 175196, 20867, 59829, 59718, 116055, 39691, 1565, 48095, 253256,
    70737, 26140, 165468, 52565, 100292, 21325, 151023, 198703, 28677, 1123, 3116, 84838, 76854,
    79683, 51458, 131048, 173499, 136364, 22824, 138870, 76839, 1156, 70933, 120077, 32894,
    206501, 110159, 116080, 35198, 206707, 1749, 26161, 27771, 216325, 207852, 76245, 157928,
    154940, 33755, 72749, 117413, 203638, 86744, 112596, 87164, 92405, 9056, 165700, 59618, 22167,
    1654, 20858, 29146, 223601, 144094, 60895, 61237, 182009, 85637, 93593, 135360, 53373, 136315,
    116900, 222713, 157797, 23067, 154697, 136102, 235028, 144207, 155239, 22414, 26683, 102079,
    86283, 154989, 71483, 146960, 85938, 108618, 31855, 199491, 205069, 138565, 163587, 86015,
    102080, 157990, 221744, 63761, 83666, 136965, 193330, 30451, 36233, 249192, 81029, 4055,
    274143, 40848, 122152, 35270, 158409, 206585, 5020, 138754, 105303, 81132, 26926, 139014,
    72985, 139027, 169427, 199701, 123473, 211971, 79743, 34411, 63028, 36565, 52912, 26345, 1175,
    1358, 100304, 198940, 224429, 124243, 110886, 110670, 2188, 169236, 184509, 40126, 53551,
    122430, 214196, 241938, 116188, 95352, 94684, 13128, 103167, 54729, 172048, 131498, 112179,
    72713, 86435, 141550, 199579, 199840, 3622, 163640, 102420, 112318, 83715, 194088, 48978,
    33896, 96539, 147571, 137262, 107694, 199097, 151618, 136261, 61659, 145033, 141626, 152360,
    96654, 37646, 241687, 81108, 199340, 91690, 253565, 224943, 86653, 87058, 112530, 63596,
    77782, 37837, 14042, 272419, 175858, 158973, 205180, 280516, 273506, 41912, 318795, 169705,
    299935, 139596, 159653, 132728, 297983, 221916, 148280, 207857, 284852, 200585, 125435,
    253875, 34567, 193717, 144785, 233227, 200787, 24200, 24221, 259733, 66253, 66415, 157133,
    316609, 310497, 66842, 117570, 212713, 321262, 220508, 204487, 307048, 16168, 277812, 288442,
    190878, 280994, 78649, 31206, 269941, 201546, 121883, 277416, 277085, 67946, 205583, 275333,
    180871, 290194, 201754, 7687, 315074, 234052, 7820, 201887, 312007, 211674, 179907, 277458,
    202245, 183970, 18161, 262912, 211733, 310542, 69010, 24918, 227586, 109312, 18969, 267830,
    269223, 48262, 202889, 127852, 316381, 221458, 316753, 180225, 162923, 45494, 163038, 135280,
    293984]
private theorem eq25 : m24 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, -1, 3) (0, 1, 1) c25 =
  m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [51548, 69881, 75789, 31659, 8126, 49889, 25256, 231886, 69972, 123723, 32237, 286, 391, 8837,
    222185, 28511, 145138, 223820, 173681, 27537, 26017, 85337, 26321, 21158, 52667, 48604,
    145167, 50907, 144456, 47624, 218183, 22189, 813, 3571, 180299, 78032, 87047, 131791, 25659,
    32715, 29429, 145378, 110007, 1300, 45948, 223838, 21380, 143778, 137202, 11784, 248290,
    146267, 199484, 91596, 182287, 62260, 97258, 152574, 146580, 102179, 175774, 29986, 199410,
    206212, 42424, 306831, 259459, 159839, 101188, 222266, 177279, 201594, 134192, 222293, 57875,
    324590, 31387, 228757, 282450]
private theorem eq26 : m25 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -1, 7) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [69880, 31659, 49889, 20367, 59058, 95804, 154045, 213923, 28839, 49551, 391, 70417, 20350,
    123610, 35950, 150880, 8839, 52836, 28957, 104528, 145138, 21274, 80275, 50169, 51438, 173773,
    116141, 28610, 80476, 156419, 269244, 22739, 82736, 59253, 8725, 85337, 204618, 107520, 75947,
    71253, 10583, 199484, 91596, 223692, 111150, 13508, 34363, 32715, 22149, 203352, 52738, 22189,
    32908, 33996, 77175, 173801, 35690, 143778, 137202, 26452, 29504, 193448, 128302, 10395,
    77981, 120403, 3460, 163822, 155252, 199005, 208271, 53088, 152198, 146314, 80655, 100577,
    222416, 35335, 217528, 222444, 199644, 206126, 111088, 257001, 137965, 179163, 75559, 154406,
    87047, 27905, 96746, 145910, 286274, 41525, 102179, 29986, 73077, 206231, 176398, 259459,
    42661, 192182, 187052, 215285, 94047, 174334, 119409, 201586, 57844, 68387, 31387, 171517,
    241155, 165334, 303492]
private theorem eq27 : m25 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -3, 5) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [69880, 75789, 123723, 286, 59058, 294978, 25515, 59098, 157507, 8837, 244405, 39503, 150880,
    173681, 154650, 91170, 223820, 21223, 35950, 21274, 75947, 178931, 50907, 21158, 52633, 28610,
    33996, 27537, 269244, 40207, 248290, 213923, 32715, 59253, 22149, 46198, 70927, 173773, 47624,
    204618, 116141, 218179, 80275, 60484, 107600, 77928, 50040, 29504, 10395, 199005, 78032,
    111150, 179163, 22879, 146580, 8725, 691, 203352, 223838, 203500, 35690, 137202, 3460, 10469,
    155252, 146267, 53696, 199484, 91596, 222444, 199644, 188491, 206126, 62260, 111088, 2828,
    155295, 75559, 246298, 87047, 41525, 13643, 102179, 29986, 73077, 208855, 206212, 206231,
    323509, 176398, 42424, 306831, 192182, 201164, 215285, 177279, 201594, 134192, 68001, 187687,
    288024, 222293, 171068, 57844, 68387, 265058, 79039, 323407, 282450, 299233, 239282]
private theorem eq28 : m25 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -1, 5) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [51548, 69881, 31659, 8126, 25256, 49889, 95804, 154045, 231886, 286, 213923, 32237, 391,
    123610, 20350, 49551, 150880, 25515, 59072, 145138, 223820, 144456, 21158, 50169, 33266,
    28511, 28610, 231424, 107520, 59253, 8725, 85337, 118214, 50907, 26321, 45948, 22189, 221577,
    27537, 33762, 269244, 71253, 91596, 180299, 78032, 245637, 146580, 29429, 145378, 52836,
    110007, 156419, 261628, 168899, 143778, 3460, 61118, 3571, 199005, 152198, 100577, 35335,
    217528, 182287, 222444, 242055, 34363, 145910, 286274, 102179, 328397, 259459, 287649, 159839,
    57844, 324590, 31387, 282450, 299233, 303492]
private theorem eq29 : m25 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -3, 7) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [35095, 39177, 74548, 20105, 84761, 38710, 154045, 27444, 51761, 28839, 45701, 224020, 27376,
    100215, 20350, 142195, 32236, 102558, 204104, 92692, 51711, 35207, 213923, 82201, 20557, 431,
    102383, 59244, 102343, 47146, 184393, 59072, 35224, 222161, 222339, 85147, 50805, 59271,
    258829, 235691, 35146, 51904, 118539, 277989, 35600, 150940, 82917, 28610, 70528, 198592,
    145138, 95140, 217047, 36505, 123765, 59253, 20962, 1607, 123610, 8725, 80369, 85311, 9114,
    75947, 79624, 207933, 85374, 94184, 151023, 118191, 192764, 21274, 96049, 77029, 36535,
    104528, 175196, 51896, 95825, 25674, 150880, 193974, 85247, 80476, 145495, 28957, 35893, 843,
    283142, 107520, 102580, 129608, 119788, 231805, 31753, 120364, 118216, 48567, 50132, 95983,
    110957, 76089, 85337, 121691, 102722, 145408, 35950, 221577, 168362, 214165, 50169, 212118,
    27806, 110723, 154940, 189341, 36876, 222409, 29088, 224135, 110364, 59829, 9317, 79335,
    22149, 1264, 59718, 52738, 116141, 82251, 269244, 173801, 50938, 141444, 173813, 41193,
    151894, 34007, 216325, 169252, 136315, 40525, 260660, 235028, 122353, 94655, 253999, 26213,
    208271, 146960, 123994, 80655, 232174, 117413, 22739, 138870, 55743, 83378, 36565, 49553,
    25641, 203352, 102825, 27697, 240184, 84838, 1652, 20858, 156419, 1909, 71253, 1749, 61237,
    173729, 221648, 3415, 169236, 290795, 157797, 116439, 245540, 3520, 163822, 29574, 155252,
    104225, 61132, 224379, 154989, 269273, 171895, 93141, 83644, 97164, 107654, 72784, 83689,
    102946, 55228, 194088, 145013, 274143, 257001, 4211, 138725, 182313, 291863, 263219, 40345,
    62763, 137290, 315220, 259689, 49065, 22824, 48318, 112652, 207736, 259644, 104951, 22879,
    87154, 62989, 26995, 145642, 47411, 70933, 213642, 25960, 39691, 156434, 80831, 22205, 167164,
    175218, 72422, 143778, 137202, 109439, 26452, 152044, 3460, 48634, 38977, 241938, 104664,
    95235, 199474, 100774, 32862, 92861, 103167, 185157, 35335, 36154, 222748, 86889, 167214,
    223692, 29335, 229389, 141550, 119059, 199630, 185892, 104756, 248360, 41366, 3817, 232149,
    104777, 37463, 206126, 241741, 93501, 237805, 189821, 63276, 53961, 286381, 80922, 87273,
    214482, 23496, 30486, 12288, 261608, 55999, 124931, 107891, 147571, 107703, 131711, 111088,
    294586, 4226, 108976, 51022, 147604, 2858, 144556, 236609, 81108, 107730, 13508, 34363,
    158124, 237010, 145910, 83306, 12696, 295236, 117436, 46166, 93811, 12801, 286274, 123473,
    41525, 246187, 13643, 23679, 13666, 241643, 3007, 34411, 257185, 112694, 4695, 142362, 318454,
    261746, 82700, 268807, 252788, 223920, 142374, 144764, 318117, 208835, 319482, 200238, 30901,
    108192, 139560, 256365, 299344, 314783, 167506, 176398, 297983, 221916, 65577, 319824, 155532,
    222595, 285267, 193725, 289249, 42674, 323063, 260079, 211578, 95079, 164873, 89627, 260115,
    215547, 114364, 164892, 210066, 302477, 222825, 153426, 7672, 17101, 68072, 210170, 273149,
    238920, 255466, 309199, 223316, 222318, 114893, 7935, 278790, 58000, 31387, 292396, 278876,
    167096, 212263, 289694, 289703, 167855, 184256, 211735, 215982, 264950, 106884, 243689,
    239777, 120209, 227586, 265024, 180060, 108443, 123011, 19260, 181493, 252422, 316750, 307783,
    183364, 316381, 25129, 273451, 49405, 228817, 102021, 178802, 303492, 58859, 58871, 20012,
    75775]
private theorem eq30 : m24 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, -3, 1) (0, 1, 1) c30 =
  m30 := by decide +kernel
private noncomputable def c31 : List Nat := [8082]
private theorem eq31 : m30 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -5, 3) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [8082]
private theorem eq32 : m30 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -7, 1) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [8082]
private theorem eq33 : m30 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -5, 1) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [12, 35107, 47103, 115851, 31659, 26313, 8260, 184935, 27292, 74568, 28495, 192675, 49551,
    74577, 81917, 20588, 82800, 48039, 256034, 173, 70320, 266584, 189177, 75903, 49484, 48532,
    9603, 116080, 1242, 33266, 79600, 20367, 273874, 84865, 168772, 145358, 205900, 70143, 212483,
    217467, 198537, 70273, 48489, 49512, 163323, 47631, 59592, 52340, 206501, 48095, 207810,
    60807, 145740, 206625, 111927, 59992, 1358, 9134, 70701, 85599, 83417, 185076, 92505, 60585,
    179060, 11791, 203578, 110520, 122430, 61118, 173947, 180299, 107801, 37436, 136965, 175338,
    208320, 138998, 111813, 86643, 109502, 122220, 208399, 73175, 64352, 105615, 14831, 236273,
    139596, 302768, 144785, 229077, 184781, 142647, 90222]
private theorem eq34 : m30 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -7, 3) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [69880, 8141, 25461, 115851, 74550, 39177, 25526, 20350, 204104, 28839, 102382, 59058, 266584,
    198486, 35224, 198499, 107457, 51606, 203219, 189179, 50805, 33551, 118667, 25329, 59253,
    70528, 51651, 198524, 8493, 59098, 76718, 8751, 163127, 222161, 32715, 51904, 28661, 82917,
    178931, 39503, 256034, 198592, 85311, 229255, 277989, 180602, 80369, 247965, 85397, 75947,
    184393, 724, 8725, 80275, 77385, 294978, 49805, 204618, 48567, 76854, 9986, 121679, 36472,
    192764, 102825, 9134, 198759, 9603, 252460, 131048, 175196, 150880, 52738, 70950, 21274,
    185684, 107520, 81923, 168749, 32908, 9773, 26140, 9587, 52565, 110364, 120364, 22167, 271071,
    38898, 29146, 76091, 52368, 249182, 79335, 22149, 21543, 1565, 48095, 204120, 229223, 28957,
    1448, 21287, 21563, 80476, 156434, 203352, 35950, 50169, 143120, 41249, 248300, 221731, 83863,
    22879, 138870, 198703, 75995, 49974, 116055, 70703, 116141, 82251, 59610, 141231, 1652,
    269244, 71770, 10833, 173499, 173813, 137206, 109439, 22240, 151894, 168940, 10359, 27771,
    128302, 22349, 2188, 216325, 246081, 260660, 40207, 166664, 189331, 224379, 10737, 80655,
    111150, 75559, 158124, 203638, 22824, 116695, 4448, 123473, 111216, 211971, 101053, 11646,
    21110, 165706, 28871, 206705, 10823, 60484, 3158, 35690, 1749, 41193, 110439, 50040, 93593,
    29504, 199440, 193448, 52970, 23036, 135360, 29533, 10395, 204732, 77981, 110670, 41220,
    154697, 235028, 163382, 163822, 266647, 206090, 29293, 94655, 26213, 61128, 60669, 146314,
    199484, 107761, 100802, 138565, 290734, 199583, 2565, 119059, 219392, 112318, 103253, 206432,
    274143, 61659, 40848, 122152, 158409, 138754, 175683, 182313, 108014, 179046, 237553, 26926,
    91690, 139027, 224943, 63954, 199701, 87058, 137290, 259691, 151718, 27620, 82513, 41525,
    13643, 292840, 77782, 29986, 112706, 1358, 80831, 167164, 141446, 93034, 141462, 198940,
    274040, 124243, 131816, 77076, 53358, 53373, 120403, 152044, 3460, 61069, 116439, 136102,
    155252, 154989, 269273, 168849, 95352, 94684, 91596, 86396, 37361, 251906, 12018, 208495,
    204789, 29753, 108941, 157990, 124314, 222440, 199840, 199610, 199859, 199628, 199644, 41366,
    107654, 188491, 138670, 206126, 55954, 111088, 4994, 40318, 100951, 229447, 87047, 86643,
    105365, 112530, 199369, 80040, 83306, 12696, 104937, 169648, 263243, 73077, 34424, 30741,
    231730, 186188, 205192, 214649, 221824, 273506, 307591, 185231, 318795, 167407, 169715,
    168606, 144764, 206231, 200238, 310039, 106089, 205290, 286617, 108227, 139596, 314783, 14852,
    290941, 176398, 242530, 200525, 155532, 204212, 220140, 320989, 235291, 258029, 193717,
    139765, 42661, 186620, 27037, 24153, 279592, 66147, 175009, 265627, 66415, 192182, 310497,
    66842, 117570, 215285, 212713, 321262, 148846, 223026, 305459, 174334, 177279, 307048, 204256,
    213772, 93234, 316969, 174347, 284424, 89012, 121883, 119409, 201586, 135674, 201754, 84578,
    68001, 205651, 287991, 68120, 167068, 126979, 258413, 198342, 201909, 204005, 284057, 201968,
    308026, 90040, 17553, 211674, 222289, 210246, 114841, 153652, 222318, 68387, 46807, 44783,
    134780, 17812, 324145, 167096, 289703, 58453, 262912, 211733, 310542, 171517, 171551, 223350,
    286053, 269223, 180060, 180075, 107060, 239220, 183345, 307783, 27230, 202994, 328720, 193675,
    320063, 320225, 102021, 150584, 305946, 239282, 303492, 326897, 58871, 20012, 163111, 135280]
private theorem eq35 : m24 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, -1, 1) (0, 1, 1) c35 =
  m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20, 25273, 58931, 69937, 65, 35562, 8173, 26313, 47167, 38856, 123723, 70273, 8260, 277982,
    8274, 47116, 75903, 221520, 109792, 8545, 79624, 207933, 163195, 70552, 20557, 91170, 59829,
    28772, 70737, 94445, 198537, 35600, 27697, 253256, 198464, 76839, 100417, 59618, 28610, 5020,
    4469, 28677, 70927, 47624, 120077, 3116, 84838, 206501, 70577, 165468, 35198, 107600, 147439,
    77928, 129727, 136619, 136315, 116900, 154940, 22414, 199005, 102079, 108618, 63761, 206585,
    105303, 81132, 204350, 117413, 136364, 169427, 112596, 92405, 25641, 173773, 59718, 26347,
    21380, 85374, 223395, 151167, 60895, 224429, 26161, 23004, 110886, 76245, 23067, 157930,
    53551, 122430, 241938, 100760, 21924, 71937, 26683, 146960, 146267, 108848, 163640, 100907,
    62260, 151618, 35270, 137964, 81108, 199340, 107715, 130802, 12502, 185410, 139014, 147327,
    63596, 22114, 87164, 14042, 63028, 41912, 169705, 208855, 206212, 42271, 42424, 27966, 269565,
    207857, 200585, 91883, 200601, 165975, 316609, 201164, 278482, 220508, 173098, 297164, 277416,
    313646, 312007, 171068, 129256, 202153, 317788, 167855, 79039, 48262, 323407, 202889, 316381,
    282450, 190428, 162811, 316753, 273364, 180225, 163038, 293984]
private theorem eq36 : m35 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -1, 3) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [8082]
private theorem eq37 : m35 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -3, 1) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [8082]
private theorem eq38 : m35 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -1, 1) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [49889, 35562, 65, 74694, 25568, 20105, 82201, 8173, 26313, 47167, 35207, 48039, 38856, 35146,
    70273, 213923, 8260, 27376, 95140, 154045, 82736, 84763, 102558, 8344, 59271, 36446, 92692,
    221520, 118932, 163195, 198464, 49484, 79624, 119788, 145138, 35600, 115973, 207933, 21534,
    70737, 79963, 277982, 9118, 253256, 104528, 142195, 175172, 51438, 173468, 27697, 28610,
    156419, 189729, 8924, 25674, 28677, 1526, 59618, 168772, 1607, 147437, 212118, 154940, 199005,
    36876, 72749, 5020, 22739, 95181, 20867, 59829, 39864, 120077, 240184, 84838, 206501, 129608,
    79683, 36535, 77175, 151974, 22414, 102079, 146960, 108618, 199491, 223692, 97164, 136261,
    206585, 111667, 199340, 81132, 117413, 13508, 263219, 96693, 96746, 112596, 41049, 55743,
    29088, 36565, 76839, 52836, 70933, 26347, 39691, 9088, 20858, 185827, 60895, 26452, 182009,
    224429, 26161, 22292, 26481, 110886, 169236, 136315, 222713, 157797, 23067, 245540, 53551,
    122430, 241938, 100760, 26683, 208271, 33755, 171895, 152198, 222416, 205069, 23365, 111394,
    103167, 35335, 163587, 172048, 86435, 86889, 29358, 83644, 136965, 143137, 151618, 131711,
    257001, 35270, 152360, 37646, 144556, 81108, 139014, 34363, 136364, 169427, 62763, 112652,
    276072, 63596, 22906, 22112, 87164, 14042, 63028, 175858, 208751, 252788, 223920, 225262,
    299935, 108192, 236677, 200585, 200601, 285267, 144785, 6006, 312514, 259733, 66253, 15942,
    275811, 300863, 94047, 173098, 68072, 251211, 312007, 114707, 31387, 292396, 308418, 290066,
    297653, 167855, 48262, 211815, 214000, 316381, 316753, 162923, 163013, 163038, 297555, 293984]
private theorem eq39 : m35 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -3, 3) (0, 1, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [51548, 31659, 8141, 49889, 65, 35562, 115851, 74548, 39177, 25568, 20105, 8260, 20350, 154045,
    45701, 25478, 51606, 192675, 118932, 213923, 266584, 74577, 8173, 35146, 189177, 184935,
    198464, 76657, 80361, 32236, 51711, 20635, 92692, 70143, 173, 75903, 26313, 95804, 27376,
    20588, 49484, 70273, 38856, 95140, 49551, 35224, 165450, 102382, 59253, 51904, 48039, 123771,
    145138, 150940, 181820, 31753, 198537, 123610, 80369, 33266, 115973, 79624, 82736, 193974,
    207933, 264, 26016, 258829, 85247, 229223, 9603, 59271, 256034, 35600, 175166, 8839, 36464,
    22189, 28610, 8493, 76089, 116080, 20557, 29088, 49512, 118216, 107520, 94184, 118667, 217047,
    8725, 150880, 27697, 118171, 70737, 180767, 1088, 52565, 95181, 192764, 59718, 35950, 85374,
    221577, 156419, 253256, 51458, 50169, 271266, 34363, 85337, 22149, 21534, 70933, 213642,
    102825, 59592, 9134, 168772, 1607, 84838, 20858, 28973, 151023, 212317, 33762, 269244, 189729,
    214087, 61118, 189331, 91283, 36937, 180299, 72749, 138870, 51167, 20867, 36565, 198703,
    173773, 52836, 39691, 145449, 52738, 9156, 240184, 48095, 96023, 185750, 173801, 71253,
    141444, 223601, 144094, 60585, 302949, 290795, 3460, 257579, 23067, 10137, 53558, 154940,
    10531, 271525, 22414, 199005, 104225, 208271, 102079, 108618, 100577, 31855, 222416, 136965,
    97246, 78073, 147571, 263219, 62763, 46166, 104951, 146580, 37168, 59829, 10053, 49553, 47411,
    9056, 49974, 39864, 26345, 39547, 1175, 1358, 22167, 9088, 1652, 72422, 168899, 143778, 1749,
    173729, 11077, 92576, 173922, 22367, 152044, 169236, 207852, 222713, 174872, 157797, 235028,
    122430, 146884, 38977, 241938, 100760, 120526, 10583, 253999, 61132, 36876, 146960, 171895,
    53088, 104664, 152198, 222409, 85938, 35991, 92861, 111394, 103165, 138565, 199836, 172048,
    222748, 80664, 72713, 86889, 95360, 223692, 141550, 188455, 97164, 34190, 41366, 232149,
    104777, 206126, 193330, 30451, 189821, 207148, 175338, 80922, 36233, 80938, 2742, 105207,
    63309, 214482, 151697, 86653, 87058, 104202, 259689, 112652, 145910, 117436, 118370, 286274,
    123473, 208399, 41525, 102179, 91733, 87164, 34411, 73175, 64352, 105615, 223734, 14405,
    194502, 200238, 297983, 221916, 319824, 193725, 144785, 5965, 276026, 24221, 259733, 66249,
    160389, 262233, 307048, 44126, 306093, 184781, 142647, 244689, 287234, 302477, 7569, 68387,
    31387, 299501, 167096, 183970, 99048, 251465, 322224, 211733, 31555, 227586, 218959, 295877,
    303492, 326897, 256350, 293984]
private theorem eq40 : m24 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (4, -3, 3) (0, 1, 1) c40 =
  m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [25273, 115798, 8126, 69937, 28495, 25461, 138003, 47167, 391, 25515, 59072, 28839, 144456,
    8189, 231886, 51651, 211141, 35550, 110007, 21158, 22824, 223820, 146308, 172343, 107694,
    105396, 217467, 110364, 145378, 50907, 53123, 3116, 76854, 79683, 131048, 137164, 173499,
    304932, 35927, 157928, 266647, 29303, 217528, 111472, 199840, 199097, 276072, 63028, 148280,
    207857, 159839, 284852, 125435, 200787, 201397, 279831, 324590, 299233, 162923, 163038,
    135280]
private theorem eq41 : m40 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -5, 7) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 224020, 28495, 175172, 277989, 204104, 212483, 36751, 59072, 217467, 70320, 25674, 35550,
    51896, 79600, 36505, 47631, 129608, 28957, 205900, 60807, 22824, 51570, 82800, 102722, 96049,
    48532, 145358, 119788, 186000, 93141, 107654, 48318, 142195, 95825, 145408, 27594, 95983,
    33996, 1909, 173813, 243975, 92505, 41193, 33359, 2188, 216325, 212118, 11791, 163822, 3571,
    37436, 107891, 163742, 122220, 55743, 261746, 206195, 65577, 159839, 289249, 173049, 223316,
    90158, 114893, 121246]
private theorem eq42 : m40 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -7, 5) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [25273, 25461, 224020, 391, 47167, 70320, 277989, 175172, 28839, 82917, 21274, 252460, 51651,
    211141, 79600, 102722, 119788, 22824, 217467, 48567, 28957, 33996, 205900, 173813, 137202,
    245540, 146314, 107654, 105396, 95825, 249182, 21110, 145408, 76854, 95983, 79683, 131048,
    100292, 173499, 41193, 2188, 216325, 163822, 266647, 3571, 80655, 199840, 199097, 96693,
    276072, 259644, 63596, 63028, 26291, 200051, 223920, 148280, 271967, 173049, 180871, 90158,
    162923, 163038, 135280]
private theorem eq43 : m40 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -5, 5) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [25273, 115798, 8126, 69937, 28495, 224020, 138003, 47167, 391, 175172, 36751, 25515, 59072,
    28839, 144456, 211141, 35550, 102722, 47631, 8409, 95983, 28957, 205900, 245540, 186000,
    146308, 172343, 105396, 95825, 136212, 39570, 145408, 53123, 145358, 100292, 183684, 2188,
    11791, 35927, 96151, 22474, 123994, 80655, 29303, 158333, 83689, 107891, 199097, 163742,
    259644, 47818, 63028, 200051, 65577, 207857, 159839, 271953, 173049, 324590, 162081, 322270,
    162923, 163038]
private theorem eq44 : m40 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (8, -7, 7) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,7,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,5,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,7,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,5,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,3,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,3,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,1,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,3,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,1,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,1,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,3,1) (0,1,1) R07.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done14 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,3,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,1,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,3,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,1,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done13 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,1,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 17 29 dirs17 dirs29 (3,3,5) (2,1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done13
private theorem done18 : Certified 17 29 dirs17 dirs29 (3,3,5) (2,-1,-1) (0,1,1) R07.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done20 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,3,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,1,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,3,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,1,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done19 : Certified 17 29 dirs17 dirs29 (3,3,5) (2,1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-1,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-3,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-1,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-3,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,-1,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-5,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-7,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-5,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-7,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,-3,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-1,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-3,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-1,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-3,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,-1,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-5,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-7,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-5,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (3,3,5) (8,-7,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 29 dirs17 dirs29 (3,3,5) (4,-3,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 17 29 dirs17 dirs29 (3,3,5) (2,-1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done24

theorem complete : Certified 17 29 dirs17 dirs29 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo3.R07.PosX
