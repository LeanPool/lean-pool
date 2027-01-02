/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R09Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R09.NegY
/-- Packed bitset 0 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask0 : Nat := sunMask% [
  "2f6ff3455f4d336f6f1f5ff100ff6f62ff23575f5f88eff9044f198fff8f744f45046f03c44f0f444f5fc0",
  "5f21f04f9b744f67454fdf5d575f1ff3193373333373f333337fdf171111131f19379175575d133ff5ffff",
  "ff9113f9db9b99ffffff911331ffffff7557755557d50f22df8f22df4ff35f2f6affff325fff227f0f22ff",
  "1f3fdf1f3f5f0f2a7ffffedf1f225f4fe25fffffff8f227f4f6fff7f77ffffffff118a0fffffff454f4ff2",
  "faff080a4f46fa2f050a0f002f0ff02a0f13fb1f6f5e4f000a0f5f1f1f020f1ff00eff0f0a1f6ffe6f4f4f",
  "df55575f15131f11531f55d7ff13f35f531f3f111b1f11373ff1331f1f3b1ffddfdf11131f5f531fff131f",
  "91133f11175fffffff555fdf0802f3010a0b4143234042ff00a64f420207f1020f00260b00020b133b1764",
  "46c764464f4002f3214217888fab000213644f67f14397fb1b39f3131fff5359f753f9f33b5ff33319fbfb",
  "9ff3f73bfff379fbbb1df7575df31f19f7575df3f71dff133ff3931fff577ff333bbf55f55654e4f757f55",
  "654ef5edcfcf6f5e45654e4ff5ee4d65ce4d676e45edcecd774e4f6f4ef5654f55ffffff654ef7e54e67f5",
  "4fd7ffffff55575f77777755d7f5ffffff57575555575f557f5577777g13/dfdfddffffffdddfddd557f55",
  "5df57ffffff55f7d500ff0105f24901f301ffffff00f26f42f60109f20f02f60100f24902fa05ecfecd00f",
  "2f1c8faff88fa9d82ff2fffffffe4f66501f39145464d23222b8343190156f98bcadf47020901220f85260",
  "9290609ffffff65fe4d010249510209ffffff81022909021f65c66f0303b92f22f723222f2373272262ff3",
  "3337f73733763262faaaeafffffffaeabef7777772622a7ff2627afaabg20/323b744ffc50102094547450",
  "042f141024f4f021101020fffffff200209ffffff6546f5913311404f01000615800221000213644ef5232",
  "3b3000f09010a092b632f80c2f900224f53131bff222f44664d0f0609022a4d6446fd4002fb4f022df0021",
  "d88f229104afb64466f09039900034f019b4f01436ff042ff00926f42f24f01824f33f77f01824f022a4f7",
  "57f5f0f025f4102cf22227f8002ef00865f64466f898fdff54645f5464df5f765f557f7ff464ff77777fff",
  "ffff46645fffffff66f47f55755fdffddf446c5fffffff4466ffccffff44665ff4fdf44464545464d45f74",
  "54f46f554464f6646655546cf44665544464d566ec56466456466f5f546456446d5c44f75444657eceeedc",
  "fcffd04020f250f4967676706f2f105124f460201ffeaaf043e013f222b062a05666667a4021f440201440",
  "2f58403af0402936466650503910082210182fd01cf6111d3f182826ff28221018fff00a6f1048a2922aaf",
  "7ffffff048235d1d3b1ffffff8082210f863765c665f183f5f4f655fb9a99f94311f4c6f5f2025ff20259f",
  "1021ff2261ff00299f22a15f4465df02311f00afff01255f00735f00f1bfffffff1f391"]

/-- Packed bitset 1 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask1 : Nat := sunMask% [
  "2f6ff3455f4d336f2f1f5ff100ff6f62ff23555f5f88eff9004f198fff8f744f45006f03404f0f444f5f80",
  "5f21f04f13744f67454fdf55575f1ff3193373333373f333337f5f131111131f11371155575d133ff5ffff",
  "ff1113f1d99b99ffffff911331ffffff7557755557d50f225f0f225f0ff35f2f62ffff325fff227f0f22ff",
  "1f3f5f1f3f5f0f2a7ffffedf1f225f4f225fffffff8f227f4f6fff7f777fffffff110a0fffffff454f4ff2",
  "faff000a4f42fa2f010a0f002f0ff00a0f13fb1f6f5e4f000a0f5f1b1f000f1ff00aff0f0a1f6ffe6f4f4f",
  "df55575f11131f11531f5557ff11f35f531f3f11131f11373ff1131f1f3b1ffddfdf11131f5f131fff131f",
  "91133f11131fffffff555fdf0002f301020b0143230042ff00024f420203f1020f00260300020b133b1764",
  "46474446474002f3010217888fab000213644f67f10393f31339f3131fff5319f353f9f3135ff31319fbfb",
  "9ff3f73bfff339f33b1df7575df31319f7575df3f31dff133ff3131bff577ff333bbf55f55654e4f755f55",
  "654ef5edcfcf6f5e45654e4ff56e45654e4d676e45edcecd754e4f6f4ef5654f55ffffff654ef7654e67f5",
  "4fd7ffffff55575f7777775557f5ffffff57575555575f55775577777g13/dfdfddffffffdddfddd557f55",
  "55f57ffffff55f7d500ff0101f20901f301ffffff00f26f42f20101f20f00f60100f20902fa05ecfecd00f",
  "2f1c8faff88fa9d80ff2fffffff64f66501f39145464d23222b0143190152f9898adf43020901020f01260",
  "9010209ffffff65f64d010209510209ffffff81022901021b65466f0103b92f22f723222f2373272262ff3",
  "3337f73333723222faaaeafffffffaaabaf777777222227ff2227afaabg20/323b744ff450102094547450",
  "042f101024f4f021101020fffffff000209ffffff6546f5113311400f010002158002210002136446f5232",
  "3b3000f0901020923632b0042f900024f53131bff222f44664d0f0209022a0d6446fd0002fb4f0229f0021",
  "d80f2291002fb64466f01039900034f01134f01436ff042ff00126f42f24f01024f33f77f01024f022a4f7",
  "5575f0f025f41024f22227f80026f00025f64466f898fdff54645f5464df5f765f557f7ff464ff77777fff",
  "ffff46645fffffff66f47f55755fdffddf44645fffffff4466ffccffff44665ff47df44464545464d45f74",
  "54f46f554464f46466555464f44665544464d566e456466454466f5f54645444655c44f75444657eceeedc",
  "fcffd04020f050f0967676704f2f105124f460201ffaaaf0436013f222b062a0566666704021f440201040",
  "2f584032f0402136466650503910082210182f901cf2111d3f100826ff28221018fff00a6f100822902aaf",
  "7ffffff008231519331ffffff8082210f823365c665f183f1f4f655f99a99f14311f446f5f0025ff20211f",
  "1021ff0261ff00219f22a15f44655f02311f002fff01215f00331f00f13fffffff1f391"]

/-- Packed bitset 2 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask2 : Nat := sunMask% [
  "g14/6f7ffffffbg10/3g17/9fffffbfff6f5dff6f5fffefbfffdg11/efdfff5g12/77g10/33bfffffffff7",
  "ffffffbfffffffdg28/dffffbg10/7g11/77fffffffffeeg22/777fff6f7fefeeffdf7fffffffdg15/6f7f",
  "efe6ffffffffefef7fffffffff77g10/ee6fffffffffef6fffffffefceefcfff6fff6f6fdf7ffffffeffff",
  "ff7fffffffef4fffffffffdfcfffffefffcfcg30/33ffff7ffdfff5fdf5f3fbf7f3fdf7fffffffbfff3f3f",
  "ffdfdg11/bfffffffbfff3f9f9fffffffffdfffdg16/33fefeffffff7ffff4f4fffe22fcfeffffffadffff",
  "fffff5fffffffffef66ffffdbbfafafaf9f379fef5feffff3dffffbfbffffffff77ddff7ffbff7fffff7fb",
  "g16/bffffbbbffff7ffffffddff77ffffffbffff3bfffffffff57fffff3ffff7g11/7f7defefffefcfefef",
  "7f6fffffffffeffdffffffff6f6dffdffdffefeg19/efcfffffffeg21/7f7ffff7g16/777fff7ffdg20/dg",
  "11/dffffff7ffffffdg17/bg11/5g10/7ffdfff1ffff3g11/bffffff7fffffdg13/dffbbfffffbg10/7ffd",
  "ffbfffff6eg10/3bbag11/efffafaff2ffeffffffffebg11/efffffeffff6ffffffffeff6efaffebfeff7f",
  "fbff3fbff22g11/3g16/7fbfefeeag15/abefff77g60/5ffffffbffff7fdfff1ffffb3g10/bbg13/dfff5d",
  "ffffbffffffdffffffbfffbfffffffbffffbffbf3g11/2fffffffff7f7fff7f3ffffe2g21/7fffff6fffff",
  "2e2fffefbffffe2g11/eg117/eeeg10/76fff77ffff575fffff7g21/6fefff575dffffdfff66g11/67g130",
  "/b6g10/76faff3ffcfffdg10/affdffffffffaffbffag17/66ffffeffaffbefbffeffffffff9fffdffff7g",
  "12/79ffffffdff7ffffff3fbg10/dffffffbg15/7dfff7bg13/dffffffff77dfffffffff67g10/7ffffeef",
  "fff77dfff6f5ffff27fff6fffffff9fffefffff67ddffef5fffffffffbafffff7ffff2f9g13/"]

/-- Packed bitset 3 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask3 : Nat := sunMask% [
  "g58/bg15/eg23/5g25/7g25/dg28/dg38/eeg23/77fff6f7fffeeffdg31/e6g12/7g10/7g10/eeg12/6fff",
  "ffffeffeffcfff6fff6f6fdg15/7fffffffff5g11/efffffffffcfcg31/7fffffffdfff5g13/dg15/7g31/",
  "dfdfffffffffdfffdg33/6f4fffee2g40/bffafffffbf3fdfef5fffffffdffffbfbfffffffff7fdfffffbf",
  "fffffff7g23/bg14/dff77g11/bg10/5g11/7g13/7dffffffefffffef7f6g21/6f6g11/eg19/efcg53/777",
  "fff7g23/dg55/5g10/7ffdfff1ffff7g41/bbfffffbg13/dffffffff7g11/3g14/effffffff7g35/6fffff",
  "fffeff6ffafffffeff7ffbffffbff22g11/3g16/7ffffffeeg15/afeg65/dg11/7fdfff5fffff7g25/dfff",
  "5dg38/bg13/2g11/7fff7f3g33/7fffff3fffffffbfffff6g129/eg13/6g11/7fffff7g21/6feg11/dfff6",
  "g13/7g130/bg11/7ffffffffdfffdg10/effdg41/afffeffffeffffffff9fffdffff7g12/79ffffffdff7f",
  "fffff7fbg17/bg15/7g19/dffffffff7fdfffffffff6g11/7g16/7ffffff6ffff6g35/bag10/2g15/"]

/-- Packed bitset 4 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask4 : Nat := sunMask% [
  "g16/7g17/3g23/bg15/efbfffdg17/dg25/7g25/dg28/dffffbg33/eeg23/77fff6f7fffffffdf7g25/7ff",
  "fe6ffffffffefff7fffffffff77g10/ee6g11/6fffffffeffeefdfff6fff6f6fdf7g13/7fffffffefdg11/",
  "cfffffffffefeg30/33g19/bfffbg15/bf3g17/bg13/bfbg30/33g10/7ffff4f4fffe23fefeg29/66fffff",
  "bbfafafafbf37bfef5fffffffdg16/7ffff7g11/7g41/77g22/7g25/7dffffffefffeg15/effdg20/efeg2",
  "1/eg31/7g21/777fff7ffdg20/dg11/dg43/5g10/7ffdfff1ffff3g41/bbfffffbg10/7ffdg21/bg17/eg4",
  "9/efffefafffbfefffffbfffffff66g11/3g16/7ffffffeeg15/abeg65/5g13/dfff5fffff7g25/dfff5dg",
  "11/dg28/7g11/2g11/7fff7f3g33/6fffff2e6fffefbfffff2g129/eeg12/6fff7ffffff77fffff7g21/6f",
  "eg11/dfffe6g12/7g131/6g10/7g12/dg10/affdg11/bffag17/66ffffeffafffeffffeg17/7g12/7dffff",
  "ffdff7ffffff7fbg10/dffffffbg15/7ffff7bg22/7fdfffffffff6g11/7g16/6ffffff2ffff6g35/bag10",
  "/2g15/"]

/-- Packed bitset 5 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask5 : Nat := sunMask% [
  "g16/7g17/3g23/bg15/eg17/eg30/33g25/dg28/dg28/7fffffffffeg31/7fffffffff7g29/e7g10/ef7ff",
  "fffffff77g10/eeg12/6fffffffefceefcfff6fff6f6fdf7g13/7fffffffefcg11/efffffffffefeg30/3b",
  "g15/7fbfbfffbfff7g11/3fbg25/bfffbfbfbg30/33g15/6f5fffe72g33/66fffffbbfafafafbf37bg10/7",
  "g17/7ddff7g11/7fbg23/bg11/ddg10/bffff3bfffffffff57g24/7dffffffefcfefef7f6g12/dg20/efeg",
  "21/efffffffeg23/7g21/777fff7g23/dg55/5g13/dfff1ffff7g18/7g22/bbg19/dffbfffff6g11/7g14/",
  "effffffff7g35/6ffffffffeff6ffeffeffeff7fffff7ffff66g11/3g16/7ffffffeeg15/abeg65/5g13/d",
  "fff5g31/dfff5dg18/bg11/bg21/2g15/7f3g33/6fffff2fffffefbfffff2g11/eg117/eeg11/76fff7fff",
  "ffffdfffff7g35/dfffe7g11/67g142/76g11/dg10/effdg32/6fffffeffafffeffffeg30/7dffffffdfff",
  "ffffff3fbg10/dffffffbg15/7g28/7fdfffffffffeg24/dfff6f5ffffeffff6g25/5fffffffffbag10/6f",
  "bg13/"]

/-- Packed bitset 6 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask6 : Nat := sunMask% [
  "g23/bg28/9g11/5dffff5fffeg17/eg31/3g25/dg28/dg38/eg25/7fffff7fffefffdg31/eg13/7g21/eg1",
  "3/6fffffffefffefcfff6fff6f6fdf7g13/7fffffffff5g11/efffffffffefeg53/7fffff7g11/7g69/efe",
  "g11/6f5fffef2g31/ef6fffffffbfafffbf9f3fdg18/bg10/ddfffffbffffffff7fbg36/dg10/bfffffbff",
  "fffffff5g25/7dffffffefffefef7f6g21/6f6fffdffdffffeg19/efcg53/7f7fff7g23/dg55/5g13/dfff",
  "1g47/bg19/dg23/eg11/eg11/eg41/efffffefffffeg13/ag29/7fbfefffag21/7g61/dffffffbffffffdf",
  "ff5fffff7g25/dfff5dg18/bg11/bffffbffbg13/2g11/7fff7f3fffff2g21/7fffff7fffff3fffffffbff",
  "fff6g129/eg13/6g11/5fffff7g27/7f5dffffdfff6g13/7g145/efffffffffdg13/dg41/afffeg35/79ff",
  "ffffdfffffffff3fbg17/bg15/7dg18/dg10/dg26/eg23/6g11/efffff6ffdg14/bg11/2g15/"]

/-- Packed bitset 7 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask7 : Nat := sunMask% [
  "ffeff7ff5fddffff7fff5g13/3fffff7ffffffdg23/7ffefbfffdfffffdff7ff7g13/dg13/7fff37g15/73",
  "g12/dg23/dffffbfffffffbf9fbg10/777ffffffffe6ffef66ff7ff75g15/667fffffffff7g29/efffffff",
  "ffefef7fffffffff77g10/eeefffffff7f4f6fffffffefeeefeffe2f3f2e2fff7fffffffff3fff3fffffff",
  "6fcf7fffbfbfff8fbfff8fffef2fbg28/33g15/5f3fbfbfbg15/3f3g21/bfbfffffffbf3g13/dg16/33f7f",
  "dfffefeeef6f464fffa23g33/6ffffffbbfaf8fafaf263fff4feffff7dfffffffffd75fff5f5fff5g11/7f",
  "3ffffbbg17/bg11/5fffff7fffffbfffdf3fffb73fff577fffffbffffff76fff5f7f7f55ffffffefeg20/d",
  "g18/7f6fcfff6ff7fffffdffffffff6fffffefefffffdfffffff7f777f7f7f777ffff7ffffff7f575f7f77",
  "7f7f7ffdg20/dg11/dffdg23/5fffff77ff35d7fff55g12/7fff1dbffbbffffffdg10/75g21/bbdbfff3g1",
  "0/777fff3b5ffffefffffffbfff1dbfffffefffdf6fff6f3fffaffffffdg18/7g17/afff2fafffbfffff6f",
  "ffffffffe6f76f667f6f736g15/737fffaeeg15/abeg21/bbg30/e7ffffffff474fffdfffffffff6f625db",
  "feaeg27/7f55ffff77fffffdafcf6fafeeffff5fffbff3f7ffefffef2a3f6f633fffdfffffffff7f531fff",
  "ffffff7fffffffff6f6effffffff6f4fffff2f7fffcfbfefff3ffffeffffcffffff39fffefefbf9bdfefcf",
  "efffdfffefdeefffffdfbfafeg13/afbag10/dfdfffefefffbbffafffefag11/bfffdfffe6f7ffdfddffff",
  "67ff5ff7ffdfdfff777g21/6f67g10/ddffefe7ffffffffdg33/6fff45fffff7fffeff6ffe6ffffeef7fff",
  "f7ffffff7ffee5ffffff6ffff7fffffffffeffeffff7efff7g12/dffeeefff0fff6f676f3fffffefdeff6f",
  "466fffeaef7f7fffffffffafeaefffffffff5fffff2f6fff8affafcfefff2effffffffbff3fffff7e7ffff",
  "ff2fff65ffffffeffffffff77d3g10/dffffff3ffff7ffffffefff77ffffbfffffffafffa7effffffff7fd",
  "fffff5fff6ffffbbbffff337fffff7ffffffff627ffff2ffff7g26/7ff2fffffbafffffff7ff6fbg10/bb7"]

/-- Packed bitset 8 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask8 : Nat := sunMask% [
  "g16/7g17/3g12/dg26/efbfffdfffffdfffff7g31/3g54/dffffbfffffffffdg12/77fffffffffe6g28/6f",
  "7fffffffff7g29/efffffffffefef7fffffffff77g10/eeeg11/6fffffffeffeefffff6fffef6g17/7ffff",
  "fffffdg11/cfffffcfffefeg30/bg20/bfffbg15/bf3g21/bfbfffffffbfbg30/bbfffffffeffeffffcfef",
  "ffeabg33/effffffbbg15/efeg27/7g11/7ffffffbg46/dfffffb7ffff7g25/7dffffffeg22/dg20/effff",
  "f6g17/efffffffeg23/7g21/777fff7ffdg32/dg43/5g17/5fbffbg18/7g22/bffbg14/7fffff3ffffffeg",
  "11/3fbg15/6fffffag43/efff6fafffbg15/e6g11/b7g15/7f7fffeeg16/abeg65/5g17/5g36/dffff7fff",
  "fffdg26/eg13/3g17/3g33/efffffaf7fffefbfefff3fffffffffeffffff7bg111/eeg12/6fff7g13/7g21",
  "/6feg15/efefffffffffdg48/effffff6ffffeg17/eeg35/7g16/eeg13/bffffffffeg11/ag14/bffag18/",
  "6ffffaffffffeffffeg31/dg18/bg10/dffffffbg21/bfffffffbfffbg12/dfffffffff6g28/6f7ffff2ff",
  "ff7g29/2fffffbag10/6fbg10/bbf"]

/-- Packed bitset 9 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask9 : Nat := sunMask% [
  "g10/dfffff7g17/3fffff7ffffffdg23/7g17/7g16/dg34/7g50/bg26/efffff6ff7g20/67g49/efff7g22",
  "/eeg11/6g16/e2f3fff2g49/efffbg28/bg18/3fbfffbg65/dg118/7g29/bg53/7g19/77fff5f7fff55g82",
  "/efffffdg10/7ffffff77g21/77g66/5ffffff7ff35f7fff5g17/5fbg75/eg11/5dbg15/6fffffaffffffd",
  "g36/afff2fafffffffffeg12/77fff7fffff7g17/7g77/e7g10/4g16/75ffffeg31/5ffff77g42/6ffb3g1",
  "7/3g41/7fffffffefff3ffffeg11/3bfffffeffffbdfffffeg17/dfffffeg35/eg29/dffffeg12/6g16/77",
  "g41/eg48/dfffff7fffffffffe6ffffeg31/7g12/effff7efff7g12/dfffeffffffffefffeg16/eeffffae",
  "g35/eg11/effffeg26/bffffdg18/bg10/dg28/bfffffffbfffbg12/dfffffdfff6fffffbbffffb37fffff",
  "7fffffffff27ffff2g31/7g17/7ffffbg10/bb7"]

/-- Packed bitset 10 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask10 : Nat := sunMask% [
  "ffeff7ffdfddffff7g17/3g12/dg23/7ffeg11/dff7g16/dg17/37g15/7g42/bfffffffbfffbg21/eeffff",
  "f6ff7fffdg16/77g49/efef7g21/eeefffffffffef6g17/6f7fee6g13/7fff7fffffffffdg17/cfffefeg3",
  "0/bg18/3fbfbfbg15/bf3g64/b3g15/c77fffa23g33/efffffffffaf8fbfafbf3g10/7g10/d77fffff5g17",
  "/3ffffbbg17/bg17/7fffffffffdf3fffb73g11/bffffff77fff5f7fff57g50/eg23/efffffffefffffdg1",
  "7/777ffff7ffffffffd75f7ff77g73/7fff5d7fff57g16/5fbg10/dg10/75g52/eg11/5g17/6fffffeffff",
  "ffdg36/efff6g11/efffffffffe6f77fe67f7ffb6g16/37fffaeg16/abeg53/e7ffffffffef4g16/35fbfe",
  "ag31/5ffff7g13/afeeg16/efffffffff6feb3g15/d31g19/efeg11/cfffffaf7fffffffefff3ffffeg11/",
  "39fffffefff9bdfffefeg17/dfffafeg33/eg13/eg17/dfffeeffffdfddffff67fffff7fffffffff77g36/",
  "dffeg11/dg33/7fff57fffff7g10/6ffffeeg13/7ffee5g11/7g12/effff7efff7g12/dfffeefffffffeff",
  "feg17/effffaeg13/affag18/eg11/effffeg17/7e7ffffff3fff67g15/77f3g10/dffffff3g16/7ffffbf",
  "ffffffafffa7eg10/dfffff5fffeffffbbbffffb37fffff7ffffffffeb7ffffag31/7ffag14/7ffefbg10/",
  "bb7"]

/-- Packed bitset 11 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask11 : Nat := sunMask% [
  "g16/7fff7g13/3g12/dg26/efffffdg11/7g31/37g16/3g36/dffffbfffffffbfbfbg11/77ffffffffeeg1",
  "2/5g17/7fffffffff7g39/efef7fffffffff77g10/eeefffffffffef6fffffffefeeefefff6fff6f6fff7g",
  "13/7fffffffffdg11/cfffffefffefeg30/33g15/7f3fbfbfbg15/3f3g21/bfbfffffffff7g30/33g15/4f",
  "5fffa23g33/6ffffffbbfafafbfbf373g10/7dg15/7fdfff7g11/7fbffffbbg17/bg11/dg11/bfffffbfff",
  "ffffff5fffffffbffffff7ffffffff7f77ffffffefeg20/dg20/efeg21/6fffffffeg21/7f77fffff7ffff",
  "ffffdfdfff777fff7ffdg20/dg11/dg43/5g17/5fbffbg18/7g22/bg23/3ffffffeg11/7g13/efff6fffff",
  "eg43/efff6fefffffffff6fffffffffe6f7fffffffff37g15/7f7fffaeeg15/abeg63/775g15/7f5dfffbg",
  "28/7f55ffff77fffffdffffffbfffffff5fffbff7f7ffeg13/3g15/7f3g21/6g11/6fffff2f7fffefbffff",
  "f3g17/bfffffefffffffffefefffffffffdfefffffdfffefeg33/efeg11/eg21/eeg12/6fff7fffffdfdff",
  "fff7g35/dfffeg60/effffff6ffffeeffffff7fffffffffee5g11/7g22/7g12/dffffeg10/76fbg20/ag14",
  "/bffag18/6ffffaffffffeffffeg30/7g17/7fbg10/dffffffbg15/7fffffbg22/7fdfffffdfffeg13/7ff",
  "fff7ffffffff6f7ffffaffff7g29/3fffffbag10/6fbg13/"]

/-- Packed bitset 12 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask12 : Nat := sunMask% [
  "ff6ff77d5fddb36f7f3f7ff7a8ffff6bff37ffffffe8effdg18/3f6fb7e44ffffddfdfff7f75f37fbfffff",
  "fff5ffffffdfff3ff31ffb733ffb7bf7bbbfffff1f157f777f39fff5ffffff3b3ff5ffffffbffffffb9b9f",
  "ffffffb9bbbdffffffff5f75ffffffffeffffff7dfefff5f6f6g13/7fffffffff7fffffffff6f6f7ffffff",
  "fff6g17/7f7f7f7fffff77fffffffff7ceffffffffe76f4ffefeffefcfcf67ff6f6f6e6fff7fffffffff77",
  "ff7fffffff6fcf4fffffdfeecfdfff7fff7f7f7g19/3f33fffff33f7fffffbfffff7f3f3f3b3fbf3b3ffff",
  "fffff3f3f7fffffff3fff3f7ff33fffbbbfbbff3f7f7g17/57ffffffffe9e33ffa6affaaafff6f4f5ffb26",
  "3g13/3b3b1fffffff6f4fff6802ffabeabfb9bfbf3b373ffffffffdf7fffffffff3131fff7f5fff7bfffff",
  "fdff33f3ffbffbffbg24/3fdffffffffbff9dff733fffffffff577ff7fffff7fff7fffffff57f5fffffffe",
  "dcfff6f5f45fffffffdeffdg18/7f4f4ffffffffddfddffffff7f7ff7f54f67fdg17/77f7f77fff7ffffff",
  "7f5f5577777g27/dfdffffffffddfdffdg38/5g13/7fff15bfffbfbffffdffffff3ffb15g18/bffb9dg17/",
  "5ffffffff4ffff7ff7ff76f7fffffffefcfff6f6f6f77ff6fed6ffdg18/ef4ffff54f6fffffffff7f7d7ff",
  "ffff5cf6ff7fffdff66f773b33fa3f36g14/37f3763262fabafffffffffefabefffffff2f2fa7ffffffafa",
  "ag21/7f3ffffffff3f33ffef676faaefffffffffef0f55g30/bf3f576a4f4feaaefdbb33f5bbbffffe4ff5",
  "bff3f7f65fffff1b1fff7b2ff6ffffffbfdff31f1fff7e2g14/e7e4fffffffff1fffff1a6ff8df9ffffb3f",
  "f77ffff67f6ffdfbffffefffb9dbdfb1636ff26affb8dfef73ff5ff3e76f3bg10/327a6fffffff3fff5fff",
  "42cfbaeaffb173ff33ff7ff4f76fbdg12/dffdf7f76fff7ff7ffdfcff77f77g34/dff6d7fffffffff777ff",
  "fffffffedfedg12/7f5f5de5f74ffffffffcdfff677f6f77f6ef6c7ff5fffffff67ec5ffffffef7fffffff",
  "ffeededdf57f75ff7777g11/dfff7ff35ff7fe7f76f26fafffdffff6fff6ffffeef6cg10/a6fag14/75f37",
  "fecfaffbdfbff37f3fffdg16/31f7ffa1ff6f33ffffaaffeffbff2f33ffffa8fffdffffff33g10/afff3ff",
  "1f7bfffffffb1ff3d3ff7fff5f76df5fffdf7fef7fb9b9dfbfb1ff6eef7fecfdff30f5df3fefffa2g10/aa",
  "bfdffffffffaf97f00ffffa9addf5fff5f37f3g13/"]

/-- Packed bitset 13 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask13 : Nat := sunMask% [
  "fffff7ff5fddffff7fff7ff7g10/3g12/dg26/6fffffdg11/7fbg29/3g17/5dg11/dg11/5g14/bfbffffff",
  "fbfbfbg11/75g22/5g17/7fffffffff7g11/6g31/7fffffffff7g23/6f4fffffffefefcfefff6fff6f6fff",
  "7g13/7fffffffefcfffffffffefcg43/bg15/7fbfbfbfbfff7g11/3g23/bfbfbfffbfff7g31/3g13/ef7f5",
  "fff2f3g31/ef2fffbfffbfbfffbfbf3fbg21/df5fff7f5fff7fffffffdfff7f3fffffbg29/dg11/bfffff3",
  "fffffffff5f7g12/7ffffffff7f7fffffffefcfffefff6dg11/dg20/6fefffffffffdffdffffffff7fffff",
  "dfeg21/7f7ffffff7ffffffffdfdfff7f7g27/dg11/dg43/5g17/1dbg21/75g18/bfffbdg17/5g22/7g13/",
  "efff6fffffeg47/7g11/6g12/7ffff7fffff7g15/7f3fefffeg15/afeg19/efag41/7f7g17/5dg32/7f5ff",
  "fff7ffffffdbfffffbfffffff5ff5bffff7ffffffff7f7fff7f3g15/7f3g21/7g11/7fffff3f7fffffbfff",
  "ff3g27/dfdfff6f6fff7fffffdfefffff5fffef6g15/7f7g11/7fffffefffeg38/dffff6fff7ff7ffffdff",
  "f7f7g35/dg71/6fffffeffffff7g10/e5g28/7g18/dffffffbfffffefff6g13/efff6g19/bg21/7fffffff",
  "bfffffbg29/bfff7g17/3fbg10/dffffffbg15/7fffffbg13/bg10/dfffffdfffff7ffbf9fffff7g11/dff",
  "f6f5fffffffff7g23/efdfff3fffffbg11/7fbg13/"]

/-- Packed bitset 14 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask14 : Nat := sunMask% [
  "fffff7ffdfddffff7g17/3g12/dg23/7g17/7g34/3g17/1dg11/dg26/bfbfffffffbfbfbg11/77ffffffff",
  "effffff7ffffff5g17/7g19/6feg31/7g10/7g24/5g17/7f7fff7g13/7fff7g11/5g23/7g28/33g17/3fbf",
  "bg15/bfbf7g11/7g13/bfffbg22/7g11/33g13/6fef7fffa6g32/6fefffffffffbfbfbfbfbf3g10/7g10/d",
  "77fffff5g17/3g35/dg17/3fffffffffd77g12/7g10/7g13/efff6dg32/efcg27/efeg23/7f7ffff7fffff",
  "f7fdf5f7ff77g83/5g17/7fbg10/dg10/77g64/7g13/6fff6fffffeffffffdg52/6fffffffffe6f77ff77f",
  "aff36g17/3fffaeeg15/abeg63/e76g17/5dg35/7efef7fffffffbfbff7bfbfffffdff5bff3f7ffffffffd",
  "f5ffffb7g17/5g33/dfffffbf7g11/7g16/bffffefffffdfdfffef6g17/5fffef6g29/5fffeg19/7g21/df",
  "fdffff6ffffff7g10/7g35/dg27/dfedg22/5g13/6fff6ffffeeffffffdfffffffffee7g29/7ffff7g12/d",
  "ffffff3fff7feff76fbg11/6fff6ffffeef7g11/affag18/7g43/bfff6g17/7f7g10/dffffff3g15/7ffff",
  "fbfffffffbfffbg10/7fdfffffdfffeffffbb9ffffb3ffffff7ffffffffef7ffffeg28/eff7ffag14/7fff",
  "fbg13/"]

/-- Packed bitset 15 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask15 : Nat := sunMask% [
  "fffff77dffddb3ff7f3g11/7bffb7fffffff9fffdg18/bffffff5g14/7ff3ffbffffffff5g17/bff3g17/5",
  "dffffff3ffffdffffff3bg10/bffffffbffbfffffffbbffbg11/7g19/efff5f7g15/7g19/6g33/7f7g18/7",
  "g11/7g16/7g24/7g34/7g33/3g17/3fbfffffbbg10/bfff7fffffffbfff7g13/bbffbg31/ebffbg13/6fff",
  "7ffbg16/bbffbg14/ag10/bbffbf3bff3g20/7ff5fffff5g17/3ffbg50/bg11/7ff7fffff7g14/7g17/4ff",
  "ffffffdg26/cg19/7ffffff5g23/7ff7f7ffff7ffffff7fff5g89/5g17/37bfffffbffffdffffffbfff37g",
  "41/dg19/7ff7g13/6fff6fffffeffdfffdg18/effffff7ffeg20/7ff6g12/777ff7g20/bff77fffffffbg1",
  "0/efffefffffffafffeg32/7g20/6fbg15/ddg30/bfffffeaff6g12/7bbfffffffff5bffff7g121/5ff6g1",
  "7/5fffffeg29/7g14/7fffff7ff7ff4fffffdg20/effffff7g10/77g34/dff6g23/effedg18/e5ff4g13/6",
  "fff6fffffef7ffff5fffffff6ffefffffffeg18/7ff77ffff77g11/dffffff3fff7fe7ff6g13/6fff6ffff",
  "fef7g11/a6g16/75ff7fffffffbfffff37fffffdg16/b9ffffb1ff7f3g15/6ffbffffb9fffdffffff33g10",
  "/afff7ff9ffbfffffffbfff7f3ffffffdfffdf5fffdf7fffffbff9ffbff1g14/bff7ffbg35/1g34/"]

/-- Packed bitset 16 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask16 : Nat := sunMask% [
  "fffffffddfdff3ef7g26/dg24/effff4cffffddfffffff7ff7g11/5g10/bfffbffbff3g17/5g20/bbfffff",
  "ffffbffffffbbfffffffffbbbfbg11/7g23/5fffeg13/7g21/ef7g29/7g20/7g11/7g17/7g23/7g58/bfbg",
  "45/bfbfffffffffbg17/bbg35/bffbffag10/efff7fffag34/eafffbbffbfbfffbfbbbf3g20/3df1fffff5",
  "g17/3ffbg30/bfdg11/bfffffbfffffffffdf7ff7fffff7g14/7g13/efdf6ffffffffdg24/cf6ffffffffd",
  "dg40/7ff7ff7g12/df5g33/dg10/ddg43/5g17/1fbg17/bfff3g19/bfffbg32/7fffff7g16/eg11/eg23/e",
  "ffffff7g23/7fffff7g11/3bf3g20/3ff7febafffefeg11/efefffffffafafffffffffbfbg22/7g10/bfbf",
  "ffffff7fbbg12/dfdg31/bfbf7ffbdffffbbfffbbbfffbbbfffffdg17/9fdfffffeffeg11/bdfdg23/efff",
  "ffffffbfffff9ffff9dg16/effeffdg11/ddfdff5ef6fffeg13/5fffeg31/7g14/7fffff7ff7ff4fffffdg",
  "17/7ff6g14/7ff7g35/dff7g42/dfdffdff4g14/7ff6ffffffffcg11/7ffeg21/dffff7ff7fffff7g19/b5",
  "ff7ff7ff6fe6g10/efff6fffffffedg10/bg18/5g10/bfffffb7fffffdg23/9ff7g14/bff2ffbffffeeg10",
  "/b3g10/afff3ff9g16/bffffff5ff6ff5fffff7ffffff9f9fffff5ffeeg10/3ef7ffbfffffeeg23/af9fff",
  "fffffb9g10/7ff7g13/"]

/-- Packed bitset 17 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask17 : Nat := sunMask% [
  "fffffffd5f5dffffffff7ffbg19/dfffdffcf59fffffff4ff5dfeefdff44f3ff67f7fffff7ffcefdff4ff7",
  "ff56fffffffff9fff39fbff3ffffffffbbf7fdfbf5fdfff5ffffffffdfffdfffffdffffff9bbff9dbbf9ff",
  "fffffbbffbbfffffffdff7dg22/5fffefffff7f7fffff7fff6g17/6f7fffffffffefffffff7g11/7ffffff",
  "fff7g10/7eg10/7ff4fffffffeccfcfc7ff6fc74f5fd57ffff56f4ff7ff7fef5f4fce4fffffffdff66f7ff",
  "6ffffefefdfefffefffffffff7fffbf3fffff7fbfffffffbffffffb3fbfbf7fbfff7fffffffffbf3fbffff",
  "fffbb3fffffffbfff7fffbbffbfbb3g15/ef6g15/eaffff9bbffffb2f1fff6f0ffffffffe4f4fff7f7g13/",
  "ce0fffbb7f3fafffaf8a0f1fffffffff6g10/31f1fff7f5fff7ffbf37f5ff33f1g26/77f7ffb1fd9ffffff",
  "f7ff3fffff3fffffffff5f7ff77ffff7g11/77f7fffffffedcfefef5f6ffffffff5fffdf5cf6fffefedfdd",
  "ffdffcfeffffffff77f7fffffffe54fffffdfefffeg16/77f7g15/5f5fff5f5ff57ffff77f7g15/dfddg13",
  "/7fffff7ff7g19/dfff5dffff5fffffff9fffffdfff1f9fff5g11/7fffff7dg18/bfffbg18/dbffff9efff",
  "fff7fffff7fffff7g10/e7ffffe7ffffeg17/e7ffffeffffff7g10/e7ffffefffffe7ffffe7ffffefefffb",
  "3bf3ff7ff7fffffffb37f7ff37f3febffafefeg11/efeff77fffaf2fffff6f6fafafbg31/b3fffbf7ffffb",
  "3fffbf3ffffdfff5g14/7fffbg12/9bff5dd3ff5ff3ffffb3ffff93fffbf7fffdbffffbf7ffffffff7ffb7",
  "f2ff6fffbff3f7ff33f3fffff2g15/3f7ff67ffffa3ffbff3f6ff23f3ffaff2ffe7ffff67f6fff7ffbff7f",
  "fffddf5ff76f6fff6ffffcdfeff7ff5fffcf4ff7fffff5ff5ff76f6ff57f5fffff7ff5ffcff66ffff7ffef",
  "f4cf5ff4ff6ffdeg14/df7ff6fff7fffff7f5ff7ff7g26/77f7dffffdff66g10/7ff6g15/7ffffefffffdf",
  "fddffff4ffffffff4fffff7ff6ff7ffeff4fffdf4ffcdfffffff4ffddfefffdf5fffffefffff6ff7ffcff7",
  "g12/de6ffffb5ff5bf7ff6fe6fffff5ff5g13/ddfffffffffbffffffe6ff6fffffffd4ff0bffffffafffaf",
  "b6ffbbe5ff7g20/bff7fffffff93bffffbbf3ffbffffdffffdf5bf7db3bfffffffffbfbf3dd9ffbbg12/9f",
  "bfbff5ff7df5fffdf7ffffffbf99ffeffffeefffffbf5ff33f5ff3ff5ff66g10/b2f3df66f5dfa2f19f13f",
  "fffa3f7ffffffff02f9bg12/"]

/-- Packed bitset 18 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask18 : Nat := sunMask% [
  "g43/dffffffff5ffffffffcff5ffeffdfffeffffe7f7fffff7ffcefdffcg23/bff3ffffffffbffffdfffdg",
  "14/dg16/dfffffdbg23/dff7g23/5fffeg13/7fffeg17/6f7g29/7fffffffff7g25/6fffffffecffefcfff",
  "6fef6f7fdd7ffffdff5fffff7fef5fffee5g10/e6f7ffeffffefefdg15/7g29/7fffff7fffff7g11/7g11/",
  "7g23/7g17/7g15/eg13/6f5fffef3g11/7g19/cf2fffff7f3fefffbfdf3fdg27/7f5g11/dfff7f3g27/7f7",
  "g17/3fffff3fffffffff5g23/7f7fffffffefcfefef5f6g17/7fffefeg11/efffffffff7f7fffffffef4ff",
  "fffffeg45/7f7fff7fffffff7g71/5g13/dfff1g17/7g29/bg55/efffffefffffeg17/eg23/efffffeg19/",
  "eg23/7ffffb7fbfebffbfefeg17/7g11/6g58/bffffdfff5g31/dfff5fdbfffffbg10/bbg10/bg18/bff2f",
  "feffffff7f7ffb7f3fffff3g15/3f7ffe7ffffe7fffff3ffffe7f3ffaff6ffefffffe7f6g131/6ffffffff",
  "f7f5fffff7g27/7f7fffffdffe6g13/7g143/6feg23/dg29/dg11/afffefbg30/bff7fffffff9bfffffbff",
  "3ffbg16/bbg14/7g19/dffffffdff7g26/eefffffffdffbffdffbff7fffeg10/bafbffe6f5ffeff5ffffff",
  "ffabg10/a2fdg13/"]

/-- Packed bitset 19 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask19 : Nat := sunMask% [
  "g20/7ffbg19/dffffffcfdg15/efdff46g13/7g14/7g20/3fffffffffbfffffff5g14/dfffffffffdg16/9",
  "g20/dff7dg22/5fffefffff7f7fffff7fffeg17/6f7fffffffffeg19/7fffffffff7g10/7eg10/7ff4ffff",
  "fffeecfcfe7ff6fe76f7fff7ffff76f5ff7ff7fffffffefcfffffffdffeeffff6g38/bfffffffbfffffff7",
  "fbfff7fffff7g11/3fbg17/bfffffffbfffbfff7g17/7g15/efffffbfbfffff6f5fff6f3g31/ef2fffbfff",
  "bfafffbfbf3fbg27/7f5fff7ffbf77fdfff7f3g35/dg11/bfffffbfffffffff5f7ff7g18/7f7fffffffefc",
  "fefef5f6g15/cf7g15/efeg21/7fffffffeg20/77f7g15/dfdfff7f7fff7g23/dg16/7g38/5g17/1g17/7f",
  "ffff7g23/bg18/dfffff9g13/7g16/effffff7ffffeg30/7g10/eg12/7fffff7ffffffeg28/77fbfefffbg",
  "15/efeg19/efafbg59/5g35/5fffff5fffffffbfffffbg10/dbffffbf7g14/2fffffffff3f7ff77f3fffff",
  "3g15/7f7ffffffffe7fffff3f6ffeffbfffff2ffffffff67f6g128/7ff6fff7fffff7f5ff7ff7g35/dff6e",
  "g10/7ff7g143/6feg57/4fffffffafffefbg33/7fffffffb7ffffffff3g14/5bfffb7bg13/7ffdffbg20/5",
  "ff7df5fffdf7g17/eefffffffdff77f5ff7ff7fff6g11/afbdfffffffeef5ff53ffffebg10/77fbg13/"]

/-- Packed bitset 20 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask20 : Nat := sunMask% [
  "fffffffd5f5fffffffff7g22/dffffffcg10/4ff7fffeffff44ffff77f7fffff7ffdffdffffffff5g10/bf",
  "ffbffbff3ffffffffbbf7fffbf5fffff7ffffffffdg16/bffffffbbfffffffffbbffbg11/7g23/5fffeg13",
  "/7fffeg17/6f7fffffffffeg19/7fffffffff7g10/7g11/7ff6fffffffefffefe7ff6fe76f7ffd7ffff56f",
  "fff7ff7fef7f4fefeg10/66f7g11/dg15/7fffbf3g15/bffffffb3fffff7fffff7fffffffffbf7ffffffff",
  "fbf3g11/7fffbbffffff7g34/bffffbbbfffffff5fffefbg31/eeafffbbff3fbfffbfbfbf5g20/71f1fff7",
  "f5fff7ffff77f5fff3f1g26/77f7fff1g10/7ff3fffffbfffffffff5f7ff7fffff7g12/7f7fffffffefcfe",
  "fef5f6ffffffffdfffff7df7g15/cfeffffffff77f7ffffffff55g28/77g17/dfffff7g10/77g17/dg16/7",
  "fffff7g32/5fffffffbfffffffff1fbg15/7fffff7g19/bfffbg32/7fffff7fffff7g10/effffff7ffffeg",
  "17/e7ffffeffffff7g11/7g11/7fffff7g11/3bf3g13/b37f7ff37f3febffbfefeg11/efefffffffaf2fff",
  "ff6fffafafbg31/bg11/bbg14/dg31/bfffdffbfffffbffffbbffffbbg32/effeg11/bbg23/bffffefffff",
  "fbfffffbffffag17/effefffffffff7ffffddffff76fffff6ffffcdg11/eg10/5fffff77ffff57g10/dfff",
  "ffe6ffff7fffff7dffff4fffffdg17/7ff6fff7fffff7f5ff7ff7g26/77f7fffffdff7g35/efffffdffdff",
  "fff4ffffffffcg17/cfffffdffcffffffffcg11/dfffffeffffffff7ffdff7g19/b5ff7ff7ff6fe6fffff7",
  "ff7g14/dg16/e6ff7ffffffff5g10/bfffffb7fffffdg23/bff7fffffffbbfffffbff3ffbg16/b3g10/bff",
  "f3ff9g16/bfffbff5ff7ffdfffff7ffffffbf9ffffffffeefffffbf5ffbbfdff3ff7ffe6g10/bafbff66f5",
  "fffaf1ffffffffa3f7ffffffff77fdg13/"]

/-- Packed bitset 21 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask21 : Nat := sunMask% [
  "g43/dffffffff5ffffffff4ff5ffeefffff4ffff7ff7fffff7ffdffdfffffffff7fffffffffbfffbffbff3",
  "ffffffffbbf7fffbf5fffff5ffffffffdg18/bffffbbg49/5fffeg13/7fffeg17/6f7fffffffffeg19/7ff",
  "fffffff7g22/7ff6fffffffecffefe7ff6fe76ffff57ffff77f5ff7ff7fef7fffeeeg10/6ff7ff6fffffff",
  "fdfffffefffffffff7fffff7fffff7g17/7fffff7fffff7g11/7g11/7g23/7g40/bbffffbaf1fffef1ffff",
  "fffffef6g19/eeaffffbff3fffffafffbfdg20/73fffff7f7ffffffff77f7fff3f3g26/77f7fff3g10/7ff",
  "3fffffbfffffffff7fffff7g17/7f7fffffffefcfefefff6ffffffffdfffff7ff7fffefefffffffffefeff",
  "ffffff7ff7ffffffff5ffffffffeg39/dfffff5ffffdfffff77g34/7fffff7g26/5fffff5g17/1g17/7g29",
  "/bg32/7fffff7g16/efffffe7ffffeg17/efffffeffffff7g10/e7g11/7g17/3bfbg13/b77g15/efeg11/e",
  "feff7ffffef6fffff6fffafffbg31/bg11/bg15/dg32/bffdffbfffffbffffbbffffbbg10/bg18/bffaffe",
  "g12/bfbfffffbg20/efffffabfffffbffffaffbffag11/effeg131/6fffffffff7f7fffff7g27/7f7fffff",
  "dffe6g29/7g117/bfff5fffff6fefffffffff7g55/afffafbfffbfffff7g20/bff7fffffffbbfffffbff3f",
  "fbg16/b3g14/3g26/5ff7ffffffff7g17/effffffff7ffbffdff3ff5ff6g11/bbfbff67f5ffabf1fffffff",
  "faff7ffffffff77fdg13/"]

/-- Packed bitset 22 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask22 : Nat := sunMask% [
  "77df5731ff5d33ff773f9f1dfffffffbbf37379f3f319ff57g11/75ff55ffbff7719ff5fffffff19ff7b19",
  "f1fffffff31ff1dfdfddffffffff3b3373fb115ffffffffb11577f57f31b51575fd5d31b155f5fffff1f15",
  "571bf1dffffffb1b137fffffffff51533f337fcccdef8b01c6cfc543fb115fffffff8c014ffffffb99535f",
  "ccf5c2aa2b6fffffff8a0f4f88ff4ffffffecc456a88236f9d51d29f29465c44effffffa0800cg13/0802c",
  "3f802f31951d75d5ff319f1dfffffff0a04c628f0cffffffa8810eec8f2efffffff5f44cffffffffe4fff0",
  "800fbf911fffffffffc01fba88afffffffe4e44fa8800fa8ff9ff1915g13/a0800fe5cf4ff8c40ff1f00f7",
  "5d55731b91d31f115ff9115fffffff5d55533913f33d515f7ff7f31991531ff15f19955719f15ffffffb19",
  "f37f5df5fffffff33f337fefefef4a03cf88f54fff555fffffff2a23ffa88bff19555f6e67efcc014f0ff3",
  "4f09055f0ff34ffffffff8016f28216f0c514f3f6b6f5f55730a00c31b3157ff555fffffff0f00476e46f3",
  "1b515e4e44c64e44522ff14f0a04460af04ffffffa8a006afa2f7f0e40469f00cf7d55731f19f33df153fd",
  "115fffffff7d11f33d13ffffffffddddd31d13ff7ff3ffffbff71ff15g12/b1d317f3f73f71f115ffffff3",
  "1f31d75df153fd355fffffff3f73733df3fb9df9d77f7ff31d71531ff15f1d37g19/b1df1ff9ff9dffffff",
  "6fef46fffffff6af04ffbf15fffffff4af04beffaf35bf1f6feffd2eaf0434ff04fcaffcf6af46ffffffaf",
  "af06a4aff6f4ef06ffff0464c44774e64c2080043f9ff5fffffff0810532802f319515f5c44ca8888d30ff",
  "06f0f044g12/a0c406b19317f2e62621f00f64e446fffffff080443f9ff5fffffff0f045ba88ffff955564",
  "cf4c208ff420ff44f18254e08f44ffffffb1f357a88acef0c44421f04466c45ff4e45f20801f3f971fffff",
  "fff1f01fffffff31951f7fc45f66c45f20ff1ff8805f688f5fffffffefc45fb08a1ff8c41f21f01fe4c546",
  "b9b99d2080043f9515fffffff08414328f2f3195f565c4ed2080f422ff26f0804c618f04ffffffa0f087a0",
  "8256f0cff621f80474c65f70a40d6084047f9515fffffff1d7157f953f719d1f64ffcc62a62661ff04f0ff",
  "4460cff4fffffff08cf6e08626f8cf8cg18/75f555fff7f7fffffff6fe667ffe6ffdddddffffff74d44464",
  "ff44ffd44464df44ffffffe4df46e4d646ffffff65ff6475f57731b13d64e4647ff1b5fffffff088247280",
  "6f75d5f576e66ea0822422ff26f08064e98facffffffa0c126a08226f0c42561f124f6f46630f02c31ff24",
  "g13/0f22432f42fb9fdbd64f4ec22f2262ffff4f0f06471ff35ffffffaff026e4ff66f0f424f1ff64e4c45",
  "6bfa10ea29006bf9117fffffff08006b290ffb19517ecf44eg13/080d6e08f86ffffffffd557afc20ef0c4",
  "06b1f197"]

/-- Packed bitset 23 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask23 : Nat := sunMask% [
  "77df5731bf5d33ff773f9f15fffffff3bf37339f3f319ff57g11/75ff55ffbf77719ff5fffffff19ff7b19",
  "f1fffffff31ff15fdfddffffffff3b3373fb115ffffffffb11577f57f31b51575f55d31b155f5fffff1f15",
  "571bf15ffffffb1b137fffffffff51533f337fcccdef8b01c6cf4543fb115fffffff88014ffffff399535f",
  "ccf5c2aa236fffffff8a0f4788ff4ffffffecc456a88236f9d51529f21465c44effffff20800cg13/0802c",
  "3f802f31951d75d5ff319f1dfffffff0a04c628f0cffffffa0810ea08f2efffffff5f44cffffffffe4fff0",
  "800fbf911fffffffff801fba88afffffffe4e44fa0800fa8ff9ff1915g13/a0800fe5cf4ff0c40ff1f00f7",
  "5d55731b11d31f115ff9115fffffff5d55533913f339515f7ff7f31911531ff15f19155719f15ffffffb19",
  "f37f5df5fffffff33f337fefefef0a03cf08f54fff555fffffff2a23ffa88bff19555f6e67ef08014f0ff3",
  "4f09055f0ff34ffffffff8016f28216f0c514f3f636f5f55730a00c31b3157ff555fffffff0f00476e46f3",
  "1b51564e44c64e44522ff14f0a04460af04ffffffa0a006afa2f7f0e40421f00477d55731f11f33df153fd",
  "115fffffff3d11f33d13ffffffffddddd31d13ff3ff3ffffbff71ff15g12/b1d317f3f73f31f115ffffff3",
  "1f31d31df153fd355fffffff3f73733df3fb9df9d77f7ff31d71531ff15f1d37g19/b1df1ff9ff9dffffff",
  "6fef46fffffff6af04ffbf15fffffff4af04beffaf35bf1f6feffd26af0434ff04fcaffcf6af46ffffffaf",
  "af06a4aff6f4ef06ffff0464c44774e64c2080043f9ff5fffffff0810532802f319515f5c44ca8888d30ff",
  "06f0f044g12/a0c406b19317f2e62621f00f64e446fffffff080443f9ff5fffffff0f045ba88ffff955564",
  "cf4c208ff420ff44f18254608f44ffffffb1f357a88acef0c44421f04466c45f74e45f20801f3f971fffff",
  "fff1f01fffffff31951f7fc45f66c45f20ff1ff0805f608f5fffffffefc45fb0821ff0c41f21f01f64c546",
  "b9b99d2080043f9515fffffff08414328f2f3195f565c46d2080f422ff26f08044618f04ffffffa0f007a0",
  "8256f0cff621f00474c65f70a40d6084047f9515fffffff197157f953f71951f64ff4c62a62661ff04f0ff",
  "4460cff4fffffff084f6e08626f8cf8cg18/75f5557ff7f7fffffff6f6667ff66ffdddddffffff74d44464",
  "ff44ffd44464df44ffffffe4df46e4d646ffffff65ff6475f57731b13d64e4643fb135fffffff080243280",
  "6f75d5f576e66e20822422ff26f08064e98facffffffa0c126a08226f0c42521f124f6f46630f02c31ff24",
  "g13/0f22432f42fb9fdbd64f46c22f2262ffff4f0f06471ff35ffffffaff026e4ff66f0f424f1ff64e4c45",
  "6bfa10ea29006bf9117fffffff08006b290ffb19517e4f44eg13/08056e08f06ffffffffd557afc206f0c4",
  "06b1f117"]

/-- Packed bitset 24 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask24 : Nat := sunMask% [
  "ffff777fffdd3fff7f3fff7g11/3f3fff3f3ffff5g23/7g17/7g12/bfff5g17/37ffffdg10/71ffff77fbf",
  "ff9g23/dfffffbg40/6dd6ffe557fff55fffffffff65g11/75ffffff6g16/5g12/efff77g22/6fffffffef",
  "fe6g16/e2f3ffe2g13/bfff3g11/7f7fff3g11/6fefff3g11/7g16/bffffff3g11/3fbfffag13/efff0g11",
  "/5g19/efff7fffffefffff5g118/7g29/bg53/7g18/777fff4f7fff55ffff5dg12/7fff6fffffdg23/cfff",
  "ffeg11/77g10/cfffff5g10/7ffffff77ffffd5fffffffff75ffff77g17/7g17/7g29/75ffffff3ff35d7f",
  "ff55g16/7fbfffffbffffdffffff7fff5g53/6g11/5dg18/bfffafbfff1g24/dffff7fffffffefff6fafff",
  "ffffffcg11/777fff6f3fff6fbg15/7f7fffffffff77ffffffbfffeg31/bfff7g17/e7fffffffffe45ffff",
  "fdfffffffff35fbffaffffff75g22/55ffff6g11/77g22/7fffffff6ffb3fffff1g10/a1g11/1fffffffef",
  "ffdg13/7fff7fffffffefff7ffffebfffffdffff39ffff76ffffbdffffe4fffff7g10/75fffff6g29/4g17",
  "/effff77g11/5ffff77fffffddffffff7fff57fffffffff77ffff77f7fff5fffffff6fff6g11/557g27/dd",
  "g18/7fff55fffff7fffffffffe6ffffeeg17/cg11/67g12/efff67efff7g11/75g12/efffeffffffdfffff",
  "ffffeeffffaeffffffdffffffafffeg12/dffffeg11/effffefffffffdfffffffff7e7ffffff3fff65g15/",
  "77f3fffffbffffdffffff3fff3g11/67ffffbfffffffefffe7eg10/dffff75fff77ffff3bffffa37fffff7",
  "fffffffff27ffff2ffffff3g24/7ffffbg12/7ffffbg10/3b7"]

/-- Packed bitset 25 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask25 : Nat := sunMask% [
  "fffff7ffffdfffff7fffff7g11/3fffff7ffffff7g23/7g17/7g16/5g34/7fffff7g77/6ff7ffffdg15/6g",
  "12/75g23/5g12/efff77g22/6g11/6g16/e2f3fff3g35/7g11/6fefff3g11/7g16/bg18/3fbfffbg65/dg2",
  "22/77fff5f7fffd5ffff5g23/dg29/eg11/77g10/dfffffdg10/7ffffff77g15/75ffff77g35/7g29/75ff",
  "ffff7fff5f7fff5g19/bg75/6g11/5dg22/efffff7g37/efff6fafffffffffdg12/77fff7f3fff6g17/7g5",
  "9/7g17/e7g10/4g16/35fbffaffffff75g23/5g40/7fffffff6ffb3g16/b3g11/5g29/7fffffffefff7fff",
  "feffffffdffff39ffff76g11/6fffff7g10/75fffff6g65/dffff77fffffdg11/5g10/7fffff77fffffdg2",
  "4/dg28/ddg18/7fffd5g15/e6ffffeg31/7g12/effff7efff7g12/dg12/eg20/efffffag53/eg30/edg29/",
  "dg28/bfffffffefffefeg10/dfffffdfff77ffffbbffffb37g15/27ffff2ffffff7g24/7ffffbg12/7ffff",
  "bg10/bb7"]

/-- Packed bitset 26 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask26 : Nat := sunMask% [
  "g10/ddffff7fffff7g11/3g36/7g17/7g16/7g34/7fffff7g77/eff6ffeff7fff5g10/eg12/75g23/7g12/",
  "efff77g22/eg10/eeg16/eag53/efefffbg28/bg18/3fffffag49/efff7fffffefffff7g221/7f7fff4f7f",
  "ffddffff5g53/eg11/77g10/dg23/7g16/75ffff77g35/7g30/7ffffff3fffdf7fffdg95/6g11/5dg22/ef",
  "ffff3g37/efff6g11/dg11/7f7fff6f3fff6g17/7g55/bfff7g17/eg10/e4dg15/35ffffaffffff75g23/7",
  "g40/7fffffff6ffb3g16/a3g11/5g29/7g16/effffffdffff3bfffff6g10/e6fffff7g10/77fffffeg65/7",
  "fffff7ffffffdffffff7fff5g10/7fffff77f7fff5g24/7g28/ddg18/7fffdg16/e6ffffeg44/efffffeff",
  "f7g125/eg12/dg29/dg36/efffffeg10/dfffffffff77ffffbbffffa3g16/27ffff2ffffff3g24/7ffffbg",
  "12/7ffffbg10/bbf"]

/-- Packed bitset 27 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask27 : Nat := sunMask% [
  "ffffff7fffdd3fff7f3fff7g11/3fffffff7g28/7g17/7g12/bfff7g34/7fffff7g210/bg59/bg28/bffff",
  "ff3g11/3fffffag29/5g19/efffffffffefffff7g221/7f7fff4f7fffdfffff5dg52/eg11/77g10/dfffff",
  "7g17/7g16/75ffff77g35/7g30/7ffffff3fffdf7fffdg95/6g11/5g23/ag35/7fffffffefffeg11/dg13/",
  "7fff6f3fff6fbg15/7g12/7g42/bfff7g17/eg10/e4g16/35ffffaffffff75g23/7ffff6g11/77g22/7fff",
  "ffff7ffb3fffff1g10/b3g11/1g25/7fff7g17/bfffffdffffbbfffff6g10/e4fffff7g10/75fffffeg29/",
  "cg23/7g11/7fffff7ffffffdg10/7g10/7fffff77g29/57g28/ddg18/7fff5g16/e6ffffeg30/eg13/efff",
  "77g16/77g112/eg42/dg22/efffffbfffffffefffffeg10/dg10/7ffffbbffffa3g16/a7ffffaffffff7g2",
  "4/7ffffbg12/7g15/bbf"]

/-- Packed bitset 28 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask28 : Nat := sunMask% [
  "fffff7ffffddffff7g17/3fffff7ffffff5g23/7g17/7g16/5g34/7fffff77fffffdg70/6ff7fffdf7ffff",
  "7fffffffff67g12/5g23/5g12/efff77g22/eg10/e6g16/e2f7ffe6g13/bfff3g11/7fffff3g11/6fefff3",
  "g11/7g16/bg18/3fbg21/7g11/7g154/7g29/bg53/7g19/77fff5f7fffdffffffdg46/cfffffeg11/77g10",
  "/efffffdg10/7ffffff7ffffff5fffffffff75ffff77g35/7g37/3fff5d7fffdg19/bg10/dg10/5g53/eg1",
  "1/5g23/eg43/efff6g11/eg12/77fff7f3fff6g17/7f7g21/eg31/bfff7g17/e7fffffffffe4ffffffdfff",
  "ffffff35fbffaffffff75g23/5ffff7g43/6ffb3g16/b1g19/efffdg17/7fffffffefff7ffffeg11/39fff",
  "ffeffffbdffffe6g16/75fffffeg29/4g22/77g11/dffff7fffffffdg11/7fffffffff7fffff77g29/ddg2",
  "9/dg18/7fff5ffffff7fffffffffe6ffffeeg17/cg12/7g12/effff7ffff7g11/75g12/efffeg16/eeffff",
  "aeg13/afffeg34/eg17/7e7ffffff3fff6g16/7ff7g10/dffffff3g15/67ffffbfffffffefffe7eg10/dff",
  "fff5fffffffffbbffffa3ffffff7fffffffffa7ffffaffffff7g24/7g17/7ffffbg10/bb7"]

/-- Packed bitset 29 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask29 : Nat := sunMask% [
  "ffffff7fffddbfffff3fff3g19/7g28/77g16/7g12/bfff3g40/77g28/557g16/7g139/effeg68/efffffe",
  "g32/dfffffd3g17/ag28/55g19/efff6ffffdeffff77g220/77f7fff5dffffdffffd5dg15/77g31/7fff67",
  "g10/d7fff7f7fffdddfff77ffff7fffff99fbfff9fbffd1dg15/73g35/37g12/bffb77fffffffff3b7ffff",
  "ff7fffdfffffdg95/6g11/cg23/af7fff3g29/6g11/4g11/dg11/7f7fff4dbfff8f3g28/5g42/bfff77fff",
  "feg10/7eg10/ecg22/efffff7d5g21/6d7fffff7g10/d7g10/cdg10/7ffffd5fbffabf3fff1g19/7fff5g2",
  "2/c5g34/bbfffff6g10/ccfffff7g17/ef7ff7g23/dcg17/dg13/bfff7fffff7f7ffd7dffffff7ffd5dg15",
  "/77f7fff5g23/477ffff7g12/eff767g27/ddg22/effffffddg21/767g12/efff57effff7g10/77g111/76",
  "fffff6g29/2fffffbdg21/777ffffbg12/7fffff7fffdfdffff77fff77ffffb3ffffaag22/6fffff77g24/",
  "7ffffag12/7g10/effff3bf"]

/-- Packed bitset 30 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask30 : Nat := sunMask% [
  "ffffff7fffddbfffffbfff7g19/7g28/7g17/7g12/bfff7g40/7g266/eg57/bg29/5g19/efff7g10/77g22",
  "0/77f7fff5fffffdfffff5g16/77g31/7fff77g10/d7fff7f7ffffddfff77g40/77g66/7ffffff7fffdfff",
  "ffdg107/dg23/bf7fff3g29/7g11/5g11/dg11/7f7fff5dbfffdfbg28/5g75/edg22/effffffdg23/dg17/",
  "dg23/7g10/bbg29/5g58/bbfffff7g10/effffff7g83/7fffff7f7fff7dffffff7fff5g16/77f7fff5g24/",
  "77ffff7g12/eff7g53/eg44/efffffeg172/dg53/dfffffffff77ffffbbffffabg22/6ffffff7g24/7ffff",
  "bg12/7g15/3bf"]

/-- Packed bitset 31 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask31 : Nat := sunMask% [
  "ffffff7fffffbfffffbg23/7g28/7g17/7g12/bg44/7g389/7g229/dg89/dfffffffff7g35/7g65/7fffff",
  "fff7g143/7g71/7ffffdbfffff3g28/5g63/7g11/eg23/eg173/bg257/eg29/7g20/eg172/dg53/dg15/bf",
  "ffffeg23/6g31/7g17/7g15/3ff"]

/-- Packed bitset 32 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask32 : Nat := sunMask% [
  "ffffff7fffffbfffff3g52/7g17/7g12/bg44/7g29/5g269/dfffffdg47/dg29/dfffff7g239/dg95/9ffb",
  "fffffbffdg17/7g50/bffbg11/bffffffff7g143/7g71/7ffffdbfffff3g28/5g63/7g11/eg23/eg29/7g5",
  "6/7g23/7g26/dg35/bg17/eg26/7g76/dfffffffffdfdg99/dg23/efffffffdg171/7g43/dg21/7g19/7ff",
  "fff7fffdfdfffff7fffffffffbfffffeg23/eg31/7g17/7g15/bff"]

/-- Packed bitset 33 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask33 : Nat := sunMask% [
  "ffffff7fffffbfffff3fff7g48/77g16/7g12/bfff3g40/77g29/dg293/ag29/5g34/77g220/77f7fff5g1",
  "1/5g16/77g31/7g15/d7fffff7ffffdffff77g17/dfffff7g16/77g35/7g37/7fffdfffffdg95/eg11/cg2",
  "3/afffff3g29/6g11/cg11/dg13/7fff6fbfffafbg28/7g52/eg10/7g11/eg23/eg61/dg10/7g10/bbf7ff",
  "f1g19/7fff5g58/bbfffffeg10/eefffff7g47/eg35/7fffff7ffffffdg10/7g16/77g29/57g22/77g28/d",
  "g22/effffffddg22/eg17/d7fffff7g10/77g111/76g42/dg22/77ffffbg12/7fffff7fffffdffff77ffff",
  "7ffffb3ffffabg22/effffff7g24/7ffffbg12/7g15/bbf"]

/-- Packed bitset 34 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask34 : Nat := sunMask% [
  "7fffff7fffff3fffff3g16/7g11/d7g22/7g17/7bg11/bffffffffdg29/5fffff5ffffffff7g20/5g35/7g",
  "122/bffdg17/dg35/dg86/effeg17/7g35/7ff7ff7ff7fffff3ffffffff7g11/7g71/7g113/5ff7ffffe3f",
  "fffffff5f7fffffffffcfefff6g11/6feg15/4f6g12/effffebffff7ffffffeff7fefffffffff5ffbfffff",
  "bffdg17/7g50/bg23/7fffff7fffff3ffff7fffffffff7g56/bg17/7g41/7fffff6g59/efffff7ffffc2ff",
  "fff3g28/5fffffeg11/efffff7g12/efffffbg20/7g11/cg23/cffffffff6g20/7g38/7ffffffffdffffff",
  "ff3g23/7g26/dg32/bg20/effbffff7fffffffffef4ffffff7ffff57g16/eg23/7bg16/efffffffffcfdg2",
  "3/dfffdg13/eg11/cfffffeg51/dfffffff7fffffffffef6fffefffffffdg21/dfeg17/7fffff7ffffffeg",
  "116/5g29/6f4fffcfffffffdfff7g17/7f7g17/6fffff7fffcfffffff7fffffffffdfffffcg17/cfffffcf",
  "ffffff7fffeg19/7g17/7fffffffffefffffff7"]

/-- Packed bitset 35 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask35 : Nat := sunMask% [
  "ffffff7fffffbfffff3g16/7g35/7g17/7g12/bg38/5fffff7g29/5g35/7g125/dg17/dg35/dg107/7g35/",
  "7g221/dg17/dg11/cfffffeg77/dg11/dg17/7g74/7g149/7g65/7fffffbfffff3g28/7g63/7g11/eg23/e",
  "ffffffff7g20/7g56/3g23/7g26/dg53/eg26/7fffff7g68/dg25/dg29/dg65/7fffffffffef7fffefffff",
  "ffdg41/7fffff7g123/5g29/6f5g11/dg21/7f7g17/7fffff7fffdfffffff7g15/eg17/efffffeg31/7g17",
  "/7g17/7"]

/-- Packed bitset 36 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask36 : Nat := sunMask% [
  "ffffff7fffffbfffff3g29/7g22/7g17/7bg11/bg44/7g29/7g161/dg197/7g239/dg95/dffbfffffbffdg",
  "17/7g50/bg167/7fffff7g77/bg28/dg63/7g11/eg23/effffffff7g20/7g56/7g23/7g80/efffffff7g18",
  "/7ffff57g40/7g141/dg23/efffffffdg171/7g43/dfff7g17/7g19/7g17/7g15/eg23/efffffff7g23/7g",
  "17/7g18/"]

/-- Packed bitset 37 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask37 : Nat := sunMask% [
  "7fffff7fffffbfffff3g52/7g17/7bg11/bg44/7g29/7g35/7g122/bffdg140/eg20/7g35/7fffff7g233/",
  "dg47/eg14/efffffbg26/dg29/7g91/7g126/7fffff7g59/eg10/dffffffbg65/eg38/eg32/6g20/7g38/7",
  "g17/3g23/7g59/bg20/effbffff7g18/7ffff57g40/7g17/efffffffffdg43/eg17/eg59/7g23/dg23/eg1",
  "7/7fffff7ffffffeg160/dg21/7g19/6fffffffffefffffff7fffffffffdfffffcg31/7g23/7g17/7fffff",
  "ffffefffffff7"]

/-- Packed bitset 38 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask38 : Nat := sunMask% [
  "7fffff7fffff3fffff3g16/7g11/dg23/7g17/7bg11/bffffffffdg29/5fffff5g29/7g35/7g122/bffdg1",
  "7/dg143/7g35/7ff7ff7ff7g26/7g71/7g113/dg17/dg17/eg29/eg47/5g29/7g176/7g47/7g59/efffff7",
  "g11/3g52/7g18/bg32/eg23/cffffffff7g20/7g38/7g17/3g23/7g80/eg19/dffffff7ffffd7g68/dg25/",
  "dfffdg25/dfffffeg59/7g15/efffffffdg23/eg17/7fffff7g153/7g13/dg21/7f7g17/7fffff7g11/7ff",
  "fffffffdfffffcg23/eg31/7g17/7g17/7"]

/-- Packed bitset 39 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask39 : Nat := sunMask% [
  "f7dff739ffdd33ff7f3fdf5dfffffffbff373fbffff99ff57g22/7f59g11/9ff7f3bf3fffffffb5ff1ffff",
  "fdffffffff3f33g15/b31d77f77f7bbf1df5ff5dg16/5ffbbfbfffffffb9bfbg11/5db7f33fffdfdffdf65",
  "d6dfe5f7ffff5fffffffef675fffffffddf75fcdg17/eff7g13/ddff7fffff7fdd75dfffffff7g10/b7dbd",
  "g14/3fbbd3fbbff7fdfdff7dg17/bfdf7f9fbfffffffbb9fbfffbfbffffffff7ffddfffffffff6fffbf22f",
  "bfff3g10/33fbbbaeg29/7g34/77ffff77f33bb3f33f33ffffb3ffffffff7f77f73bb7f7bff3g17/3fffbf",
  "7ff3bfffffffffb3bfbff7ff7ffffffff7f77ffffefffff67fffff5fffff5fffffffffb23ffffaffff9f5f",
  "fff67g11/3fff9f5fffff3fffffffffdfbfffbb3fffd75fffffbff7ff5775ff4f75ff7f7fff55fffffffff",
  "e4577ee6ffffffff7ee4dg11/dffefcg14/dfff7fffff7f5ef67fdg10/75f7df73ff3f7fff15fffffff7d3",
  "1f73f77g31/73ff3g14/bffbff7f77g13/3fff5f7fdfdg16/737bfffffffdf9dg17/5ffff7g39/ef67ffff",
  "fff7ef7ffffffdffffffffefe7ffffeffdffff6ffffdg10/65ffeffff6efeg21/ef6fffff75fee6f777e66",
  "f23f22fbg12/3f37777f37ffbff37g42/b3ff3ff6e767b7f33fffe6c7fffffffbf64fbfdffdfffffffff35",
  "5bbaaffffffff6ecfcdg10/65ffbff7eacf6fffffffbbfff7bbbffffff7f5bff355f7ff5ffff75f3ff33f3",
  "fff1ffffffff3f31g13/7ff75g11/bfffffff7fff7g14/7ff7ffdffdfbdf31fffef4fb9bbdd31c24fffff7",
  "ffffffff3f75dbbafef799ffd75f7fdg10/6fff8f4fff8fffffffffb1ffffb3bb7ff4ffffb5ff5df6df5ff",
  "9bebde9feafffff77fffffff3d735ffb77fffffffe5ffcdg10/75ffff47f1dg10/19ffff3bf37fcdfcdg18",
  "/75f75ffffff7fffffff6fe6ffffeefffdfddg16/65ffffcg14/7dff7f7ff77fffffffdff75g109/efeef3",
  "1f73d31ff7g14/ef6ff73fffff9ffbd75fffdg16/67f9ffbfffffffbfffb7f7fff7fcfffdf5ff75f6ee5ff",
  "fbb0ffbfa1fffdb17fffffffa8a0ff3bafff99f5ffcfe4g15/8ff7f08fag12/7ffffffffcfcff5fb97"]

/-- Packed bitset 40 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask40 : Nat := sunMask% [
  "fffff77fffdd3fff7f3g15/37g11/5g23/7g17/7g12/bfff9g17/3g16/71f7ff77g29/dfffffbg23/7g16/",
  "7ff7fff5f7ffff7fffffffff775g11/5g23/7g17/7fffffffff7g24/dg17/bf7g33/df7fffbg17/bg11/dg",
  "16/b3g17/3fbffbg30/7g154/77fffff5g17/3ffffbg30/dg23/3ffff77fffffbffffff7ffff4f7fff7f7f",
  "fff7g10/57g34/cg29/6g23/7ffffff7fffffffff75ffff77g35/7g37/3fff7f7fffdg17/77bg10/dg64/e",
  "g11/7g17/efffffeg59/6g12/77fff6f2fff2fbg15/777g10/7g58/bfffffe7fffffffffe4g16/355g35/7",
  "efff6g12/7bg10/dg118/efbffbdf7ffe4g16/75fbfffef7g27/4g19/bfff7fffffffbfffdg12/dg11/7ff",
  "fffffff777fff77g29/dg29/edg18/7fff5ffffff7g10/6ffffeeffffffdg22/eg18/7ffff7g12/dg120/3",
  "fff7g16/7ff7g10/dg22/67ffffbg12/7g11/dfffff5fffffffffb3ffffa3ffffff7fffffffffb7ffffag3",
  "1/7g17/7g15/bb7"]

/-- Packed bitset 41 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask41 : Nat := sunMask% [
  "ffffff7fffff3fff7f3fff7g11/37g11/5g23/7g17/7ffff3fffffffbfff3g34/75ffff77g29/5g161/dg1",
  "7/bg35/dfffffbg17/bg29/bfffff3g11/3fffffeg29/7g34/77g118/77fffff5fffff7g11/3g11/5g23/5",
  "fffff3g17/3fffffdfffffbfffff7f7fff4f7fffffffff57g10/dfffff6g29/cg18/7g27/7ffffff7fffff",
  "d5fffffffff75ffff77g35/7g37/3fffdf7g99/eg11/7g23/eg59/eg13/7fff6f2fff2fbg15/7g12/7g42/",
  "bfffbfffffeg10/7eg10/e4g16/7f5fffeg31/7efff6g12/7g11/dg10/7fffff5f7fff3f7fff1g11/1g71/",
  "bfffffeg10/e6fffff7g10/75fffffef7g27/4g19/bfff7fffffffbfff7fffff7ffffffdg11/7fffffffff",
  "7f5fff77g29/47g48/7fff5ffffff7fffffffffe6ffffeffffffddg22/eg18/7g16/77g112/efffffff7g2",
  "0/7g12/bdg22/67ffffbg12/7g11/dffff77ffff7fffff3ffffe3g16/e7ffffeffffff7g24/7ffffbg12/7",
  "g16/b7"]

/-- Packed bitset 42 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask42 : Nat := sunMask% [
  "ffffff7fffdd3fff7f3g15/77g11/5g23/7g17/7ffff7fffffffbfffffffffdg28/75ffff77f7fff7fffff",
  "7g17/5g34/7g122/bg94/dg16/bg17/3ffffeeg29/7g34/7fffff77f7fff7fffff3g16/7g12/3g17/bffff",
  "f7g23/7g10/7g11/77fffff5g16/73g11/5g17/bfffff5g41/5g13/7g14/ecffffe6g11/7g17/cg46/7dff",
  "fff3g17/1ffff77g35/bg43/7g20/7g13/dg17/dg77/7ffffefffffff7g15/eg11/eg30/5ffffff7fff7fa",
  "fffbfbg15/77g10/3g43/bg11/bffffffff7cg10/e4fbg29/7g15/efffffffefffeg143/cg10/e6g17/5df",
  "fffef7ffffd7g15/efffff6g23/7g12/dg65/dffffcg53/5ffffff7fffffffffe6ffffeefffffddg22/cg1",
  "8/7fffff7g153/6g12/bdg22/67ffffbg12/7g17/5ffff5fffff5ffffe1g16/e2ffffeffffff5g24/7ffff",
  "ag12/7g18/"]

/-- Packed bitset 43 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask43 : Nat := sunMask% [
  "fffff77dffdd33ff7f3g12/bff37fffffff9fff57g22/7f5g15/7f3ff7ffffffff7g17/bf73g16/71d7ff7",
  "7f7bfffdffff7g17/5ffbffbg23/7dfff7g111/7g11/7g22/7g12/7g22/7g50/73g17/3fbg33/7g40/7fff",
  "fffff33f73g16/7fff3ffffffff3g26/3g11/7fffff7ff7ffffffff7f7fffffefffff77fffff5g16/73fff",
  "feffffff7g17/7g34/77ffffffff7g10/75ff7g17/4ffffeeffffffff7ff7g17/cg26/5g22/77ff7f7ffff",
  "5g10/5f77f77g79/7g20/7bfbfffffffffbdg17/dg76/efffffeffdffff7g15/6dg10/eg23/7ffffffdfff",
  "eff77f77fabfebg14/bff7777f77ffbff77g55/7f7fffff6f7fffffffbf66fbffffdg24/7g15/65fffff7e",
  "aff6g12/7bbfffffff7f5fff7f7g123/66g16/75fffffef7fffff7ff7g12/6fffff6g23/7g28/eeffffff7",
  "fffffffff777fff77g23/7dffffdg20/7fff7fffffdg21/75ffffff7g10/6ffffeeffffffdg22/cg18/7ff",
  "ff77g132/31ff7g16/7ff73fffff9ffbd77g20/6ff9ffbg20/dfffdf5fffdf6feffffff1ffbfe1g14/aff7",
  "ff3fefff9ff7g24/7f1g15/7g18/"]

/-- Packed bitset 44 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask44 : Nat := sunMask% [
  "24f4c435f79921f48f2ffcf839f5f5f8f480a4f4f9f1ff912ff6a264f4c4ffffff21f4c264f5af64f4d4a9",
  "f58022fef274f4cfa0f6f80cf44915f51f01f60fffffff08f4481ff4098ff44851ff192ff62a00fe0affff",
  "1f81f44ac4f42f01f409a3f72a22fe7affffff20f4f81ff5511ff5190ffd0ffffff60ff5204ff520ffffff",
  "5fff552ff7fa0fff01fff5570fff426ff7ffffffffcfff442fff725ff55f0ff5f016f4f013f5f993f4ff92",
  "fcf01ff4f41af4f092f4f85bfff13ff7fa92fff0fff5f3f3f4f256f4ff3af4f493f5f432fff357f4fff3f5",
  "f12fff6233f73b23f62f2afff22af66a3fff33a2f66a77ff772ffe3232f632ffff3733f77bffffffa2fe22",
  "b3f73b22fef2ffffff22f6f205f55919f51901f51f01fff809f5184df5dc81ff58d1ff19ffffff9bff99ff",
  "f71b01f57a45f53f01f51881f51f37ff7a65f55f01f5fcfcfc58f1f539f1ff1ff0fcf8faf63af8f41ff2fc",
  "79f1ff19fffffffcfcdcfff51bf1fc5ff4f43ff9fc98f1f518f2fefafff55ff8fff815f55ffffffff1f42f",
  "00fcff08f4ff5ff44fc0f44f51ff9f3ff73f00f41ffff59f41f44f55f53f44f4ffa3f72f32fe7f44ffff22",
  "f7ffffffff57f51951f40f50fff058f4005aff04d4f45cffffbb7ff626fffffffff533d1f44a74f72g14/a",
  "fefa56f64fffffff95f441ddfdffffffff91fdf1fbff37bbf62f99ffddd1ff19bff62795f403fff517f3f6",
  "6bd7f4ffd7f45599ff01b3fe73dffccf91f5f754fff455ff7d45ff7ffcfffc4cff64ddff75d4ff6c55fff5",
  "6ffff666ff66ffff77cffffe4fff6f44ff64fdffecffffff4fff6f44fff404f4f031f51989fc8f40fcf808",
  "f40019f55195f55b51ff1f2ffeaa44fcc4fff7f301f4f244f42f04f4f081f50f22fef244f46f00f4f006f4",
  "4f1ff53f11f40f04fcg14/80f45fffffff2ff62f00ff0ffff51f23f6ffe4f42ff8f40f81f5cf22feff4cf4",
  "4f44f4ff9ffdd955f55dffffff02fcf119f711g12/51ff11affeab00f401fff5134bf54354f42f20f501ff",
  "ffff66fe7744f44f39f5ff9fffc8fffffffff62f1ffff0fff6011ffe00ffffcc5ffff57ff622fffffffff7",
  "13bff66f5ff6bfffffffbfff333ffe72ffffff1ffff0ffffff9bfd9f8bfe8faafefadbfdb98bfe888ffcc8",
  "dfff99affeaafffffffffd9babfccffffdbf9bfd9dffffffaafefaffffff8ffcff4ff6475ff55dcfff4f4f",
  "fcf44ff44c6ff444cff66c5fff556ff667fff44cffffffcffcce4ff46f6ff66ecfff44effef64ff46f4ff4",
  "f4g120/01f44fffffff09f4004df4ff81f44851ff917fff3341f400fff55f0ff442cdfdbfffffff81f5403",
  "3fe7a65f45f81f4f004f44311f51d09f41f88fcf90cf4a12af62fc0f46b55ff55affeab01f405ffffff01f",
  "4f344f42f02f403e5ffc5ffffff45f44f44f4f5"]

/-- Packed bitset 45 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask45 : Nat := sunMask% [
  "24f4c435f79921f48f2ffcf039f5f5f8f480a4f4f9f1ff912ff6a264f4c4ffffff21f4c264f5af64f4d4a1",
  "f58022fef274f4cf20f6f004f44915f51f01f60fffffff08f4481ff4098ff44851ff192ff62a00f60affff",
  "1f01f44a44f42f01f409a3f72a22fe7affffff20f4f81ff5511ff5190ff50ffffff60ff5200ff520ffffff",
  "5fff552ff7f20fff01fff5570fff426ff7ffffffffcfff442fff725ff55f0ff5f016f4f013f5f913f4ff12",
  "fcf01ff4f41af4f092f4f853fff13ff7f212fff0fff5f3f3f4f256f4ff32f4f493f5f432fff357f4fff3f5",
  "f12fff6233f73b23f62f22fff22af6623ff733a2f66a77ff772ff63232f632fff73733f773ffffff22f622",
  "b3f73322fe72ffffff22f6f205f55911f51901f51f01fff809f5184df55c81ff5851ff19ffffff9bff99ff",
  "f71b01f57a45f53f01f51881f51f37ff7a65f55f01f5fcf4f458f1f539f1ff1ff0fcf8faf63af8f41ff2f4",
  "79f1ff19fffffffcfcdcfff51bf1f45ff4f43ff9fc98f1f518f2fe7afff55ff0fff815f55ffffffff1f42f",
  "00fcff08f4ff5ff44f80f44f51ff1f3ff73f00f41ffff51f01f44f55f53f44f4ffa3f72f32fe7f44ffff22",
  "f7ffffffff57f51951f40f50fff058f4005aff04d4f45cffffbb7ff626fffffffff53351f44274f72g14/a",
  "fefa56f64fffffff95f441ddfdffffffff91fdf1bbff37bbf62f99ffddd1ff11bff62795f403fff517f3f6",
  "63d7f4ffd7f45591ff01b3fe73dffccf91f5f754fff455ff7d45ff7ffcfffc4cff645dff75d4ff6c55fff5",
  "6ffff666ff66ffff77cffffe4fff6f44ff64fdffecffffff4fff6f44fff404f4f031f51989fc8f00fcf008",
  "f40019f55195f55b51ff1f2ff62244f444fff7f301f4f244f42f04f4f081f50f22fe7244f46f00f4f006f4",
  "4f1ff53f11f40f04fcg14/80f45fffffff2ff62f00ff0ffff51f23f6ff64f42ff0f40f81f54f22fe7f44f4",
  "4f44f4ff9ffdd955f55dffffff02fcf119f711g12/51ff11affeab00f401fff51343f54354f42f20f501ff",
  "ffff66fe7744f44f31f5ff9fffc8fffffffff62f1ffff0fff6011ff600ffffcc5ffff53ff622fffffffff7",
  "133ff66f5ff63fffffffbff7333ffe72ffffff1ffff0ffffff9bfd9f8bfe8faafefa9bfdb98bfe888ffcc8",
  "dfff99affeaafffffffffd9babfccffffdbf9bfd9dffffffaafefaffffff8ffcff4ff6475ff55d4fff4f4f",
  "fcf44ff4446ff444cff66c5fff556ff667fff444ffffffcffcce4ff46f6ff666cfff446ffef64ff46f4ff4",
  "f4g120/01f44fffffff09f4004df4ff81f44851ff113ff73301f400fff55f0ff442cdfdbfffffff81f5403",
  "3fe7265f45f01f4f004f44311f51d01f41f88fcf90cf4212af62f80f46b55ff55affeab01f405ffffff01f",
  "4f344f42f02f403e5ff45ffffff45f44f44f4f5"]

/-- Packed bitset 46 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask46 : Nat := sunMask% [
  "77fdd77dffddf3fdbf3ffdf9fffffffbffb3fffffff9ffb17ffff7g12/3ffff3fdfdffffffffbffddfbbg1",
  "0/b3fffb7ffd5f75f5dff5f75g13/7ffd5dfff55dfdff7d7fff7f77ff7fffff5ffff55ffffdg14/77g10/7",
  "5f5fdg109/7fdf7fffffff7f5fff3fdf1ffffff7bfdf5bff5fffbfff3ffffffb3fff3fff5f7fff7fffffdf",
  "fffffffbbf5f577fff3f7fffff7f5f5ffff66fffffffbf62f3bfff2ffffff3fff37bff6eeffff77fffe763",
  "ff672ffffff3ff77bg12/bbf7bb7g14/7f77fff7f7ff7fff3f77ff3g10/6ffffee3fffaffff3bffffffbbf",
  "fbbffffbb2ffffaffffbfffffffb3ffbf37ff7ffffffff7f7fffefffef5f77df1ff1ffffdf8fffffff8fd3",
  "ffbfdf9f9ff79fffffffefffefff51bfffdfffffdfffffffff1f599f3fffbfff57ff9fffb77fd5ffffffff",
  "1fc2g13/7ffc4fedfcdff9ffbfffff7f23fefffffd9f6ffd4g13/b3ffbf33ff7ff5ffffbbg17/bf62f78ff",
  "f0ffffff7fff0ffdf55dffffff7ff676g15/76afcffag14/bfffbffff7g10/ccg16/df1ffffffbffeafbff",
  "fddffffbdfff6f7bff6a3fffd97fff7effffeg14/bffff3fffdffffffff7ffff6g17/eg10/77fdffeffdff",
  "ff6ffff666ff66ffff77effffeefffeg12/dg10/7ff7fff5effeff77f77ffbfebg13/3bff77b7f77ffbff7",
  "fefffee67feefffffff2ff7f6g12/b3f7bf33fffff7f77f73f7ff6ffc5f7ff57ff9f46facfdg26/6fffeg1",
  "0/55f3ff7ffecfceffffffffdf7dfbbfffffff77f7ff5g114/cefffffffff66ffffffcfffffffffe4cffff",
  "ccfffffd7ff77g11/5ffff76ffffeg18/7fffffff7ffffdfffffffffdffffffcfeefefeffffffeffeeffff",
  "dddffffffefffeefffffffffddfeffdcffffdg32/6ffef77fff5fffff5feffef6ffffff6ffe66effeeffff",
  "f75fff6fffff6eeffffffeffdceeffceg11/d5fffff7ffffff7ffff5g121/1ff7g13/6dfeffe1f468f9ffb",
  "17fff7763f662fff5ff2ff566edfdbfffffffbff5f137ff7ffdfffff5f5f5fefcf7f5fd5dfbfc1ff8fcf9f",
  "ffffffafe2ff1fcfbfdff7ffffeeff7fef7fffffffffdf3fdfcag11/dg11/7fffffff"]

/-- Packed bitset 47 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask47 : Nat := sunMask% [
  "77ffff7dffdff3ffbf3g12/bffbffffffff9ffbg19/bffffffdg16/bg11/b7g10/7fffdfffff7g17/5ffff",
  "f7ffdff7f7fff7g17/5g146/7g11/7g17/bg11/bg40/bbffff77g34/bg17/bg29/bg17/bbg22/7g12/3ff7",
  "ff7g16/e3g46/b3ffbf37ff7g14/efffff7ff7fffff5g17/3ffbfffffbff7g38/3ffbg11/7fffffff77g14",
  "/6g17/4fedg14/7g17/4g19/7fff7ff5g28/7dg17/dg35/dg68/bfbfffffffffbg61/7g33/7ffdffeffdff",
  "ff6g17/efffffffffeg23/7fffffffefffff77ff7g20/bff7fb7ff7ffbff7fffffeg13/ag36/7ffffeg12/",
  "bffefbg29/efffeg13/bfffffefffeg13/bg141/6g17/4fffffefffffff7g21/6g23/7g29/eg31/efffeg1",
  "7/dg43/7fff5fffff5g17/6fffffeg25/efffcg158/1ff7g20/1fffff9ffbf7fff7g17/6ffdffbg13/3fff",
  "fffdfffff5g11/7ff5ffbff1g14/aff2ff1fffffdff7fffffeg47/7fffffff"]

/-- Packed bitset 48 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask48 : Nat := sunMask% [
  "7fffff7dffddfbffff3ffffdg19/bfff5g23/7fdg14/dfbbg10/bbfffffffdfffdf5dffff77g16/dddfff5",
  "7fffff7f7fff7g17/5g34/7g125/dg15/bfdfffffffffbg40/bbg35/bf6afbg15/bffff6eg29/7g13/bbff",
  "bg16/7ff7fff7f7ffffffbf77g29/3g17/bg19/bbffbg16/7fffffffffdff7fffff5ffffdfffffffffefff",
  "ffffdfffdg20/7g20/dffdg10/77ffdffff7ffd7ffffffffdff7g16/ccffffeg12/7g11/dg29/7g26/bff3",
  "f7dg14/9ffff77g32/dffbg14/bg39/5g10/bg11/bdg16/97g29/7g12/7g39/efffffff6g15/77fffffeff",
  "ffeg23/7ffffff7efffff7ff77ffbffbg22/77ffbff7fffffeeg17/7g12/bbffbfbbfffffff77ffbf7ff6g",
  "12/df46fbdg28/6fffeg11/5g20/dffdffbffffffff7ffff7g114/eg10/e6g16/edcffffeffffffd7g15/7",
  "fffff6g23/7g22/dg29/dg12/eeg10/dfffffcg53/5ffffff7g15/eeffffffdfff6g18/ceg16/d7fffff7g",
  "133/9g25/5fff9fffdg23/6fdg15/7fffffffdfffffdf7g11/d5ffbfc1g14/afeaffffeffffff7ffffeeg1",
  "8/7fdffag11/dg11/7fffffff"]

/-- Packed bitset 49 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask49 : Nat := sunMask% [
  "7fffff7dg10/7g54/dg34/7ffdfff5f7fff5f7g19/dfffdffffffff7g20/7g20/77g11/7f7g125/dfffffd",
  "fdg11/dg51/dg35/6ff7ffff7g15/efefffff7fffef6g15/7g17/7ff7g14/7f7ffffff7ff7fff7f7fff7g6",
  "5/7g29/5fffffdfffffffdg53/dfffffffffdfdg11/7fffdg17/5feg21/dfeg45/7g11/7g25/7ff7dg17/d",
  "g10/7ff6g21/cg57/5g17/dfffffffff6g17/7fffffeg69/dg15/6g17/eg17/dg17/7effeg49/eg17/eg36",
  "/7fffff7ff7fffdf4fffdfdg26/7g20/7g15/df7g11/7fffff7g125/eg101/dg29/dfdg11/eg54/6ffff77",
  "g16/7g23/7fff7g19/efffdg13/5fffff7g133/5g23/dfffdffffff7g24/dg15/d77fffffdfffff5g11/df",
  "dfffffcg15/efffffffeg11/eg21/dfcg32/"]

/-- Packed bitset 50 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask50 : Nat := sunMask% [
  "ffffff7dffdfffffff7g54/dg29/7g10/7dffdffdg20/dfffffdfffffff7fff7f7g15/5g19/7g12/dg131/",
  "7g35/7g34/77fffff7g28/7g35/7g35/7g30/7fffff7g65/7g29/5ff7fffffdg68/7g14/7ffdg38/dffdff",
  "dg11/7g13/efff5g20/7ff7ff7g28/7dg17/dg10/7g99/dg104/dg28/eg162/dfffffcg230/dfffffdg29/",
  "7g23/7fffffff7g45/dg29/dg43/7fff5fffffdg13/efffffefffffffff7g19/efffdg158/5g34/7fffff7",
  "7g17/dg16/7ffffffdfffff5g11/5ff5fffffdg29/7ffffffff7g44/7fffffff"]

/-- Packed bitset 51 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask51 : Nat := sunMask% [
  "7fffff75fffd37ffff3ffffdfffffffdfffdfffffdf7fffdfffff7g17/7fdg10/bdfff737fffffdffffb7f",
  "fff7ffdfff5f5fff5f7g17/dfdfff5ff7g26/7fffdfdg27/7f7g122/bffdffbffdfdfffffffffdffffffff",
  "fbg40/bbg34/23f6ff3ffff7g15/6feffffff6ffef7g11/7fff7g14/bbffff3g12/7f7f67fffff7ff7ff33",
  "f7g27/bg40/bbg10/77fffff3f7fffffffff5f5fff1fffffffdfffffffffafefffffcfff1g25/efffffcff",
  "fffffff9f5g11/7fffdg17/1f6ff7ffdg17/6g11/7g17/6fffdfdffffffffa3f7ff3fffff66ffffeff7fff",
  "fffff7fffff79f5ff7g12/efffffff7ffffffff7ff6g17/efffcg17/bffff7eg33/7g27/7g13/7fff7g35/",
  "7f7g13/7g17/dg10/7fffff7g47/6g11/effdfffdfdfdg19/9fdfdfffdfff9ffffeffffeg30/abffffbg11",
  "/a9ffff6fffff7ff5ff3df4g23/cffffffff6g20/7fffdfdffffffffb9f7fffbffff6cffffeff7ffffffff",
  "fdfdfdffffff3ffffdg18/75fff5g17/7fffffffdfdg26/b9g19/effbffff7fffffffffefcfffffc7ffff5",
  "7ffef6g11/7fffeg19/77g16/6fffffffffdg21/bfffcfffdfdfffffffffefeg37/bg39/7g15/efefffffd",
  "fff6f7g17/efffcg13/7fffff7ffffffeff7g122/39f5g17/efffff4fcf9fff57ffff7g15/6f6fdfdfffff",
  "fffeff5f63bffffedfefff9f7ff6fffff7ffdff2ffcg15/afefffffeff7ffff7effeg17/ef7fdfcfffffff",
  "feffff7ffffff6ffeffedfff7"]

/-- Packed bitset 52 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask52 : Nat := sunMask% [
  "7fffff7fffff3fffff3g28/dg23/7g18/bg11/bffffffffdg29/dfdfff5g29/7g35/7g122/bffdg17/dg87",
  "/bf6ff7g29/6ffeg17/7g35/7ff7fffff7fffff3bf7g89/7g11/5g29/dg29/eg51/bfffffffdg47/eg44/7",
  "fffff7bffff7g20/7g51/bg39/7g41/7g90/7g59/effdg29/dfdfffdfffbfffffffffeg36/bg11/bbg16/3",
  "ff4g32/6g20/7g21/bg139/eg19/dffffff7ffffd7g68/dg21/bfffdfffdg13/eg37/bg39/7g23/dfff7g1",
  "9/eg17/7fffff7g133/bg25/5fffbfff5g21/6f6g17/7g15/7g11/dfffffcg15/bg19/eg17/eg19/7g18/"]

/-- Packed bitset 53 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask53 : Nat := sunMask% [
  "7fffff7fffffbfffff7g71/3g11/bffffffffdg35/7g29/7g35/7g122/bffdg27/bg79/eff7g29/7g20/7g",
  "35/7ffffffff7g36/bg59/bf7g123/bfffffffdg47/eg14/eg29/7ffffffbffff7g20/7g91/7g126/7ffff",
  "f7g62/dfffffffdg31/bg73/dfffffcg32/6g20/7g26/eg29/7ffffdg18/7g59/bbg19/efffffff7g17/e7",
  "ffff5g41/77g16/efffffffffdg81/bg39/7g17/efffffdfff7g19/eg17/7fffff7ffffffeg126/bfdg23/",
  "7fefbfff5g21/7g19/efbfffffffefffbf7g11/dfffffcg35/eg17/eg19/7fffffffffefffffff7"]

/-- Packed bitset 54 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask54 : Nat := sunMask% [
  "7fffff7g11/7g71/7g17/7g68/7g35/7g230/bbfeff7ffff7g24/7ffff7g15/7g33/7f7f6ffffff7ff7g74",
  "/bg18/3g73/eg51/bg55/eg14/bg29/7ffffffbg34/7ff7g79/7g27/7g53/7f7g42/7fffff7g112/eg60/7",
  "ffffffffeg53/7g161/efffffff7g18/7ffff7fffff6g53/6g91/bg39/7g27/7g19/eg30/eg126/bg39/7g",
  "15/7g21/bg11/bf7g110/"]

/-- Packed bitset 55 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask55 : Nat := sunMask% [
  "7fffff75fffff7ffff7g12/dg11/7g29/dg16/77fffffdg10/7ffdfff5fdfff5f7g17/dfdg33/7fffdfdg2",
  "7/7f7g230/77f6ff7ffff7g29/7g15/7g20/7g12/7f7f67fffff7ff7ff77f7g80/77fffff7g17/5fffffff",
  "dg47/efffffcg23/7fffdg17/5f6g35/7g17/6g15/7f7ffffffff77g16/7fffff7ff7ff7g29/7ff6g17/ef",
  "ffcg22/7g34/7g27/7g17/7g86/7g47/7g11/effffffdfdg21/dfdfdg17/eg48/efffff6fffff7ff5ff7df",
  "4g32/7g20/7g15/df7ffffffff7fffffeg128/eg26/7g26/eg37/efffffffffdg25/dg15/efeg77/7g27/6",
  "g19/efffcg13/7g12/eg125/7dg39/7g15/7fffdfdg11/dff7ffffffdfffffdf7ffffffff7ffdff7ffcg26",
  "/7ffffffffeg17/efffdfcg20/7g11/"]

/-- Packed bitset 56 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask56 : Nat := sunMask% [
  "ffffff395f9ff04f8f286f8fa04fff206f8fefdfcf20ffbf30cfcf27efaff5ffdf66efefe04fff715f9f66",
  "6fefbddffff27fef355fffeeffff193f9ff82f3fc82f1f2a2f3f882f5f88bf9fffffff1c2fdf2b2f3fffff",
  "ff8f2f1f4a2f1ff93fff2aaf3f5f3f9fffffff7dffff7f7fff39ff3ff8ff0f2a2f2fa80faf284f0fa89fff",
  "284f3f3a0fff2f2f2f6cef4fa88f8ffffffff9ff9f2aaf6f3d1f3ff81fcfbf1ffff77fff99bfdff03f4f00",
  "2f4f002f4f446f4fc8bfdf002f7f302f4f232f6f646f4f04af5f40ff4f757f5fa2ffff153f5ff03f4f353f",
  "ffff7fff191fffff9fff191fff1f9fff191fff9f9fff3f3fffffffff3b3fffdfffff391fff59g10/3bbfff",
  "5d5ffff91fff3f7fff67g11/1af0f00bf2f00af0f40af0f88bf8fffffff10af4f33bf3f55ff5f44efff40a",
  "f2fb9bf9f22efaf15bf1ff0bfffffffffeeffff911f1fff4f4f0f0f2f262f2f0f0f0f889fcfacffbffffff",
  "f232f2f446f4f000f0fffffff311f9f622faf1d1f1fff5f4ff73fff77g12/0f0fffffff8b0f0f4f4f4f8d9",
  "f9f010f3f111f5fabafaf476f4f050f0fc98fff755f5fffffff155f1ff13fffbd9fffe67g10/00fff000ff",
  "f888fff0f0fffcddfffaaafff102fffffffffeeefff000fffeaafff311fff222fff171ffff01fffffffff7",
  "77fff555f5fffffff1f1f1f151f1f151f1f9d9f9f9f9fbf151fff373f3f557f5f153f5fdd9f9f351f1ffff",
  "fff151f1ffd9fdf351fff7f7ffff31f5ff00f4ff10f4f404f6f408f4fc89fcf444f7fd80f4f6b2f6fedefc",
  "f402f4f520f4ff11f5f622f6ff59f5ff01f5f771fff677fff33bf3g13/336f2f332f2fabbfafa32f7fbfaf",
  "ef676fefffffff272f2f636f2f333f3f232f2ffffffff33f6f773fffffffff373f7ff00f6f100f4fd54f4f",
  "988fcfffffffff0f7f10ff4ffffffff57f5f300f4f500f4ff13f5f322f6f151ffff81f4f771fffeeffff99",
  "9fdffc9fcf88ffcfccdfdf889fcfa8dfcfcfdffff8ffcfabbfefccffcf8fbfcfd89fcff99fffeabfefdddf",
  "fffabfefbd9fff667fff555f5ff44f4f6f6f6ff44f4f4c4f4ffcdfcf454f7f555f5fe77f6fc56f5f66ff6f",
  "44ff4f775f7f667feff7df5ff45f4f75dfffffffffdfdffff64f4f577f5f4f4f4f666f6fcedfcf464f7f56",
  "4f4f676f6f576f4feecfcf464fdf775f5fffffff575fdff65f4ffffffffe7ffff91f5ff80f4ffffffff80f",
  "6ff80f4ffabfeffc0f7ff80f4fff6feffe6ffff80f4ff90f4ffb1f5ffa2f7ffd1ffff81fcfff1fffefffff",
  "35ff5ff4ff0f06ff0ff5ff1f0fff0ffeff8f45ff3f34ffff27ffff66ff6f24ffff55ff1ff7ffff27ff2f15",
  "ff1ff5ff4f7ffffff6ffff1fff1ff1ff1fffffff80ff0f40ff0ff8ff8f88ffbf50ff4f23g10/80ff0fc8ff",
  "9f39ff9ff6ff6f1fff3ff0ff4f75g10/311f1ff00f0f888f8f119f1f100f4ff89f8f444f7f988fff232f6f",
  "446f5f008f0fffffff311f5f276f3f155f1fffff4fffffff"]

/-- Packed bitset 57 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask57 : Nat := sunMask% [
  "ffffff315f9ff04f8f206f8f204fff206f8fefdfcf20ffbf30cfcf27efaff5ffdf66efef604fff715f9f66",
  "6fefbddffff27fef355fffeeffff193f9ff82f3f482f1f2a2f3f082f5f88bf9fffffff1c2fdf2b2f3fffff",
  "ff0f2f1f4a2f1ff93fff2aaf3f5f3f9fffffff7dffff7f7fff39ff3ff8ff0f2a2f2f280faf284f0fa89fff",
  "284f3f3a0fff2f2f2f6cef4fa88f8ffffffff9ff9f2aaf6f3d1f3ff81fcf3f1ffff77fff99bfdff03f4f00",
  "2f4f002f4f446f4fc8bfdf002f7f302f4f232f6f646f4f04af5f40ff4f757f5f22ffff153f5ff03f4f353f",
  "ff7f7fff191fffff9fff191fff1f9fff191fff9f9fff3f3fffffffff3b3fffdfffff391fff59g10/3bbfff",
  "5d5ffff91fff3f7fff67g11/1af0f00bf2f00af0f40af0f88bf8fffffff10af4f33bf3f55ff5f44efff40a",
  "f2fb9bf9f22efaf15bf1ff0bfffffffffeeffff111f1fff4f4f0f0f2f262f2f0f0f0f889fcfacffbffffff",
  "f232f2f446f4f000f0fffffff311f9f622faf151f1fff5f4ff73fff77g12/0f0fffffff030f0f4f4f4f8d9",
  "f9f010f3f111f5fabafaf476f4f050f0fc98fff755f5fffffff155f1ff13fffbd9fff667g10/00fff000ff",
  "f888fff0f0fffcddfffaaafff102fffffffffeeefff000fffeaafff311fff222fff171ffff01fffffffff7",
  "77fff555f5fffffff1f1f1f151f1f151f1f9d9f9f9f9fbf151fff373f3f557f5f153f5fdd9f9f351f1ffff",
  "fff151f1ffd9fdf351fff7f7ffff31f5ff00f4ff10f4f404f6f408f4fc89fcf444f7f500f4f632f6fedefc",
  "f402f4f520f4f711f5f622f6ff59f5ff01f5f771fff677fff33bf3g13/336f2f332f2fabbfaf232f7fbfaf",
  "ef676fefffffff272f2f636f2f333f3f232f2ffffffff33f6f773fffffffff373f7ff00f6f100f4f554f4f",
  "988fcfffffffff0f7f10ff4ffffffff57f5f300f4f500f4ff13f5f322f6f151ffff81f4f771fffeeffff99",
  "9fdffc9fcf88ffcfccdfdf889fcfa8dfcfcfdffff8ffcfabbfefccffcf8fbfcfd89fcff99fffeabfefdddf",
  "fffabfefbd9fff667fff555f5ff44f4f6f6f6ff44f4f444f4ffcdfcf454f7f555f5f677f6f456f5f66ff6f",
  "44ff4f775f7f667feff7df5ff45f4f75dfffffffffdfdffff64f4f577f5f4f4f4f666f6fcedfcf464f7f56",
  "4f4f676f6f576f4feecfcf464fdf775f5fffffff575fdff65f4ffffffffe7ffff91f5ff80f4ffffffff80f",
  "6ff80f4ffabfeffc0f7ff80f4fff6feffe6ffff80f4ff90f4ffb1f5ffa2f7ffd1ffff81fcfff1fff6fffff",
  "35ff5ff4ff0f06ff0ff5ff1f0fff0ffeff8f45ff3f34ffff27ffff66ff6f24ffff55ff1f77ffff27ff2f15",
  "ff1ff5ff4f7ffffff6ffff1fff1ff1ff1fffffff00ff0f40ff0ff8ff8f88ffbf50ff4f23g10/00ff0fc8ff",
  "9f31ff9ff6ff6f1fff3ff0ff4f75g10/311f1ff00f0f888f8f119f1f100f4ff89f8f444f7f988fff232f6f",
  "446f5f008f0fffffff311f5f276f3f155f1fffff4fffffff"]

/-- Packed bitset 58 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask58 : Nat := sunMask% [
  "ffffffb95f9fffffffbf7fbfa04g16/9fffff0cfcffffffffdffdfffefefe04ffff77fffe6ffeffddffff2",
  "ffefff5fffffffff9f3fbffb3f3ffbffffbb3f7fdb3f5ffdffdffffffffd7fdffb3fffffffff9f3fffdb3g",
  "28/dg17/8ff4ffaefefb8bfeffbff4fbfbffff97fffffffffbf6feffcef4fffafcg13/baff6ffffffff97f",
  "efff3g16/47f4fffffffcfff6fc6ff6fcdffffd57f7ff76f4ff7ffffef6f4fcfef5ff4fffff77f7ff6ffff",
  "fdffffffffeg13/bb3g15/bfbffffb3g11/3g11/7fffffffffbf3ffffbg10/bfffffff7ffffbffffbg23/b",
  "bffbf9bbfffcaaf1fffbf9fffffffdfef4fbbbfbfdfffdfffffffceafffbbffbfafffaf9fbfdg19/971f9f",
  "ff7f5fbf7fbfb77f7fdf3f1f9fdfdg21/7f7f9f1fffffffffb7ffbff7ffbfffffffff5f7ff73g19/0fffff",
  "ff8fffefcfff4f8dffdff5ffffd5ff5fbfffafffffffafff2ffffffff7ff7fffffff95ffbff5ffffbg19/e",
  "fffefffffedcfffef4fffefdfffffeffff76fffffffffefefffef4fffeffffff77fffe7fffff7g34/bfffb",
  "f95ffffd7ff1f9dffdfdffffff5ffffffffbfffffffdg11/bfffbfffffff95ff9ffdffffbdg11/33f5ff12",
  "f5ff36ffff3ff7ff7af7ffbbffff56fffffbf5fff6ffffdffdfff2f5ff32fffff3f7ff7ffffffbffff13ff",
  "ff7g10/b7bf3g13/b37f7g13/ebafffffffefffefefffffffaf2f3fff6fffbf3f3fa3ff2g14/73ffffffff",
  "fbg11/bbffffdfffffdfffdg31/bfffdfdbfffffbffffbbffff9g27/dffebfeffafffffdffffff9fcg21/b",
  "feffeffffffbffff99ffffbbffffafffffddffffabfeffd9g10/ddffff4efffff6ffffcdfffff5ffffdfff",
  "ff7fffff5fffff77ffffd6g10/cfffff77ffff7fffff7dffff4ffffffdfffffffffdffffff6ff6ff77fffe",
  "f6f6ff77f7g25/df7f7fffffffe76g22/77f6g14/d9f5ffcff4ffffffff80f6ffa0ffffbffffff8f7ff83f",
  "ffffefeffe6fffff1ffff91ffffbbffffaff7ffd1ffff8ffffff9g10/5ff5ff4ff4ff6ffeff7ff7fffffcf",
  "fffffff5ff7ff6g11/eff6ffffffff5g14/aff5ff9ff5ff7g20/1ff1fffffff8bffffcaff0ff9ffffc8fff",
  "fd4ff4fb3g10/8fff1fd9ffffffffbfffffff9fffbff1ff6ffdg11/b9f9ffeffdffeffffffff7ffafffffb",
  "9f9ff6df7g14/e7f5fffbf1ffffffff33f7ff7ff3ff7dfdg13/"]

/-- Packed bitset 59 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask59 : Nat := sunMask% [
  "fffffffd5fdfffffffff7ffff8cg16/dffffffffdffffffffdffffffeffff44ffff7fffff6fffffdfffff7",
  "g137/eeg13/dffffffffdg12/effffcff7fffeg16/eff7ffffffffd7g22/6g10/efffefe7ffefeffffff5f",
  "fffff7f5fffffffef7f4fefeffffdfffff7ff7ff6g28/bf3g15/bfbffffb3g33/bf3ffffbg10/bfffffff7",
  "g34/bffffbbbffffbaf9fffff9fffffffffef6fbbbfbg13/eeafffbbffbfbfffafbfbfdg20/73fbfff7g10",
  "/77f7fff3fbg27/7f7fff3g10/7ffbff7g12/7g33/efffefefffeffffffff5ffffffff7fffffeg11/6ffff",
  "ffff7ff7ffffffff5g30/efffefffffedcfffef6fffefdfffffefffff6g11/efffefefffeg11/e7fffff7g",
  "131/7fffff7fffff7g53/7g11/7g11/7g16/b7bf7g13/b77f7g13/efeg11/efefffffffaf2fffff6fffbff",
  "f3g31/bg11/bbg14/dg31/bfffdffbfffffbfffffbffffbg30/ebffffeg12/bg28/effffffbfffffbffffb",
  "fffffag156/6f6ff7g30/7f7fffffffff6g151/5g17/7g59/ag32/bg10/affffffbffaffbffffecg22/aff",
  "f3g19/bfffbff5ff7g15/dffffefffffeffffffff7ffbfffffbffdff6g17/e7f5fffff5ffffffffbff7fff",
  "ff7ff7dfdg13/"]

/-- Packed bitset 60 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask60 : Nat := sunMask% [
  "fffffff9ff9g32/9fffff4g23/4fffff7g11/dfffff6g16/bfffbffbff3fffffffbfff7fffff5fffffdfff",
  "fffffdffdffbg10/bffffffbg50/5g17/7fbg17/bfffffffff5g23/7g32/7ff6fffffffefffefe7ffffeff",
  "ffffdffffffff4ff7ffffefff4fefff5ffdfffff7ff7g31/bg17/bg41/bffffffbg10/bg42/bffffbfffff",
  "ffff7g38/effffbbffbfbfffbfbg24/7ff9fffff5g11/7fffff3fffffdg23/7g14/7ffbff7ffbg11/7ff7g",
  "20/7fffffffefffefefff6feffffffdfffff5ff7fffffeg11/6ffffffff7ff7ffffffff5g65/7g29/7ffff",
  "f7fffff7g34/bfffffbfffffffff1fbfffdg17/bg19/bfffbg32/7fffff7fffff7g11/7g41/7g11/7g11/7",
  "fffff7g10/b7ff3g13/bfff7g13/ebffffffffefffffefffffffag11/bfffbg20/7g10/bg11/bg47/bfffd",
  "ffbfffffbg10/bg27/dfffffeffeg14/dg23/effeg11/9fffffbg11/dfffffeffeg14/dfffff5g35/5ffff",
  "f7fffffdg11/dfffff7fffff7fffff7fffff4g23/7ff6ff7ffffffff6ff7ff7g29/7ffffffff7g26/6g14/",
  "dff5ffdff5g14/bfffffbg11/9g11/eg11/9fffffbffffffff7ffdfffffcg17/5ff7ff7ff6ff6ffffffff7",
  "g14/dg17/eff6ffffffff5g14/bff7ffbffdg23/9ff7fffffffaffffffbff2ffbffffe8g10/b3g10/afff3",
  "ff9g16/bfffbff5ff6ffdg14/dfffffdffeffffffff7ffbfffffbffdffeg17/eff5fffff1ffffffffbff7f",
  "ffff3g19/"]

/-- Packed bitset 61 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask61 : Nat := sunMask% [
  "ffffff3dff9ff1ffcf3bff9fffffff2affaffffffff8ffbff8g16/7fffefe0ffff75ffff7fffffbffffff7",
  "ffff35g10/3fff9ff9ff3g13/bfff5fbfffdfffffff7dffdf3bg10/bfff1f7bg10/3bff3f7g11/7dg14/7f",
  "ffff4f6g15/6fag11/7fffff2fffeg11/dg13/7fff7f3fff7g14/7g11/7fffff2g10/6effffefffff6afff",
  "ffaffff23g10/2fffff62ffff7fffffbbffff37g10/3g11/3bg10/3bg10/3fffffbfffff7g11/3g11/3fff",
  "fffbg10/3bffff7g11/7fffff7g12/bffbffbff3fffffff6fffffabg16/bbffbg14/bg10/3bffbfbfff7g1",
  "3/eefffff3ff3fffff4f6fff2fffffff6fff2febffcfeeg22/6g11/73ff9f73ffbg11/7ff7ffff77g14/2g",
  "13/7fff4fadffdf61ffbf7bff5fabffafffffff2fff0fffffff75ff5fffffff37ff7ff5ffffbg18/7ffff7",
  "7g10/7ffffffdg10/7g29/75g10/77fffff7g28/3fff1fffffff3fff1fbfffdfffffbf7fffff3fffbfffff",
  "ff7fff7fffffffbfff9fffffff3fff7g13/7ffffff7ff7ffdfffff5ff6fffffff6fff6fffffefe4fffffff",
  "f6f6fffefffffffefff6f7fffffffff7ff7ff7ffffffff7ff7f77ffff6fffff33ff3g20/bff7fbfffefe3f",
  "f7fffffef67ffefffffff2ffffff3ffff33ffff33ff3g13/77g10/bffffffbffefbeffcg26/affcg13/bff",
  "feffafffffbg10/bg125/76ffff7dff5ff5ff4fffff6fffffff7cff4ffdffcf75ff7f7dff5g13/7fff6f7f",
  "ffff77ffff77fffff7ff7ffdffff75g17/7ff6ff7g14/6fffffdg11/5g17/dg20/7fffff7ff7ffffffffef",
  "ffffdff5ff9ff5g14/8ff7ffbffffffff7ffcff5g17/5ff9fffffbffdfffff7ffffffffdg10/efffff3fff",
  "7ff7ff6f66ff7fffffff2fff2fffffef7fffff7dffffa7g16/75fffff7ffffbfffbf37fffffdg16/3fff3f",
  "f1ff7g13/68ffaff9ffefe8ffbf78ff6f63g10/afff3fe8g11/7ff7f3fff7ffdfffff5g11/1ff1ff9ff1ff",
  "cffcffffffffaff6ff9ffeff4ff7ffffffff7g14/2ffffffff3ff5ff7ff3g11/7fffffff"]

/-- Packed bitset 62 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask62 : Nat := sunMask% [
  "ffffffbdff9ff3ffffbg11/eg12/9fffffcg22/e4fffff7g23/5g10/bfffbffbff3g17/5fbg12/dffdffbg",
  "10/bffffffbg10/bbffbg14/dg20/5g17/7fbg17/bg33/7g32/7fffff6g10/efffffeg18/7g10/eg24/7g2",
  "2/bg47/bg11/bffffffbg10/bg42/bffbfffffffeffffffbg16/bbffbg25/bfffbfbg24/7ff3fffff5ffff",
  "fbg11/3g44/7ffbff7ffbg11/7ff7g20/7g17/6feffffffdffffffff7fffffeg11/6ffffffff7ff7ffffff",
  "ff7fffff5g23/7g65/7g46/bfffbg11/1fbg17/bfffbg19/bfffbg32/7ff7g11/eg11/6ffffffffdffffff",
  "ff6g17/6g11/7g14/7ff7ff7g10/b3ff3g32/bffffffffefffffefffffffag11/bg24/7g10/bg11/bg47/b",
  "ffffffbfffffbg10/bg132/dff5ff5ff6fffffeg11/5g11/7ffdff5g17/7ffffffff7fffff7fffff7fffff",
  "dfffffdg17/7ff6ff7g14/7g35/dg26/7ff7g14/dff5ff9ff5g14/bfffffbffffffff7ffdg23/9fffffbff",
  "ffffff7g29/7ff7ff6ffeg14/eg20/7g17/5g14/bff7fffffdg23/1ff7g14/bffaffbffffe8fffffcff6ff",
  "3g10/afff3ff9g16/bffffffdfffffdg11/bff9ffbff9ffeg11/bfffffbfffffeff7ffffffff7g14/3ffff",
  "ffff3ff7ff7ff3g19/"]

/-- Packed bitset 63 in the quad geo1r09neg y certificate. -/
noncomputable def certificateQuadGeo1R09NegYMask63 : Nat := sunMask% [
  "ffffff3dffdff3ffff3fffdfffffff7bffbffffffff9g29/5g29/7g10/3fff9ffbff3g17/5fbg11/7fffff",
  "3bg10/bffffffbg10/bbffbg14/dg20/5f6g15/7g13/7fffff6g33/7f7fff7g14/7g11/7g16/7g24/7g16/",
  "7g17/77g22/bg11/bbg16/bg17/bg11/bg17/bbg22/7g12/bfffffbff3fffffff6ffffffbg16/bbffbg14/",
  "bg10/bbffbfbfff7g20/3ff3fffff5fffff3g11/3ffbg47/3ffbg11/7fffffff77g14/7g13/7fff4feffff",
  "ffdffff7fff7g17/5g19/77ff7ff5g23/7ffff77g10/7g99/1g11/3fbg17/bfffbg49/7g18/dffefffffff",
  "7fff7ffffffffdffffffff6g13/eg33/7g13/33ff3g20/bff7ffffffffbff7fffffefefffefffffffag36/",
  "7g10/bfffffffffefbeffdg26/effeg13/bffffffbg16/bg138/5ff4fffff6fffffff7fff5g13/7fff7g17",
  "/7g14/7fffff7ff7ffffffff5g17/7ff6ff7g14/7g35/dg20/7fffff7ff7ffffffffeffffffff5ffdff5g1",
  "4/eff7g11/7fffff7g20/dg14/7g25/3fff7ff7ff6feeg10/6fff6g13/7fffffa7g16/75g10/bfffff37ff",
  "fffdg23/1ff7g17/effbfffff9ffff7fff7f73g14/7ff9g14/7f3ffffffdfffff5g11/bff9ffbff1ffcffd",
  "ffffffffaff7ffbffffffff7ffffffff7g32/bg19/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R09NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R09NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R09NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R09NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R09NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R09NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R09NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R09NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R09NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R09NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R09NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R09NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R09NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R09NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R09NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R09NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R09NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R09NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R09NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R09NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R09NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R09NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R09NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo1R09NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo1R09NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo1R09NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo1R09NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo1R09NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo1R09NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo1R09NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo1R09NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo1R09NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo1R09NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo1R09NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo1R09NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo1R09NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo1R09NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo1R09NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo1R09NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo1R09NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo1R09NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo1R09NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo1R09NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo1R09NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo1R09NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo1R09NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo1R09NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo1R09NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo1R09NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo1R09NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo1R09NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo1R09NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo1R09NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo1R09NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo1R09NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo1R09NegYMask55
private noncomputable def m54 : Nat := (sunMask% ["g2160/"])
private noncomputable def m55 : Nat := (sunMask% ["g2160/"])
private noncomputable def m56 : Nat := certificateQuadGeo1R09NegYMask56
private noncomputable def m56c0 : Nat := certificateQuadGeo1R09NegYMask57
private noncomputable def m57 : Nat := certificateQuadGeo1R09NegYMask58
private noncomputable def m58 : Nat := certificateQuadGeo1R09NegYMask59
private noncomputable def m59 : Nat := certificateQuadGeo1R09NegYMask60
private noncomputable def m60 : Nat := (sunMask% ["g2160/"])
private noncomputable def m61 : Nat := (sunMask% ["g2160/"])
private noncomputable def m62 : Nat := certificateQuadGeo1R09NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo1R09NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo1R09NegYMask63
private noncomputable def m65 : Nat := (sunMask% ["g2160/"])
private noncomputable def m66 : Nat := (sunMask% ["g2160/"])
private noncomputable def m67 : Nat := (sunMask% ["g2160/"])
private noncomputable def m68 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [50274, 25154, 97289, 49220, 178, 25172, 78109, 153171, 19408, 25477, 149, 49632, 76484, 380,
    31532, 5759, 141148, 141531, 17518, 81177, 71921, 154937, 17952, 55717, 153189, 71936, 5809,
    983, 34538, 26081, 101548, 19755, 150068, 25646, 87272, 46542, 72036, 67694, 76703, 150245,
    6999, 25892, 150037, 17378, 134857, 39066, 196635, 620, 97486, 120871, 39505, 139253, 161577,
    153769, 52816, 23620, 108975, 72170, 6965, 19951, 165626, 547, 200359, 159051, 34051, 39708,
    127902, 39016, 131062, 90476, 30756, 162249, 14004, 76619, 25800, 24177, 31956, 6546, 143623,
    97544, 207646, 127404, 55876, 137051, 130811, 134788, 71517, 171926, 90521, 21591, 55800,
    78159, 72095, 136012, 131083, 53125, 919, 21969, 150056, 96548, 56029, 95472, 33980, 38911,
    166029, 124220, 163063, 26353, 87015, 94769, 41037, 7757, 35203, 51341, 118867, 17669, 115637,
    18146, 164831, 59692, 167859, 33304, 20109, 87336, 92638, 63252, 2360, 105417, 47269, 111723,
    111569, 72521, 51579, 161735, 17781, 162926, 126964, 129569, 92146, 135285, 47313, 91629,
    40593, 125019, 101774, 178174, 105338, 7054, 81942, 80781, 18999, 77267, 51634, 187453, 81275,
    20211, 98677, 119178, 32771, 98176, 66057, 73178, 92601, 91643, 114059, 181347, 56383, 92420,
    154554, 134356, 90921, 102067, 7339, 96338, 86192, 72422, 26422, 41010, 53274, 68534, 171971,
    201366, 122234, 159504, 35993, 135708, 125871, 129828, 20395, 104010, 150879, 49907, 200829,
    171186, 68591, 54995, 98438, 155707, 193431, 3266, 82099, 23118, 86254, 73644, 171535, 15977,
    63327, 59652, 111654, 111684, 56576, 90644, 7679, 114838, 135804, 14709, 194023, 134374,
    105308, 135139, 200135, 147854, 159598, 115759, 53378, 47047, 1894, 121326, 57072, 147982,
    2567, 23020, 51729, 97016, 139399, 105692, 51753, 67268, 165387, 41776, 63519, 85131, 24672,
    112277, 63962, 173570, 153825, 2095, 8027, 125055, 15303, 2802, 175608, 71766, 8107, 79478,
    68083, 163161, 47537, 154405, 144526, 71034, 91386, 109134, 69031, 149588, 131570, 9378,
    26917, 15897, 64243, 85242, 139938, 114274, 150695, 27310, 67900, 98938, 154639, 103900,
    36271, 61568, 169081, 169094, 2272, 161795, 147837, 149116, 166672, 82146, 137467, 141977,
    105657, 120955, 41702, 95775, 67973, 51703, 7988, 69167, 27109, 27404, 2643, 57328, 30192,
    144745, 94870, 82551, 71397, 57395, 189734, 161219, 71022, 96372, 54988, 92758, 47962, 3247,
    115721, 103540, 51944, 14874, 155831, 60091, 105572, 111596, 98403, 73868, 26943, 67337, 9393,
    145087, 73605, 102516, 171964, 8302, 144491, 112171, 92707, 8476, 82255, 9088, 3057, 9149,
    15270, 99037, 41831, 30963, 2733, 96300, 64067, 159544, 197140, 40774, 30323, 56522, 153299,
    41991, 122318, 20435, 8961, 151025, 203525, 216252, 64513, 190724, 209749, 112379, 220991,
    120193, 69753, 172032, 172063, 71124, 135968, 143868, 52026, 151140, 42748, 42753, 71233,
    116352, 206317, 122336, 142302, 172223, 126391, 91847, 158601, 181687, 93439, 70019, 42907,
    70053, 211192, 129672, 172246, 16105, 205138, 57776, 169392, 153420, 168357, 95962, 24094,
    209246, 16175, 172300, 192552, 173634, 123270, 115279, 70157, 172313, 112538, 172341, 171285,
    201481, 106705, 112582, 212945, 151410, 222334, 201494, 204974, 151479, 151510, 190051,
    201531, 201545, 106987, 43525, 151605, 127542, 148541, 154778, 128316, 58038, 48481, 109607,
    60963, 4087, 201564, 196880, 172474, 144611, 169627, 172489, 142682, 80899]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [74363, 175040, 4587, 187808, 102813, 116982, 205646, 11059, 127631, 214622, 186896, 169727,
    151786, 172550, 88891, 172569, 58255, 165931, 172591, 16402, 172602, 169834, 175104, 172645,
    104970, 201600, 161349, 4759, 123605, 187842, 88951, 151885, 95058, 172656, 167303, 128984,
    207512, 163885, 162557, 58392, 112989, 190985, 130665, 207265, 182340, 44336, 129049, 152140,
    58554, 44504, 123682, 148823, 143989, 144893, 83933, 168746, 107574, 167434, 161414, 75284,
    30983, 120460, 138701, 32349, 11942, 172739, 196246, 164017, 172783, 172822, 77692, 122484,
    78620, 180050, 180104, 172873, 218856, 89272, 16563, 100325, 149341, 154112, 157967, 204035,
    78650, 165077, 185666, 172938, 124906, 107842, 159227, 173052, 16656, 209650, 12245, 173097,
    29080, 205928, 179435, 171811, 86680, 173129, 173141, 94569, 173183, 94580, 173210, 152432,
    64992, 144640, 180824, 165120, 210135, 196283, 173248, 149095, 111115, 139783, 114556, 45241,
    167598, 206878, 190411, 133822, 199857, 124582, 198455, 119444, 152553, 59211, 113527, 168903,
    12776, 147564, 45381, 133870, 160924, 162387, 167772, 65409, 220861, 147591, 183675, 78713,
    143469, 147600, 38473, 119142, 104471, 12905, 84687, 129847, 89756, 170453, 173353, 188034,
    52797, 171482, 173372, 77781, 70546, 173386, 45613, 148599, 45623, 32413, 29500, 223263,
    118946, 191684, 126790, 13140, 103622, 152938, 183297, 197671, 59368, 29553, 220936, 175496,
    198519, 124122, 108640, 173487, 45796, 89922, 89937, 38628, 168971, 122621, 171855, 215444,
    203304, 125285, 143607, 153552]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [43, 161525, 13565, 19373, 17147, 13593, 110619, 19567, 29830, 25428, 46137, 46118, 46216,
    118845, 33726, 134168, 225, 126, 136072, 94638, 81760, 19536, 76475, 38754, 103369, 17205,
    17412, 111237, 159356, 23746, 52503, 78268, 183774, 31670, 22315, 17340, 13623, 186151,
    144175, 50894, 67610, 65998, 18728, 113728, 155365, 602, 108859, 21930, 25702, 144141, 121722,
    127904, 51120, 1217, 14157, 188877, 19777, 149295, 194036, 61154, 18865, 31933, 1192, 147789,
    72315, 118983, 105190, 111528, 633, 63103, 18850, 71562, 38919, 23928, 22461, 110198, 87190,
    60468, 38817, 101522, 130833, 1067, 6816, 970, 1574, 195417, 53214, 97422, 191062, 55505,
    62888, 174415, 141060, 150189, 62411, 70918, 31780, 936, 96851, 5990, 38987, 15527, 54072,
    71387, 403, 55843, 15032, 119732, 96639, 126841, 49273, 17398, 105212, 31723, 17462, 153260,
    46751, 60550, 97444, 135960, 14549, 87322, 187416, 14581, 47259, 166551, 167997, 114818,
    178305, 125091, 140038, 54652, 81815, 134407, 840, 76874, 62900, 33592, 147821, 110188, 72063,
    111916, 47728, 178180, 47283, 47296, 145972, 135766, 85874, 62117, 125847, 59917, 80318,
    98046, 32878, 27361, 1539, 103394, 215551, 67028, 72571, 77044, 56684, 7457, 122743, 56299,
    68857, 155486, 52851, 115941, 60024, 143769, 1939, 66367, 36035, 81538, 102230, 73375, 26814,
    57183, 150639, 92728, 67315, 150834, 30339, 120977, 158305, 22516, 126109, 69044, 35621,
    30440, 46303, 62417, 19742, 145340, 60486, 23567, 76571, 30791, 95306, 39935, 137121, 56573,
    128436, 102023, 154316, 131300, 141741, 155560, 155506, 95691, 122835, 76814, 56617, 86054,
    127757, 90942, 131374, 78332, 162897, 66266, 72623, 134767, 63051, 141544, 24479, 95545,
    67921, 161855, 150540, 9031, 82169, 159461, 119810, 186691, 162078, 109253, 145027, 35967,
    2517, 181371, 174853, 3073, 66334, 59794, 119885, 25336, 187427, 165400, 166578, 112268, 9202,
    96285, 115828, 161196, 54926, 175582, 150787, 101832, 30264, 20381, 36199, 71414, 131462,
    121274, 15321, 51446, 9299, 41430, 68118, 15939, 49968, 2948, 67472, 186164, 191263, 145200,
    22230, 220308, 173996, 174470, 197268, 136517, 3535, 206535, 161957, 151215, 16137, 205162,
    10321, 19227, 10375, 173935, 67361, 91916, 146567, 174223, 191504, 216481, 36893, 106971,
    169542, 203559, 151616, 198305, 160198, 160218, 160297, 43828, 158864, 11360, 88971, 11472,
    170789, 83805, 157908, 205032, 107516, 161653, 174038, 80083, 193817, 160675, 105061, 44685,
    194974, 110446, 193174, 180875, 121482, 152527, 179127, 154523, 161456, 183195, 220356,
    211153, 203276, 203642, 124055, 62657, 153672, 152630, 66860, 193960, 174602, 121689, 38520,
    192958, 12940, 118673, 120724, 139131, 197617, 29471, 220402, 221719, 208209, 152863, 129444]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [17112, 30717, 25492, 23729, 351, 62530, 88, 54199, 153733, 71991, 17229, 50907, 136957, 19501,
    38857, 17447, 6413, 130724, 19442, 18830, 575, 121744, 5894, 34472, 62951, 49473, 14958,
    185970, 14534, 197015, 46053, 71978, 62916, 34594, 148463, 51005, 94690, 766, 30944, 137474,
    60073, 18198, 110150, 24347, 46720, 62628, 6052, 31080, 59636, 34030, 104625, 86592, 137074,
    87305, 7545, 115564, 101709, 2392, 29957, 26161, 70879, 130565, 109221, 35413, 126053, 103996,
    119908, 121352, 41262, 54787, 162182, 54973, 98300, 97238, 121370, 64327, 159417, 64474,
    187669, 151532, 160067, 198612, 210084, 194779, 202453, 11785, 58529, 155312, 28787, 107558,
    37818, 75797, 194267, 183661, 52304, 210935, 179269]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [17112, 30717, 134233, 103674, 343, 13577, 209, 88, 153733, 153155, 134216, 62530, 136957,
    38857, 19442, 50907, 17447, 31046, 5894, 62986, 20490, 22028, 46720, 31792, 34472, 17434,
    134150, 86126, 185970, 155381, 6271, 766, 7089, 137474, 60073, 124788, 162182, 111896, 31080,
    25905, 34030, 104625, 87305, 7545, 29957, 76784, 26161, 26398, 34938, 70879, 40330, 9167,
    62030, 126053, 140817, 53574, 63707, 121370, 64327, 82839, 106225, 169275, 210573, 69927,
    151305, 160067, 160224, 44422, 155312, 107558, 37818, 187170, 75797, 152612, 38460, 31231,
    170479, 222552, 188062]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [17112, 30717, 50351, 92139, 103674, 23729, 54199, 88, 13577, 17229, 134216, 136957, 153155,
    31046, 575, 66038, 68778, 5894, 20490, 131106, 19501, 22028, 49473, 66073, 14958, 31792,
    72277, 71978, 59845, 61316, 49332, 185970, 39647, 766, 30944, 137474, 81318, 162182, 40799,
    111896, 33832, 39089, 24347, 31080, 49691, 34030, 6271, 94690, 731, 51152, 7545, 115564,
    26161, 56462, 17827, 124676, 7089, 40330, 168389, 82535, 1925, 19127, 121352, 53574, 124788,
    121370, 64327, 27640, 88016, 159903, 174618, 169275, 151305, 172378, 198612, 28787, 37818,
    100307, 187170, 183661, 31231, 170479, 188062]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [45987, 25492, 153733, 134216, 92139, 23729, 343, 54199, 17229, 136957, 6413, 66038, 19442,
    121744, 19501, 72277, 22028, 68778, 66073, 54804, 14958, 14534, 94690, 130724, 22435, 68692,
    34594, 14170, 62951, 51005, 30944, 60073, 42205, 102308, 40799, 111896, 110150, 33832, 39089,
    61316, 34496, 49473, 34656, 23595, 34472, 59636, 6271, 731, 115564, 101709, 70879, 137187,
    130565, 109221, 35413, 68024, 20327, 97238, 121370, 64327, 159417, 64474, 27640, 187669,
    151532, 118309, 204395, 198612, 123586, 194779, 202453, 28787, 194267, 210935, 194228, 49017,
    188062]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 30717, 32681, 17112, 13577, 50351, 110619, 136072, 46137, 17418, 19536, 29710, 126, 118845,
    134168, 18728, 52483, 135039, 97320, 209, 144171, 88, 33392, 18790, 134233, 103674, 81760,
    153155, 23746, 159356, 103369, 13632, 21930, 52503, 134150, 6029, 17434, 72215, 60510, 20490,
    155365, 30845, 113728, 56011, 188877, 24237, 183774, 39147, 34030, 1217, 31046, 5894, 62986,
    154947, 140083, 167900, 31933, 31080, 1192, 19632, 110188, 185970, 115478, 110198, 127904,
    65998, 126845, 14157, 5972, 35029, 46627, 19777, 72277, 150143, 150265, 38817, 96851, 38919,
    970, 25905, 55853, 141508, 766, 141060, 86126, 140038, 130833, 59845, 46720, 31723, 31792,
    19631, 71819, 111552, 150189, 1067, 155038, 633, 157449, 30791, 90076, 23938, 56299, 54652,
    6044, 70918, 39104, 51197, 62417, 153260, 54072, 72315, 191062, 96709, 63138, 47259, 166551,
    85874, 27361, 1539, 153264, 67028, 72571, 7778, 121649, 67051, 153918, 24576, 24479, 70801,
    115941, 9167, 64105, 30339, 126109, 35666, 61154, 80274, 62411, 24347, 147789, 29941, 22692,
    87322, 7178, 115539, 178180, 145002, 154316, 2419, 127757, 127823, 134428, 56462, 80318,
    98046, 121623, 78332, 19092, 135304, 66266, 17827, 77044, 56684, 169036, 40287, 63051, 26685,
    102198, 7089, 154380, 95545, 91676, 186691, 168389, 109276, 174853, 22785, 137474, 82535,
    153821, 154570, 81318, 79388, 115828, 136182, 63619, 67283, 109109, 41318, 2828, 92728, 81697,
    144500, 53574, 67315, 124788, 162182, 158305, 71050, 173603, 64327, 153391, 22396, 34691,
    81815, 34656, 46749, 56535, 87305, 95306, 111916, 1344, 135233, 56573, 131138, 122653, 66117,
    80289, 15060, 7611, 26161, 7620, 155578, 154686, 76814, 125847, 56617, 86054, 127001, 35816,
    26398, 178541, 26447, 162511, 171692, 21770, 40330, 125325, 92703, 9031, 128141, 63429, 70990,
    2517, 35413, 181371, 66334, 69171, 25336, 165421, 150778, 9212, 98707, 96285, 2680, 57149,
    150787, 115708, 140817, 71414, 131462, 109322, 22867, 105753, 63707, 192421, 119968, 49968,
    67472, 24799, 8950, 194176, 175788, 157628, 82839, 145200, 22230, 106225, 174458, 206535,
    161957, 193559, 151305, 19227, 157701, 138234, 106674, 61668, 211217, 216481, 182161, 151616,
    52144, 210712, 161342, 44422, 155312, 194053, 37818, 94375, 94388, 100307, 175232, 193817,
    160675, 154468, 105061, 44685, 136851, 187170, 91302, 125591, 110446, 117599, 5455, 170319,
    144367, 52725, 202640, 219559, 180875, 152511, 219164, 193935, 211018, 60834, 122142, 164341,
    185738, 201957, 59247, 152630, 186497, 183202, 192958, 31231, 170479, 139131, 220580, 220402,
    208209, 194086, 17028, 157388, 153092, 175435, 219748, 184417, 191869, 182964]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [13565, 13593, 161525, 19373, 19567, 225, 38857, 94634, 76475, 55711, 136957, 46118, 46216,
    21545, 87154, 6578, 62530, 111237, 50894, 29830, 32811, 155381, 31847, 79993, 17205, 25428,
    46245, 343, 38987, 34472, 67638, 134748, 71562, 76571, 97422, 174764, 174415, 78268, 18865,
    1574, 111528, 72364, 149295, 96639, 114818, 145027, 62030, 60073, 141255, 36035, 81538, 20425,
    110150, 95227, 113847, 33592, 60550, 97444, 47185, 128436, 131193, 102023, 76784, 92567,
    26572, 7457, 178319, 111790, 150540, 143769, 119885, 115802, 165400, 166578, 126053, 101832,
    121274, 41430, 183820, 111896, 98532, 183550, 220308, 69927, 55613, 91916, 174223, 28410,
    107916, 75797, 193174, 152527, 220356, 12940, 118673, 222552, 29471]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [33654, 5519, 33664, 19397, 38857, 18716, 46245, 134188, 60435, 13691, 134748, 306, 50894,
    49465, 62530, 21545, 46118, 21571, 39036, 6578, 153221, 31847, 6528, 113847, 38987, 206494,
    63081, 46216, 78268, 33810, 95227, 97690, 25598, 39089, 34227, 180226, 128436, 102156, 15129,
    141255, 36035, 68981, 20425, 134296, 6010, 1599, 60550, 62074, 62150, 77029, 26469, 178319,
    52855, 150540, 56811, 73280, 23826, 115789, 1925, 115802, 124256, 81538, 137244, 183550,
    172111, 180502, 119094, 75397, 107916, 75797, 104433, 84411, 213704, 161103, 84948]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [18677, 19397, 18716, 19559, 134188, 60435, 76475, 21545, 49463, 92139, 13691, 134748, 17205,
    5699, 39036, 129875, 6578, 113847, 97690, 55999, 95227, 66073, 403, 78268, 39089, 134344,
    72197, 206494, 39427, 119155, 131106, 134216, 22028, 49273, 134296, 34227, 72364, 31847,
    180226, 62150, 15129, 178319, 62030, 141255, 121901, 69007, 20425, 80687, 17398, 33592, 49711,
    134318, 135962, 150298, 62074, 92567, 26469, 52855, 53164, 3073, 67072, 115789, 143769, 1925,
    115802, 99126, 51848, 40799, 118242, 95869, 137244, 174015, 137943, 69927, 70045, 106656,
    180502, 167049, 75397, 104433, 157040, 118041, 139898, 84948]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [13565, 161521, 19567, 225, 94638, 76475, 50894, 49463, 92139, 46118, 38754, 17205, 67610,
    46216, 67638, 19682, 66073, 31847, 25428, 111237, 71918, 76522, 68778, 403, 6528, 15032,
    31670, 101522, 22028, 63103, 17398, 1574, 81652, 111528, 52534, 131106, 14549, 134216, 49273,
    18850, 39089, 18865, 60550, 71387, 55999, 119155, 149295, 51120, 7633, 62150, 114818, 113873,
    40799, 22516, 20425, 134748, 840, 33592, 153597, 49691, 97444, 125774, 47185, 47207, 128436,
    1697, 119732, 72623, 7457, 178305, 169055, 52855, 111790, 161855, 150540, 120070, 3073,
    115789, 60024, 143769, 119885, 166578, 126053, 19127, 101824, 30264, 99126, 30440, 111896,
    220308, 174015, 3535, 69927, 70045, 67361, 91916, 174223, 61684, 174038, 194974, 193174,
    121482, 183661, 38520, 29471, 221719, 152863]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [30717, 32681, 17112, 13577, 50351, 17418, 21904, 19507, 19532, 92139, 136072, 46137, 23729,
    30734, 103674, 81760, 76475, 19567, 225, 23746, 17205, 18728, 25525, 144171, 31670, 52503,
    97320, 13734, 134216, 183774, 70705, 33832, 13632, 46188, 153155, 134235, 101491, 21931,
    196802, 20490, 17626, 91266, 72215, 6214, 31046, 39456, 51005, 147789, 34047, 13998, 19682,
    68778, 59845, 39104, 14958, 110188, 575, 167900, 134258, 52534, 122637, 67799, 14157, 66073,
    970, 25905, 72197, 111462, 39414, 173981, 63103, 1016, 68692, 14168, 50928, 6088, 155038,
    136561, 403, 19777, 72277, 31758, 126845, 141060, 101522, 17398, 61316, 17462, 31792, 127904,
    111552, 79206, 191062, 51120, 22028, 97690, 49273, 134296, 153597, 119155, 161766, 171084,
    168493, 18100, 7778, 150189, 80274, 34656, 33592, 49691, 97492, 131106, 124706, 90076, 162511,
    17809, 17827, 122743, 70801, 39089, 105212, 62417, 840, 147821, 39647, 91569, 63117, 47728,
    162946, 7611, 72392, 62150, 121623, 78332, 1539, 35171, 77044, 67051, 24576, 21764, 113828,
    115789, 41318, 51848, 22867, 30339, 114755, 49925, 155079, 90689, 62411, 46749, 91587, 94733,
    111916, 2392, 96129, 154678, 2419, 76814, 125847, 79339, 110646, 22358, 40287, 52855, 40330,
    60743, 181371, 3073, 9167, 68919, 22785, 129863, 143769, 82535, 153817, 154570, 186705, 81318,
    102230, 115828, 36111, 30034, 67283, 173594, 47930, 158761, 172005, 40799, 158319, 179508,
    69044, 82451, 73809, 150685, 96096, 80591, 137575, 95865, 55448, 63138, 166547, 125820, 92383,
    34831, 56462, 56489, 169036, 169055, 59770, 49854, 105508, 120070, 109239, 56811, 109276,
    1911, 2554, 95796, 154965, 9212, 19127, 119892, 73375, 54926, 71414, 131462, 150804, 129957,
    9299, 131520, 162585, 118242, 102350, 102356, 19032, 93136, 73887, 128188, 153242, 55035,
    64312, 18309, 102490, 114707, 79557, 134810, 63773, 188173, 110784, 49968, 68155, 183533,
    111896, 8193, 8950, 71074, 88016, 197268, 69811, 135609, 132220, 3535, 193559, 168824, 126442,
    93495, 217146, 211139, 171760, 132526, 91916, 205745, 168409, 154052, 93859, 123458, 127180,
    43919, 167175, 169682, 168671, 149037, 44422, 177761, 168714, 161653, 173683, 89182, 80083,
    100307, 193817, 170044, 160675, 136786, 221980, 170143, 100529, 210098, 16681, 12336, 104387,
    45083, 184282, 144305, 117599, 55372, 45182, 133759, 147476, 193174, 182798, 121482, 60834,
    84524, 175328, 182827, 201957, 183661, 66878, 149838, 38520, 181554, 118707, 31231, 120724,
    170479, 216839, 200318, 208209, 203676, 164545, 178091, 171830, 113604, 45729, 214253, 191725,
    113654, 108632, 16991, 17028, 134102, 17044, 104546, 153092, 175433, 120795, 124501]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [43, 45987, 161521, 19536, 110619, 94638, 118845, 18790, 46216, 135039, 103369, 126, 113728,
    56003, 38754, 46118, 134780, 188877, 88, 1192, 110198, 66038, 65998, 159356, 96851, 22728,
    118983, 46627, 76522, 31933, 19632, 81652, 24237, 139275, 87190, 157449, 134168, 23526, 1217,
    18850, 5894, 67638, 35029, 39147, 97444, 111528, 72571, 60024, 121370, 25428, 38817, 31080,
    6029, 155365, 731, 135960, 30791, 87322, 15032, 128436, 27361, 35764, 2488, 135304, 153264,
    67028, 113873, 70990, 115941, 105734, 124788, 162182, 93117, 164800, 71050, 70918, 51197,
    153260, 54072, 5972, 19631, 71387, 47207, 178181, 47259, 131138, 15060, 7633, 155578, 95691,
    59917, 127001, 121802, 114818, 72623, 26685, 56299, 7089, 153918, 141544, 154380, 67921,
    128141, 168389, 174853, 119885, 150778, 92728, 144500, 67315, 126109, 67472, 22388, 157628,
    124328, 172285, 19227, 173935, 67361, 106684, 216481, 160297, 198612, 161342, 156697, 170884,
    28787, 96236, 110446, 122142, 164341, 125234, 185738, 220402, 194086]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [43, 18677, 19397, 18716, 134748, 52483, 5652, 118845, 88, 18790, 49463, 110619, 209, 19536,
    110152, 103369, 71918, 56003, 30845, 159356, 19632, 115478, 150267, 1192, 55892, 110198,
    35029, 6029, 46627, 134168, 29748, 31723, 39147, 34030, 6168, 19888, 17282, 96851, 31080,
    5972, 141508, 46844, 27361, 135304, 153264, 56299, 153918, 38817, 51197, 134342, 5894, 153260,
    135962, 180226, 92567, 147988, 2489, 72571, 15129, 26685, 102198, 26469, 168389, 70990,
    115941, 2580, 109109, 93117, 6044, 31933, 54072, 19631, 185970, 55853, 139275, 87190, 91215,
    31843, 56535, 135233, 131138, 80289, 154316, 59917, 127001, 80318, 86210, 193267, 67028,
    34924, 23648, 145628, 154380, 128141, 63431, 35413, 174853, 67072, 135164, 115708, 140817,
    124788, 155897, 126109, 64327, 20425, 62456, 153391, 22396, 194176, 174015, 157701, 106656,
    180502, 43557, 74148, 167049, 123712, 105063, 92171, 110446, 202640, 152511, 193935, 211018,
    217681, 122142, 164341, 125234, 65297, 192958, 118015, 180967, 157388, 171031, 45898, 184417]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [33654, 45987, 19397, 18716, 25148, 23715, 134780, 38754, 31059, 76648, 18790, 150267, 110152,
    122223, 59605, 68498, 5946, 17491, 134342, 19632, 31640, 55892, 19797, 5652, 17282, 49662,
    35029, 90, 29748, 23526, 49463, 72128, 51197, 31080, 67773, 6029, 19631, 101554, 70842,
    147988, 119731, 86210, 135304, 153264, 159445, 121811, 68836, 15160, 177227, 128133, 70990,
    77078, 2580, 25353, 97810, 30388, 103868, 120145, 155749, 80687, 6746, 85859, 7633, 92567,
    46844, 32890, 121802, 119069, 34924, 23648, 124676, 145628, 99021, 168389, 135164, 68025,
    155635, 79507, 51934, 55022, 158061, 127447, 47624, 69078, 51533, 90617, 62456, 153391,
    145573, 167737, 196047, 151373, 171903, 74148, 85286, 163769, 169746, 90431, 222562, 28787,
    201335, 195697, 113373, 218270, 202640, 149926, 217681, 121607, 122142, 125234, 170432,
    180967, 157388, 168322, 171031]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [45991, 18677, 27, 161521, 18716, 134780, 55664, 54197, 103369, 23715, 94638, 5652, 13727,
    31737, 19536, 17282, 111237, 113728, 19501, 38754, 76648, 936, 110198, 19888, 159356, 18850,
    25618, 103327, 5946, 22728, 55892, 135960, 159427, 110152, 25428, 76522, 1217, 134342, 153260,
    97444, 111528, 91215, 128396, 85254, 31933, 731, 137121, 46844, 150363, 90942, 167994, 114818,
    72571, 70990, 135680, 114015, 105734, 47624, 97827, 30388, 134168, 6746, 54072, 71387, 94690,
    115564, 70842, 47296, 85859, 7633, 122817, 127001, 7038, 108996, 145809, 121802, 124676,
    121649, 121811, 68836, 141544, 99021, 135328, 77078, 124788, 188302, 126109, 51935, 171183,
    97810, 15411, 50520, 90230, 120145, 52579, 90617, 2290, 124328, 95936, 114340, 102736, 216481,
    202373, 86904, 169644, 28568, 58191, 146915, 222562, 28787, 96236, 86424, 44833, 125198,
    176966, 149926, 65357, 218198, 113677, 202280]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [45987, 161525, 13593, 134168, 38754, 92139, 19567, 29830, 46216, 25428, 25525, 103369, 134216,
    135039, 46118, 17229, 134780, 46137, 17205, 153155, 19532, 94638, 76475, 19536, 159356, 97320,
    49463, 121744, 76522, 31670, 23729, 78268, 33832, 19501, 111237, 173981, 51005, 52503, 70705,
    24242, 13623, 47684, 171055, 66038, 65998, 67799, 155365, 144720, 72215, 79206, 1217, 49473,
    970, 127904, 72277, 31758, 31933, 1574, 105237, 149850, 87190, 22028, 68778, 63103, 22435,
    147789, 62951, 5972, 72197, 149163, 90882, 125468, 97422, 39414, 94690, 111528, 51152, 18850,
    105212, 66073, 134407, 17462, 196802, 111462, 135960, 60468, 61316, 68692, 14958, 33592,
    60486, 59636, 6080, 103327, 22014, 731, 101522, 54652, 46303, 80274, 17398, 62417, 153260,
    14170, 195417, 171084, 22328, 15032, 159427, 2488, 49273, 150189, 39089, 62628, 1103, 49676,
    46493, 23595, 840, 62900, 54072, 136561, 71387, 403, 105156, 21647, 187416, 47728, 145972,
    153789, 72392, 90942, 32878, 35764, 90077, 72571, 27027, 56299, 70801, 35974, 60024, 153821,
    166578, 105734, 51848, 102308, 51935, 173898, 112084, 155079, 111896, 81815, 70918, 19742,
    34496, 23567, 60550, 97444, 91587, 111916, 87322, 47215, 162769, 39935, 137121, 47259, 141741,
    155558, 95691, 62117, 79339, 7038, 145809, 27361, 147906, 121802, 103843, 77005, 178541,
    72623, 134767, 77044, 7457, 30944, 7120, 155486, 135328, 181371, 3073, 135680, 143717, 119885,
    114015, 165400, 41318, 42205, 30339, 40799, 171183, 114755, 155840, 50520, 97827, 80591,
    90617, 30440, 55448, 34656, 49691, 49348, 92231, 112137, 115564, 63138, 178181, 2392, 166551,
    128436, 47296, 7273, 85859, 33447, 7633, 131316, 56617, 127001, 114818, 72582, 66266, 22358,
    17827, 85036, 124676, 169036, 46994, 47389, 141544, 154380, 169055, 145901, 52855, 125325,
    130603, 163000, 114871, 1911, 145041, 25336, 20327, 187427, 154965, 15321, 9299, 145953,
    99126, 41338, 97238, 120977, 121370, 118242, 179508, 20938, 14900, 97810, 73847, 91698, 15411,
    127445, 128188, 55035, 18309, 130279, 102490, 114707, 90230, 90689, 63773, 15939, 174096,
    168878, 212333, 145195, 27640, 161957, 187669, 95936, 142325, 70045, 194446, 202309, 189982,
    202334, 172267, 126442, 216932, 174191, 16137, 205162, 10321, 67361, 132526, 174202, 16278,
    172378, 174223, 197373, 119344, 151532, 36873, 36893, 217764, 4020, 203559, 168409, 154058,
    202373, 204395, 160198, 88819, 198612, 28568, 91479, 220996, 146915, 123586, 158864, 174239,
    11472, 170789, 192753, 161996, 94168, 205010, 44231, 44422, 44436, 177761, 145689, 212690,
    107516, 170884, 28787, 83947, 86962, 170053, 170111, 221980, 44833, 125198, 18563, 210098,
    160773, 152511, 160865, 121482, 12645, 84524, 175328, 144681, 190432, 143327, 129313, 194267,
    70479, 194228, 173946, 29471, 139857, 220402, 152822, 221719, 152863, 120745, 203676, 129444,
    49017, 171830, 13124, 168255, 122566, 141488, 214253, 113677, 202280, 202794, 108632, 170543]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [49204, 27, 19373, 13565, 17147, 110619, 54199, 25492, 81760, 17340, 31271, 55770, 136072, 6413,
    110198, 90626, 18865, 46757, 18728, 936, 38987, 55505, 659, 130724, 13632, 6052, 5990, 22461,
    25618, 62888, 80318, 174415, 41140, 96851, 54804, 1192, 34724, 125646, 118983, 19777, 171094,
    14549, 92560, 119732, 159384, 122743, 137187, 140502, 130565, 67315, 40806, 8827, 126841,
    144175, 130833, 62411, 31780, 14253, 1258, 23928, 165639, 104654, 6271, 90786, 30791, 162946,
    102023, 135766, 76814, 131221, 125847, 176690, 78332, 56684, 77061, 68857, 119835, 35967,
    68024, 66367, 121274, 92728, 41406, 158305, 22516, 40845, 47614, 186164, 191263, 64474, 19227,
    118309, 167005, 198305, 160297, 102838, 11360, 88971, 140180, 194779, 202453, 160675, 44685,
    217252, 171647, 203276, 210174, 203642, 120724, 45580, 139131, 197617, 208209]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [19373, 13565, 17112, 32476, 17147, 32681, 17418, 110619, 31271, 30734, 103674, 81760, 136072,
    90626, 122637, 13982, 110198, 23526, 22315, 18728, 59845, 14157, 147821, 55505, 38817, 13632,
    96851, 31046, 25618, 14534, 17626, 97492, 19777, 80318, 174415, 15654, 141060, 55770, 1192,
    76874, 5946, 22461, 125646, 53214, 118983, 62150, 128396, 122743, 113873, 115789, 67315,
    27295, 130833, 62411, 1067, 46749, 165639, 119155, 30791, 62888, 92475, 63117, 162946, 102023,
    76814, 121623, 78332, 110646, 162511, 14791, 121546, 153918, 68857, 21770, 137301, 66334,
    59794, 66367, 121274, 92728, 158305, 22516, 82451, 48014, 47614, 73887, 47624, 67472, 191263,
    151271, 19227, 171760, 216481, 4072, 160297, 120419, 100307, 160675, 44685, 149491, 110446,
    149926, 203276, 210174, 203642, 31231, 120724, 170479, 208209, 16900]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [27, 13727, 32681, 297, 30734, 54197, 97337, 19507, 21904, 81760, 6377, 61233, 136072, 33919,
    144175, 13982, 31737, 936, 17626, 19888, 59845, 25618, 54535, 13632, 34724, 22728, 91215,
    171094, 150363, 62150, 78332, 137187, 3132, 6746, 46479, 14253, 31046, 5946, 50928, 111552,
    130865, 19777, 135229, 20516, 35171, 122743, 140502, 148711, 140105, 64312, 96096, 126845,
    62411, 1192, 91569, 90786, 63117, 124706, 125820, 40496, 131221, 176690, 128396, 15636, 97778,
    15150, 121546, 113873, 105481, 77078, 68024, 150749, 66367, 22867, 158319, 102350, 134470,
    82451, 73887, 47624, 30388, 79557, 137720, 193559, 124328, 198755, 114340, 173622, 171760,
    36910, 167005, 86904, 128884, 173658, 28651, 194779, 160675, 160726, 16681, 176966, 91302,
    55372, 149926, 65297, 65357, 31231, 120724, 170479, 208209, 207377, 113604, 157280, 181338,
    218198]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [19373, 27, 17147, 13727, 32681, 25492, 31271, 54197, 30734, 97337, 266, 50330, 33919, 6377,
    92213, 126907, 144175, 95450, 936, 34578, 130825, 19042, 126845, 130724, 59845, 5916, 25649,
    6137, 91215, 171094, 55505, 659, 13632, 5990, 34724, 130865, 62888, 150363, 174413, 137187,
    41140, 8827, 67917, 6746, 14253, 25618, 104654, 135225, 59716, 20516, 110209, 80318, 92405,
    122743, 15150, 140502, 130565, 41755, 66367, 23025, 90973, 179503, 164807, 1258, 1192, 5946,
    118981, 90786, 63117, 140746, 92560, 105620, 125820, 176690, 15636, 97778, 25318, 63217,
    113873, 105481, 119835, 1964, 87664, 26867, 118184, 134470, 131822, 60099, 73887, 47624,
    30388, 70907, 98971, 198755, 99599, 93463, 118309, 86904, 159165, 28651, 194779, 220507,
    188497, 117331, 44853, 171647, 170262, 149926, 170819, 65357, 120724, 170479, 45580, 197617,
    153538]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [19397, 18716, 32681, 13577, 18677, 18790, 90, 31464, 153155, 97320, 19408, 31557, 49632, 29748,
    52483, 5687, 178, 31059, 141529, 136072, 62763, 13632, 134748, 134188, 134233, 141060, 55717,
    71921, 144171, 154937, 31080, 6029, 150068, 105222, 90882, 31640, 30845, 52816, 34691, 62411,
    90521, 115478, 13998, 61077, 76623, 39708, 19631, 30756, 86698, 14157, 5894, 31792, 35029,
    144833, 54673, 19632, 155038, 137049, 111552, 80274, 153215, 6816, 145340, 134296, 207646,
    51094, 195793, 97690, 39089, 24347, 51197, 46749, 153769, 46627, 14389, 141508, 135962,
    103712, 34656, 25844, 23567, 185970, 620, 72277, 101382, 68778, 150037, 55448, 79107, 206494,
    139275, 34316, 59845, 153260, 17774, 149275, 17662, 6987, 25965, 49711, 39456, 150267, 55523,
    95306, 174793, 92638, 59717, 56576, 189677, 56383, 114059, 180226, 101517, 66117, 22502,
    77945, 92567, 167944, 130431, 143661, 125930, 154686, 76814, 96804, 62150, 98046, 40547,
    145422, 121623, 121641, 174810, 90076, 72422, 24003, 2489, 135304, 119069, 119178, 169036,
    15129, 40283, 40330, 174816, 63327, 164831, 96866, 118153, 90644, 168496, 162593, 125822,
    72525, 155560, 98595, 147988, 102067, 1728, 126964, 129569, 109190, 91629, 80318, 56489,
    78322, 137169, 18100, 34924, 7778, 105353, 115637, 15654, 23948, 113828, 145901, 52855, 70990,
    56811, 27109, 109276, 3073, 41769, 9212, 174837, 136182, 57405, 67283, 95836, 102356, 25353,
    51944, 48025, 153242, 90230, 150438, 125911, 102049, 164748, 175758, 119779, 191755, 26469,
    171981, 7089, 49854, 174853, 66334, 115789, 105673, 118892, 174867, 60040, 41776, 82535,
    73742, 186705, 109285, 14811, 2680, 144749, 94870, 2713, 166082, 101598, 21676, 2095, 8637,
    41287, 131462, 64105, 109322, 197140, 2840, 155897, 93117, 102350, 82451, 73809, 15917, 54995,
    73831, 98879, 19036, 26929, 136838, 63773, 155707, 82486, 153391, 8197, 154552, 131316, 98677,
    59961, 78391, 144969, 91676, 81309, 128133, 113978, 20302, 9167, 22785, 26713, 3132, 56820,
    26720, 35503, 162264, 96285, 32166, 71414, 9280, 41941, 3195, 172005, 164800, 126108, 3247,
    155635, 51934, 48014, 174890, 134505, 90833, 153352, 110784, 47138, 36302, 79041, 174918,
    24049, 95869, 8950, 137244, 2322, 24836, 41054, 35352, 183800, 168533, 20274, 8352, 27160,
    148711, 57116, 1925, 113909, 121901, 163012, 82313, 131507, 22867, 144526, 71050, 69044,
    41991, 173898, 174908, 134541, 42229, 161597, 8961, 9461, 169110, 216817, 193447, 97070,
    203885, 193470, 106110, 82690, 164912, 145370, 191356, 123084, 129622, 151049, 169217, 3335,
    208514, 174943, 221038, 132111, 106225, 174949, 220811, 172063, 174470, 42650, 217746, 151142,
    180394, 88206, 120281, 214746, 121016, 109497, 129664, 175001, 27889, 16105, 102718, 159131,
    10252, 153410, 95962, 121290, 16182, 10375, 192552, 173634, 10397, 106656, 106700, 202533,
    182084, 16251, 159140, 151479, 151508, 219053, 176192, 3921, 146626, 168637, 126507, 97157,
    106970, 211235, 79645, 191546, 148541, 167049, 85807, 167872, 127586, 135918, 179650, 159004,
    116868, 168641, 129890, 10931, 186049, 210685, 175040, 104170, 190110, 148177, 104184, 175103,
    146839, 209538, 169746, 117087, 202171, 91979, 169782, 103462, 191176, 168671, 175104, 141384,
    202614, 83599, 74672, 202891, 130105, 160555, 44422, 175164, 168730, 175180, 144351, 160641,
    168746, 107574, 220520, 163961, 192358, 165586, 182436, 94394, 78620, 16542, 125171, 100307,
    175232, 164126, 180685]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [187170, 148878, 207083, 139727, 170089, 103010, 176525, 94458, 175289, 221047, 139997, 85420,
    173109, 175322, 107916, 48885, 124388, 125591, 177115, 104433, 100764, 45182, 167488, 221086,
    64992, 154890, 154577, 202640, 199762, 113469, 196304, 167598, 121495, 60834, 175328, 125234,
    21471, 143304, 154997, 25021, 213704, 216776, 162387, 185771, 201970, 66923, 89695, 143439,
    89701, 70370, 186497, 38522, 84687, 178091, 104485, 170489, 215128, 175375, 113604, 134039,
    175381, 71800, 152938, 175480, 200702, 191725, 210909, 180967, 202829, 104546, 157401, 175433,
    191869, 84948, 182964, 17064, 91557]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [43, 33654, 25154, 50274, 17112, 33664, 30717, 23746, 13691, 60435, 157467, 209, 126845, 38857,
    78268, 118845, 78109, 155349, 49465, 103306, 52503, 306, 153171, 76486, 17952, 86126, 18728,
    134168, 20490, 97289, 33392, 141148, 23575, 39427, 183774, 5972, 87272, 6582, 167900, 103674,
    38817, 71517, 30830, 25172, 95225, 26081, 39016, 110188, 49332, 19777, 24177, 766, 31847,
    150189, 55853, 6999, 153221, 6044, 31046, 196635, 633, 150143, 25477, 153189, 919, 81815,
    17378, 31723, 62986, 39036, 34030, 34227, 21591, 120871, 61503, 141255, 25594, 46720, 39104,
    96851, 34538, 70820, 136012, 63007, 96709, 63217, 26685, 40289, 70801, 63519, 105899, 71397,
    54652, 78120, 46542, 39147, 71819, 134318, 7522, 105256, 1344, 62074, 145002, 60900, 7620,
    155578, 1765, 162926, 72415, 20192, 26430, 162511, 17827, 77029, 17669, 49811, 102198, 67051,
    24576, 23666, 41702, 69167, 35413, 67072, 35993, 115802, 99037, 63962, 79388, 150787, 63619,
    64327, 62417, 191062, 70849, 94733, 1608, 59692, 7178, 135233, 63138, 105417, 57006, 154316,
    26161, 129567, 98002, 161735, 17781, 134428, 27361, 78293, 35816, 134374, 19092, 102156,
    153264, 41010, 66266, 82146, 95545, 137467, 53386, 120096, 82255, 63429, 27404, 181371,
    165387, 180314, 15278, 98707, 81318, 30192, 8027, 109109, 15303, 189734, 3266, 20425, 154639,
    24799, 35662, 151014, 159731, 145499, 175770, 175788, 120193, 199124, 222718, 137903, 151305,
    50692, 172341, 201481, 180502, 204974, 211217, 156309, 95600, 106992, 43548, 127542, 130478,
    152108, 175875, 144893, 155312, 167411, 83933, 133201, 180050, 37864, 94559, 94569, 110446,
    138900, 202684, 38318, 192074, 152511, 65218, 193935, 190411, 122142, 119444, 164341, 217630,
    110071, 153648, 12776, 201957, 124055, 147564, 183707, 183202, 89922, 89937, 118758, 118041,
    168332, 212897, 171855, 153092, 175961, 125287, 13472]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [5519, 21545, 46245, 21571, 159356, 103369, 15527, 547, 150229, 33810, 21930, 46576, 52, 149,
    134150, 50894, 970, 1280, 140083, 81177, 150083, 113847, 76874, 67772, 154947, 50442, 92644,
    164843, 7054, 186691, 63477, 22834, 153294, 36035, 69007, 147789, 6010, 5965, 149514, 61392,
    2360, 131138, 87396, 86754, 127001, 79294, 194023, 53274, 178541, 187453, 56299, 98207,
    122234, 92703, 1894, 2517, 73280, 115941, 92869, 47477, 24672, 112277, 183550, 106674, 191504,
    185174, 60963, 146984, 5455, 207569, 110052, 38355, 154248, 138980, 202898, 153672, 59247]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [5519, 21545, 22429, 46245, 134197, 21571, 59551, 49258, 110457, 159356, 125406, 136443, 17698,
    13929, 34047, 76583, 50880, 1130, 1280, 46670, 81793, 52, 134150, 150083, 80687, 14277,
    113847, 76874, 970, 2462, 7952, 63477, 22834, 73323, 153294, 147789, 6010, 67772, 50442, 6734,
    149514, 61392, 87396, 164843, 7054, 178541, 128418, 1894, 163128, 73280, 49600, 115941, 2633,
    92869, 122943, 112276, 69007, 18210, 129957, 183550, 106674, 215812, 185174, 154778, 154052,
    85281, 146984, 44528, 59010, 111090, 154248, 138980, 202898, 157040, 59247]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [5505, 158130, 22429, 70713, 46245, 59551, 21571, 5652, 134197, 110457, 76583, 131106, 13893,
    17698, 46576, 52, 81177, 34047, 81793, 119859, 80687, 19928, 17462, 970, 67772, 136443, 53369,
    96972, 7077, 7952, 2580, 73323, 49662, 14277, 13956, 1130, 15518, 6168, 50442, 51122, 149514,
    61392, 49751, 2349, 54751, 23648, 129943, 128418, 56793, 163128, 2608, 92869, 122943, 24672,
    112277, 69007, 18210, 129957, 151024, 183548, 185174, 154052, 146984, 133165, 59010, 111090,
    182798, 202898]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [70705, 380, 159356, 60510, 103369, 149, 81177, 131106, 21931, 25646, 55892, 134216, 49273, 970,
    62030, 92139, 134150, 113847, 66073, 38919, 17462, 840, 5965, 154947, 131138, 127001, 187453,
    18146, 51729, 2580, 51753, 119859, 69007, 80687, 38911, 147789, 49751, 124706, 2360, 8302,
    53274, 178541, 128418, 98207, 92703, 9088, 1894, 73280, 147982, 115941, 9559, 97016, 2633,
    68955, 92869, 129957, 221921, 151025, 194176, 106674, 154778, 60963, 154052, 168714, 104387,
    92171, 173166, 110052, 182798, 211018, 59211, 114636, 202898, 157040, 157388]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 33654, 5505, 5527, 17112, 22429, 30717, 158130, 52, 33664, 50274, 17269, 209, 110457,
    76648, 60445, 306, 134197, 126845, 134168, 118845, 153175, 33392, 103306, 18728, 17952,
    110619, 70713, 54073, 31622, 76583, 103674, 34047, 144192, 46576, 20490, 167900, 81760, 17698,
    141148, 136443, 59551, 19928, 5860, 49332, 25776, 61113, 150185, 150091, 13956, 39016, 23575,
    110188, 30830, 24177, 61222, 61002, 49662, 25598, 17378, 568, 25172, 95225, 46720, 39104,
    96851, 67772, 31847, 81793, 51122, 54652, 1222, 67917, 14277, 15518, 34030, 114794, 71819,
    63007, 53369, 153221, 2608, 115802, 105899, 141255, 6044, 19808, 80687, 5965, 39147, 134268,
    6640, 105256, 145002, 7620, 129567, 1765, 17781, 35728, 47313, 19092, 26430, 122657, 124676,
    98121, 129943, 7952, 60743, 56793, 163128, 67072, 9559, 73323, 52569, 122943, 79388, 175594,
    53401, 171535, 78120, 6746, 1130, 19678, 134318, 149514, 61392, 2349, 111638, 26534, 57006,
    122653, 26161, 87396, 8285, 101775, 102156, 105318, 102198, 128418, 112189, 159598, 8476,
    168389, 35413, 22834, 2006, 112276, 15270, 9229, 105983, 8027, 150787, 69007, 186686, 18210,
    129957, 140835, 3266, 8185, 188173, 51533, 32256, 151024, 183548, 145181, 64575, 199124,
    69753, 151117, 175817, 10039, 151305, 156309, 106992, 130464, 154052, 194603, 133165, 44528,
    37921, 176555, 138900, 59010, 154853, 156928, 192074, 111090, 65218, 84441, 121123, 201957,
    143376, 49146]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [153146, 25154, 78109, 46245, 23746, 14061, 72013, 13929, 1280, 21571, 49258, 183774, 25891,
    46670, 49465, 6010, 1210, 39036, 162511, 118872, 68004, 35993, 153292, 13893, 18016, 136012,
    766, 150143, 134428, 56684, 49811, 23666, 63852, 69167, 49600, 165387, 63519, 98707, 189734,
    154639, 24799, 151494, 191027, 175875, 167411, 113477, 153648, 33519]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [13525, 25154, 49169, 33779, 78109, 46245, 14061, 13929, 5652, 134994, 31677, 183774, 13893,
    49465, 25891, 136973, 49811, 164779, 49258, 31568, 114022, 130156, 56684, 106013, 120227,
    135575, 33519]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [13525, 46083, 33779, 14061, 30734, 134994, 72346, 131106, 5652, 22046, 140333, 183770, 25891,
    33704, 13893, 136973, 19799, 114022, 167859, 7633, 189716, 130156, 136168, 7077, 35263, 47844,
    90667, 24778, 87761, 123410, 191577, 75901, 135575]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [25154, 78109, 59564, 23746, 30734, 76486, 39427, 131106, 175536, 5652, 25891, 101548, 148951,
    196635, 140333, 46670, 63519, 49465, 17462, 5972, 39036, 6168, 150143, 81490, 54751, 96972,
    130156, 136168, 162511, 7077, 23015, 35993, 153292, 13893, 183774, 136012, 19797, 114022,
    103521, 134428, 23666, 70801, 188274, 217041, 127730, 165387, 87761, 175770, 74148, 167411,
    182798, 198440, 214956, 171855]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 13525, 33654, 5505, 21962, 22429, 158130, 52, 70713, 46188, 49305, 306, 30734, 209, 134197,
    14053, 61002, 46083, 183770, 59596, 17251, 110457, 5652, 13893, 17282, 76583, 59551, 17698,
    131106, 103306, 167900, 33704, 141138, 51122, 25463, 34047, 134216, 61113, 6582, 60445, 54073,
    114794, 134268, 51086, 168493, 131034, 5973, 140333, 19799, 134994, 95225, 30830, 49332,
    150220, 53369, 1275, 23575, 22046, 165618, 6168, 153221, 186686, 54652, 111515, 13956, 5860,
    30113, 15518, 39147, 136012, 114022, 111638, 7020, 54751, 7077, 52649, 76821, 59788, 143736,
    122919, 63910, 8476, 9229, 53401, 105725, 32976, 168952, 13784, 49273, 19808, 67917, 47166,
    25594, 80687, 6746, 103762, 66997, 1130, 67773, 34227, 61392, 177298, 167859, 110637, 187416,
    162783, 61789, 57006, 35050, 8285, 97997, 1765, 130156, 79256, 177277, 96987, 180250, 217041,
    36353, 56699, 131672, 147957, 166748, 57126, 105983, 150787, 68978, 73774, 166650, 51799,
    69007, 15303, 24778, 193431, 8185, 55043, 73102, 51533, 87761, 32256, 53658, 151113, 175815,
    218920, 148112, 163573, 123410, 10795, 191553, 138900, 177938, 193854, 222739, 128058, 216144,
    162434, 45458, 213200, 168801, 25135]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [50274, 33779, 33664, 150012, 17952, 81760, 18728, 17269, 33392, 39016, 22163, 126845, 21904,
    76486, 153171, 19928, 110188, 25891, 96851, 136443, 134318, 63138, 145002, 7620, 61426, 79312,
    26430, 14791, 98207, 53386, 7952, 150576, 8027, 3266, 171535, 142617, 194603, 188404, 37921,
    176555, 183675, 25107, 171855]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [5527, 50274, 33779, 33664, 150012, 81760, 50803, 76543, 127920, 18728, 72346, 126845, 33392,
    153171, 5946, 110188, 63007, 17112, 17269, 150091, 25891, 47704, 39016, 79123, 148447, 22153,
    136443, 134318, 105256, 145002, 79265, 26430, 59926, 47844, 7952, 150576, 81334, 8027, 90667,
    171535, 194603, 191577, 88698, 37921, 75901, 59010, 135575]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [5527, 33779, 81760, 50803, 68498, 76543, 129919, 127920, 17112, 25715, 22163, 19876, 19524,
    5946, 49691, 17269, 18754, 150091, 25891, 47704, 18016, 14506, 148447, 22153, 20482, 136443,
    61257, 94842, 59926, 47844, 203773, 63893, 7952, 150576, 57381, 115707, 90667, 189729, 48092,
    68175, 194603, 206010, 183675]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [33779, 150012, 54184, 76543, 127920, 126845, 21904, 76707, 49289, 19524, 5946, 22163, 76486,
    153171, 49691, 110188, 120070, 8019, 22396, 68498, 79030, 62986, 22153, 20490, 135270, 46844,
    79312, 98207, 53386, 63893, 150576, 57381, 115707, 189729, 48092, 171535, 194603, 188404,
    37921, 173299, 183675, 25107, 171855]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [5505, 22429, 25154, 50274, 19507, 30734, 13653, 21904, 103674, 23746, 153171, 76486, 17282,
    52503, 49305, 25554, 70713, 126845, 46188, 5652, 62769, 97289, 134216, 92139, 209, 25525,
    13893, 86126, 148951, 18728, 20490, 183774, 49273, 55892, 17626, 141148, 34047, 87272, 72128,
    72036, 39414, 167900, 81760, 54073, 14004, 76583, 6168, 76707, 39499, 39104, 17398, 46493,
    17462, 39016, 127404, 55876, 76893, 91266, 162251, 24177, 168493, 131106, 6999, 122637,
    161766, 34360, 840, 101548, 13956, 136012, 175562, 79206, 19797, 120871, 175536, 919, 17378,
    110188, 171922, 91569, 97492, 22163, 1016, 46479, 136911, 39348, 67799, 7020, 162783, 51579,
    79339, 91334, 159445, 15184, 49662, 46542, 96851, 103762, 67694, 161824, 101554, 63138,
    105417, 7273, 54751, 56462, 72415, 86210, 51626, 153264, 82039, 162511, 124676, 17669, 18130,
    128418, 15160, 70801, 69167, 80358, 114755, 49925, 19156, 78120, 80687, 21969, 13982, 134258,
    39898, 63343, 122817, 162926, 96987, 47313, 67034, 7077, 20211, 52649, 102198, 67051, 24576,
    23666, 21764, 120070, 114161, 67072, 159504, 35995, 9173, 63519, 68955, 54405, 24672, 112277,
    8019, 69007, 18210, 104010, 150865, 40799, 141928, 126118, 171186, 15897, 85242, 73887, 90689,
    80591, 171535, 191062, 167859, 91643, 61789, 70842, 111569, 130260, 2419, 17781, 109002,
    47343, 76944, 46925, 1539, 23648, 17827, 73148, 35230, 82146, 144491, 56699, 41702, 53386,
    145402, 82255, 63431, 168389, 60743, 27404, 135164, 2580, 119859, 73323, 15278, 81318, 19127,
    41819, 41831, 51799, 186686, 129957, 15303, 173594, 47930, 41338, 92758, 47962, 192420,
    158319, 71034, 131520, 173607, 79507, 158061, 73570, 134810, 3266, 188173, 120145, 23118,
    51533, 87761, 112379, 202511, 120193, 165845, 69829, 94947, 69901, 169288, 116366, 181687,
    112447, 183570, 172341, 201481, 142422, 10581, 203465, 163573, 126485, 43548, 154778, 167020,
    109607, 74148, 154052, 178845, 74331, 169627, 52180, 175674, 215751, 43919, 179418, 151786,
    173658, 202867, 133165, 222562, 28812, 167411, 83933, 58613, 161410, 173683, 208610, 140546,
    37864, 193817, 149341, 185666, 195697, 215365, 92171, 94569, 104425, 45185, 149095, 147476,
    182798, 121607, 122142, 217608, 143327, 84556, 114636, 201957, 147564, 183675, 121509, 202745,
    126790, 129480, 214253, 117944, 220936, 108632, 122023, 124122, 89937, 25107, 171855]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [43, 33654, 30717, 25148, 33664, 17112, 380, 46137, 306, 103306, 19755, 134168, 17205, 95227,
    5972, 129875, 149, 33392, 78109, 38817, 60510, 6582, 153221, 25172, 17952, 150189, 970, 30830,
    25646, 196635, 78159, 25892, 196802, 23575, 34227, 96709, 21591, 25477, 153189, 56029, 33592,
    72197, 55853, 108887, 39647, 127001, 19092, 187453, 35413, 27422, 63619, 71397, 6044, 81815,
    72095, 62417, 39147, 49691, 34030, 31847, 92601, 131138, 145002, 7620, 114838, 105308, 26430,
    41010, 7054, 49811, 26685, 147982, 115802, 99037, 9229, 109109, 189734, 98938, 145499, 163290,
    154741, 74011, 187113, 144893, 180050, 173166, 110446, 111115, 84524, 12776, 183202, 153092,
    124152]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [43, 33654, 30717, 21962, 158130, 33664, 17112, 60445, 134197, 110457, 103306, 306, 134168,
    33392, 13784, 5973, 6582, 78109, 17698, 25172, 38817, 95225, 5860, 30830, 196635, 153221,
    17952, 54652, 1222, 30113, 23575, 191967, 150143, 81793, 51122, 59551, 6044, 150185, 67917,
    15518, 67773, 39147, 63007, 140333, 31847, 57006, 1765, 130156, 98113, 98207, 76821, 2608,
    114207, 32976, 153189, 19808, 81815, 25594, 5965, 71819, 53369, 34227, 50442, 21591, 145002,
    7620, 8285, 98002, 143700, 189716, 134428, 26430, 41010, 188274, 63910, 77078, 56793, 115802,
    92869, 61503, 20802, 122943, 171699, 150787, 63619, 71397, 32256, 145499, 183548, 163290,
    106992, 144893, 138900, 192074, 65218, 45229, 110071, 202898, 113565, 214956]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [43, 33654, 25148, 21962, 158130, 33832, 382, 134197, 60445, 46083, 17251, 103306, 14053,
    150012, 77904, 25463, 306, 68498, 19524, 76648, 6582, 23796, 33704, 13784, 25776, 61113,
    23575, 30830, 25646, 134780, 59596, 17698, 1275, 5973, 50936, 6080, 153221, 134994, 95225,
    111515, 49676, 67773, 191967, 34227, 31843, 81793, 131034, 57006, 35241, 59788, 36079, 22396,
    25172, 59551, 101522, 196802, 66997, 30113, 5965, 39147, 49691, 136561, 71714, 7633, 77213,
    40146, 46844, 114838, 98000, 1765, 189716, 104753, 27008, 72644, 122879, 188274, 59924, 63893,
    166748, 150576, 56793, 27422, 115802, 122943, 105725, 184876, 48092, 32976, 68175, 122074,
    148112, 106992, 138900, 45229, 38336, 124040, 192910, 202898, 113565, 162434, 213200, 25135]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [33654, 25148, 158130, 21962, 29847, 33832, 382, 17251, 103306, 23729, 150012, 25172, 68498,
    5973, 23796, 78109, 19532, 130767, 76475, 72215, 113783, 134780, 25892, 1275, 72197, 6088,
    129875, 122223, 171084, 149, 17952, 78159, 111515, 50928, 25646, 19682, 21591, 31758, 35241,
    101522, 56029, 196802, 118867, 32500, 153189, 76648, 39687, 63103, 49676, 33592, 49691,
    136561, 130962, 196635, 81793, 41010, 187453, 122879, 217041, 27422, 68025, 67093, 27263,
    81177, 6746, 72095, 134788, 147789, 14168, 67773, 39147, 25776, 53234, 91587, 92601, 111723,
    85859, 102016, 91262, 7633, 46844, 114838, 98000, 1765, 189716, 1472, 124220, 86192, 105308,
    81275, 72644, 141544, 166748, 150576, 77078, 3057, 147982, 68919, 171699, 99037, 190600,
    105725, 71397, 103540, 49907, 47970, 8847, 127447, 114707, 67900, 98938, 86254, 32976, 122074,
    167737, 168413, 81021, 144893, 195456, 198457, 65297, 192910, 213200, 153092, 25135]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [33654, 22429, 21962, 49289, 18790, 19524, 103674, 17251, 46083, 134216, 97289, 46188, 70713,
    33832, 382, 130767, 29847, 5757, 154937, 92139, 14061, 68498, 76648, 49305, 59596, 134233,
    178, 60698, 13653, 183770, 14277, 24347, 5809, 14136, 38911, 5894, 50417, 49691, 136012,
    71517, 72128, 6168, 20482, 61893, 31606, 22576, 55876, 34047, 130947, 25776, 31632, 76623,
    76583, 153771, 56082, 49273, 39052, 130815, 134342, 31792, 1275, 25905, 166366, 186151,
    183410, 171086, 97492, 59617, 153256, 54073, 22046, 166490, 55892, 6100, 72064, 148974, 52816,
    136988, 70751, 66077, 5973, 80553, 122223, 134268, 161766, 51086, 143621, 168493, 67917,
    56190, 150220, 149947, 195793, 119155, 39647, 19797, 6746, 6080, 136561, 49718, 14270, 49662,
    94711, 51197, 67773, 6452, 22163, 34360, 13968, 101548, 53234, 1222, 31917, 80687, 153201,
    103762, 49672, 111515, 40393, 101564, 105417, 61789, 47260, 111678, 91262, 46844, 147984,
    34844, 7881, 39898, 63247, 96866, 7020, 71714, 166547, 47303, 56383, 15046, 15060, 122817,
    130260, 40496, 40175, 98044, 96998, 14709, 145809, 178324, 86210, 78332, 2489, 77005, 162511,
    124676, 7077, 191755, 121811, 72644, 180250, 15150, 35241, 188274, 143734, 2546, 66235,
    154564, 98425, 98434, 15939, 23125, 68175, 56348, 104666, 177298, 135229, 7273, 85859, 145305,
    34812, 54751, 90483, 79339, 56625, 32890, 40200, 140734, 34924, 23648, 46967, 171692, 67051,
    141544, 21764, 40307, 166672, 90082, 15220, 131672, 63893, 120070, 113978, 77078, 2567, 66334,
    135164, 135681, 145045, 9173, 60044, 68955, 24672, 81318, 36088, 174833, 166082, 105725,
    115707, 67283, 80358, 153299, 27263, 171105, 26929, 79557, 153352, 159422, 68155, 168337,
    47678, 32976, 63327, 2349, 143674, 33447, 7633, 8302, 1472, 18919, 50590, 103785, 40220,
    119654, 121833, 128418, 150541, 129592, 147957, 166748, 150576, 109239, 2580, 174877, 73323,
    77403, 36079, 15278, 119909, 144749, 173570, 73375, 42128, 42155, 178493, 166115, 126088,
    57381, 51810, 115725, 134505, 122318, 64312, 63783, 8185, 24049, 54121, 78844, 189716, 122919,
    78391, 145402, 56793, 119869, 2680, 136182, 32166, 161153, 51799, 129959, 73518, 47614,
    153242, 87074, 87761, 137575, 202972, 215627, 93191, 202985, 93203, 96455, 82736, 206219,
    116062, 106155, 22211, 169211, 145142, 163258, 203030, 166757, 145573, 212424, 132032, 157640,
    96468, 112339, 142167, 137789, 202511, 120207, 210526, 220811, 203055, 71145, 130443, 33002,
    189892, 177474, 142259, 166809, 166831, 99517, 10199, 106433, 182001, 168359, 57837, 151305,
    122399, 48327, 204894, 195992, 171774, 28041, 203791, 22536, 218920, 146526, 165711, 114994,
    123352, 132610, 207218, 55618, 119333, 60947, 93609, 115014, 154762, 88555, 166986, 177617,
    154778, 54311, 160072, 80603, 74148, 167036, 187113, 167049, 10712, 132637, 179631, 172421,
    167097, 33049, 208414, 159000, 128839, 161302, 23196, 167145, 220088, 203212, 165171, 167171,
    203221, 188709, 11213, 167212, 138529, 167219, 191176, 167235, 130354, 58286, 151853, 60302,
    179725, 195688, 179979, 203570, 117158, 185377, 174549, 179771, 83701, 172660, 11494, 160490,
    207512, 115383, 37277, 95118, 11585, 75034, 142873, 167312, 44230, 142905, 221297, 216328,
    120412, 144631, 113030, 167337, 156632, 163927, 75104, 90417, 221410, 11801, 222562, 183163,
    107541, 83933, 147305, 75527, 167465, 177896, 195697, 139997, 118601, 219266, 167472, 222855,
    86447, 30577, 173141, 86483]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [100677, 133651, 199415, 78226, 182649, 221500, 75851, 180762, 184282, 78079, 167488, 38142,
    164276, 167519, 167535, 167546, 144056, 218270, 197048, 183266, 126701, 65109, 206567, 214382,
    196665, 202640, 160865, 45229, 38336, 182798, 84441, 121482, 199857, 203232, 203260, 179149,
    201350, 144700, 192910, 203276, 179442, 38402, 65417, 65434, 122087, 52353, 183675, 12895,
    128058, 59333, 174781, 162434, 38520, 129847, 126790, 103157, 117868, 103176, 114664, 136815,
    167644, 175381, 19331, 122598, 220936, 71355, 198519, 108640, 183432, 76333, 16983, 108718,
    180967, 49146, 45884, 108730, 122621, 168322, 213200, 59496, 23481, 25135, 84948]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [18716, 19397, 32681, 25148, 158130, 29748, 33704, 49632, 17282, 76486, 13784, 30734, 126845,
    77904, 110152, 19507, 31464, 23796, 111237, 141148, 5652, 25172, 25525, 134780, 21904, 153155,
    196802, 62829, 55867, 13632, 148951, 103707, 17626, 34538, 14168, 113783, 181609, 168460,
    147789, 76707, 81793, 6999, 72197, 13998, 25646, 131106, 67799, 39089, 21969, 33592, 127404,
    91266, 191965, 53125, 122637, 101520, 14157, 19631, 150070, 137051, 97690, 61885, 85022,
    118153, 102067, 102482, 80274, 68778, 17398, 34656, 39147, 72277, 162783, 154686, 162926,
    53431, 47313, 62150, 159445, 134767, 217041, 141843, 128133, 129863, 207745, 49885, 57405,
    25353, 95865, 46479, 72102, 134296, 91587, 167827, 114045, 102016, 144444, 92567, 125820,
    114838, 1728, 98000, 109190, 56462, 91629, 119731, 178541, 17827, 98677, 26469, 32500, 171981,
    122879, 179524, 206269, 53386, 81309, 73241, 90151, 15765, 95761, 68025, 121337, 135883,
    82535, 2053, 21676, 150806, 126118, 51934, 114755, 47570, 19036, 128188, 63773, 73079, 34691,
    17462, 50928, 67694, 167859, 70842, 180226, 162946, 46925, 47807, 167994, 34938, 7778, 18130,
    24576, 59770, 145901, 49854, 59924, 56699, 122273, 168533, 59961, 131833, 47882, 27422,
    115789, 68919, 105673, 27160, 122165, 94870, 57355, 101598, 102267, 140819, 79507, 73809,
    60091, 8833, 127447, 73887, 134810, 193431, 90833, 9413, 120145, 73094, 103453, 15977, 24142,
    203885, 207912, 123084, 156029, 145181, 122074, 57739, 132220, 167737, 169386, 80391, 203465,
    144533, 10668, 146748, 168413, 85554, 154052, 200738, 4145, 4170, 142530, 167880, 28317,
    36988, 179650, 193739, 172532, 214622, 151786, 168671, 175104, 185362, 196555, 130665, 138628,
    203595, 210037, 58476, 149037, 194207, 168714, 81021, 175170, 147055, 58812, 94458, 58866,
    215365, 143133, 125591, 92171, 104425, 187088, 133690, 212588, 198457, 119444, 143323, 168903,
    65297, 182827, 168774, 65357, 218968, 220861, 61729, 66894, 89695, 89701, 113604, 108632,
    219300, 124122, 223265, 128095, 191869, 168805, 181597]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [45991, 27, 5505, 17110, 134188, 33919, 23729, 153171, 31737, 97337, 90, 17491, 97486, 87272,
    105222, 25936, 104645, 17378, 167900, 79206, 31758, 25892, 936, 39414, 97320, 78159, 14958,
    5946, 155038, 150267, 188918, 92601, 126964, 63519, 47624, 30388, 67337, 48056, 69078, 19408,
    78109, 896, 62411, 46542, 63103, 150037, 72095, 13956, 30113, 72215, 80531, 72036, 164831,
    114059, 162593, 40542, 32878, 15654, 15129, 40330, 60743, 159504, 155635, 103540, 49907,
    102356, 114707, 150695, 110784, 36302, 48082, 90617, 217836, 209246, 115279, 109607, 172653,
    168746, 173166, 154997, 113654]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [5505, 49204, 13577, 29721, 134738, 90, 23746, 52483, 59551, 153171, 49239, 141529, 5687, 19408,
    17698, 223, 79100, 59570, 134203, 134188, 97320, 76570, 105222, 34101, 39708, 30845, 115478,
    104645, 167900, 55717, 61113, 6029, 30826, 34070, 86124, 71921, 79030, 30113, 35031, 49332,
    79107, 15654, 32137, 31557, 5723, 134994, 32811, 46493, 23567, 23575, 155038, 46749, 71820,
    131034, 68794, 114059, 56590, 40146, 76815, 126964, 27008, 15129, 40330, 26713, 76543, 13956,
    25844, 1130, 22153, 139275, 150267, 188914, 110627, 162593, 26296, 150438, 135270, 97997,
    87366, 79248, 96987, 115637, 52649, 169036, 51350, 59788, 9134, 159504, 145913, 149579, 9229,
    8637, 131462, 206526, 189729, 47594, 14899, 67339, 90230, 184876, 134541, 55043, 36302, 48092,
    35709, 82690, 174943, 110719, 148112, 163573, 106970, 191553, 168641, 28563, 134646, 211407,
    75598, 24985, 154997, 113565, 147564, 84687]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [13525, 54002, 5505, 59551, 50807, 90, 24161, 134738, 80195, 29721, 17110, 233, 17952, 23723,
    134994, 13858, 127920, 46113, 31557, 86124, 71921, 76570, 19682, 5723, 59605, 85979, 167900,
    6480, 18016, 49332, 34070, 79107, 90572, 131034, 134203, 134188, 896, 32811, 30113, 80531,
    46749, 68794, 26296, 135268, 119597, 189729, 39687, 46540, 63101, 1130, 79030, 5946, 49711,
    14506, 22153, 56068, 101455, 162593, 87366, 76815, 96987, 115637, 148035, 159493, 155805,
    119964, 206526, 155634, 9600, 42055, 36607, 48092, 35709, 9958, 190759, 60258, 166958, 16306,
    142575, 191553, 132762, 168064, 28563, 220775, 45658, 210899, 201912, 65864]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [45991, 27, 54002, 153146, 136490, 50296, 29721, 17110, 68625, 38754, 24161, 23723, 97337,
    46113, 33919, 26081, 17501, 31758, 31737, 65975, 31557, 32811, 31046, 85979, 52893, 30113,
    158038, 56068, 111684, 47624, 30388, 67337, 39687, 896, 72095, 936, 68693, 14944, 5859, 76739,
    34128, 32608, 188914, 68794, 92601, 40066, 26296, 111569, 135268, 87366, 47389, 145027,
    155634, 49907, 30377, 8898, 36607, 48082, 184648, 184486, 24094, 64931, 109607, 168042, 28563,
    13102, 84762, 214862, 201912]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13525, 32681, 18716, 5505, 19397, 13577, 158130, 30734, 90, 59551, 59570, 50803, 19507, 33704,
    134738, 31059, 71921, 17282, 29721, 49632, 17698, 5723, 134203, 5687, 77904, 61002, 29748,
    5652, 134188, 25525, 23997, 31464, 134994, 127920, 31557, 34070, 167900, 13784, 76570, 22153,
    13893, 86124, 165618, 207646, 103707, 97320, 5946, 49332, 115478, 111497, 131106, 39608,
    30826, 101455, 76543, 80274, 19808, 14157, 13956, 79030, 23575, 35031, 79107, 122637, 47166,
    32811, 25844, 30113, 15518, 19631, 39147, 53369, 6987, 131034, 51122, 85022, 145288, 63101,
    47704, 1130, 62986, 155038, 14506, 46749, 139275, 114022, 68798, 110637, 118153, 70842, 35066,
    40146, 87366, 76815, 1728, 191874, 47313, 40528, 159445, 34938, 67450, 18998, 31868, 17827,
    15129, 51350, 59788, 9229, 122165, 21676, 92906, 155635, 102356, 90685, 47570, 14899, 110500,
    155707, 184876, 73079, 95865, 8197, 34691, 46540, 39089, 17462, 174795, 167859, 94842, 114045,
    180226, 162593, 22502, 8285, 135270, 131316, 97997, 79256, 177277, 109190, 96987, 113938,
    91629, 119767, 137169, 115637, 98133, 23948, 15706, 36353, 122273, 168533, 150547, 159493,
    57328, 87555, 36532, 2713, 102267, 30034, 35570, 15303, 41454, 126118, 51934, 25353, 73809,
    47594, 115729, 90230, 24778, 82488, 193431, 90833, 51497, 55043, 73094, 48092, 26987, 137244,
    35681, 35709, 123014, 106115, 9958, 175722, 190759, 167737, 166958, 148112, 163573, 116619,
    176182, 167880, 16306, 203478, 191553, 96668, 168641, 172532, 203411, 28563, 134646, 175104,
    185362, 148422, 94458, 170202, 85420, 24985, 117531, 125591, 222739, 120601, 89701, 182874,
    221373, 197664, 136817, 191869, 168801]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [61770, 49204, 103306, 25148, 141138, 52483, 23796, 54184, 33779, 141529, 129919, 126845, 61113,
    76707, 60445, 223, 55717, 21904, 19408, 49239, 23567, 6029, 39708, 30845, 8950, 97690, 19632,
    162783, 15654, 57405, 131462, 168952, 134780, 101520, 95225, 196802, 5965, 40443, 56590,
    102067, 143700, 1765, 130156, 53431, 56462, 80318, 62150, 72415, 52649, 7089, 40330, 141843,
    53386, 109285, 105983, 101598, 8833, 9600, 36302, 175815, 10687, 129890, 75598, 138900,
    181155, 84687, 171855, 79072]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [61770, 5527, 49204, 52, 17269, 103306, 141138, 81760, 52483, 33779, 55717, 13858, 61113,
    129919, 6260, 60445, 19408, 134318, 17112, 223, 39708, 136443, 95225, 54652, 97690, 134789,
    23567, 127219, 108900, 61882, 111638, 162783, 7424, 105318, 15654, 141237, 168952, 14483,
    25594, 25891, 81199, 5860, 19632, 72316, 149514, 61392, 40443, 54709, 56590, 62150, 101775,
    52649, 191294, 7089, 40330, 203773, 109285, 105983, 131462, 9600, 42055, 78471, 175815, 91017,
    188404, 129890, 177938, 171428, 171511]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [23492, 17269, 17076, 5527, 97297, 60445, 25148, 23796, 121245, 62855, 33779, 154605, 101214,
    61113, 17602, 25542, 141138, 17110, 17162, 19408, 223, 108900, 46113, 52483, 95225, 134789,
    77885, 85979, 6260, 39595, 7424, 70889, 168954, 21912, 49239, 13858, 14483, 81185, 5841, 5860,
    72316, 60665, 40443, 54709, 56590, 62150, 91335, 101775, 144468, 59946, 131833, 109285,
    105983, 53038, 73803, 9413, 9600, 142035, 42055, 175815, 107802, 206010, 89741, 60386, 175411,
    171511, 13398]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [54002, 17076, 25148, 23796, 54184, 24161, 13858, 76707, 21912, 17162, 77885, 85979, 39595,
    34406, 17110, 46113, 101520, 97690, 14483, 17398, 14168, 80531, 60665, 162783, 26296, 162926,
    57395, 33747, 5841, 108900, 54709, 131203, 26682, 122879, 59946, 131833, 109285, 73803,
    114755, 73887, 9413, 9600, 8912, 42055, 3305, 10687, 91404, 171428, 127668, 206010, 149838,
    70407, 220775, 175411, 128095, 171855]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [5489]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [5489]
private theorem eq55 : m43 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [27, 45991, 126845, 30734, 55664, 19524, 38754, 110152, 134168, 49222, 153155, 23715, 13632,
    111237, 13727, 25172, 134780, 33919, 31737, 144175, 19567, 76484, 97320, 76522, 33832, 149,
    23729, 103327, 49348, 46363, 39414, 25936, 108940, 85979, 113783, 149426, 76619, 6377, 61233,
    67799, 103716, 31758, 14168, 71387, 25868, 22728, 31622, 22014, 72170, 936, 61316, 171086,
    56082, 1016, 49676, 130865, 91215, 135960, 6965, 80236, 91587, 6692, 19888, 72277, 86504, 772,
    15549, 72095, 14944, 5859, 153256, 6088, 39619, 147789, 51005, 67694, 56068, 59617, 153597,
    72215, 51152, 19951, 150056, 34538, 196802, 72197, 6746, 38911, 46493, 5946, 56190, 101522,
    49265, 67917, 25892, 39089, 31780, 46479, 896, 80531, 136561, 60550, 34691, 14580, 82029,
    178181, 111684, 7633, 40175, 129566, 72392, 18919, 163063, 145809, 32890, 140734, 51634,
    77029, 187453, 25318, 27027, 72644, 18130, 40287, 47389, 68836, 141544, 70801, 67878, 69171,
    143804, 3247, 126114, 153299, 98879, 128188, 47624, 102490, 67337, 111896, 124706, 141717,
    87336, 162769, 96129, 144444, 111569, 125820, 154552, 40496, 51594, 131312, 114838, 7337,
    8302, 40542, 32878, 30160, 108996, 125019, 121833, 194023, 119766, 15636, 97778, 77005,
    178541, 34924, 134767, 137092, 124676, 118867, 30944, 24451, 169036, 15150, 166449, 169055,
    145901, 77078, 87799, 57072, 57318, 23020, 115789, 68919, 150749, 51753, 143769, 143717, 9181,
    2643, 77403, 2099, 77117, 80332, 105734, 9299, 145953, 54988, 137532, 118242, 128170, 131822,
    93136, 30388, 85254, 174918, 33327, 90617, 102516, 47678, 24049, 135229, 2392, 70842, 7273,
    90644, 131193, 125911, 124220, 79339, 62150, 1523, 103394, 98677, 40330, 56793, 112236, 35422,
    121326, 41152, 27160, 51848, 8125, 131843, 56499, 49907, 174059, 127447, 73570, 122318,
    139938, 55035, 97827, 82588, 114707, 96096, 63773, 145057, 9413, 15469, 15481, 15939, 9616,
    51514, 159568, 22193, 137575, 71074, 24836, 24140, 56369, 53431, 40974, 1894, 102308, 179508,
    150657, 64298, 102442, 134810, 82097, 35645, 27536, 121570, 151025, 166757, 87920, 175789,
    94901, 213435, 145183, 145195, 60233, 169251, 193559, 95936, 142325, 194446, 207467, 202305,
    211192, 27889, 106416, 88271, 102736, 158462, 191143, 57776, 169386, 132431, 216932, 153410,
    48327, 24094, 88372, 169465, 28030, 43262, 218920, 43467, 3921, 74091, 138314, 169532, 60800,
    83336, 80603, 217643, 112732, 168413, 168042, 154058, 85286, 86904, 93859, 169644, 145225,
    220891, 126644, 4610, 169653, 104894, 169667, 172532, 214622, 43955, 128884, 91479, 117069,
    58191, 169682, 74498, 169747, 151778, 141337, 202171, 50111, 128934, 103483, 28651, 169834,
    178232, 161349, 83701, 162217, 217886, 115045, 88936, 94067, 156513, 96250, 151898, 100197,
    167301, 11801, 152130, 48726, 202414, 81021, 144012, 144883, 28787, 167434, 191042, 100307,
    184820, 170031, 96236, 170053, 134674, 79759, 136794, 170089, 170111, 165077, 170143, 124906,
    18552, 170172, 29060, 94492, 16629, 205899, 194930, 201335, 58866, 100529, 16681, 170262,
    107916, 176966, 143123, 95209, 86660, 75716, 173129, 84271, 199415, 170282, 173166, 133679,
    174303, 144305, 65214, 111115, 113486, 160880, 167584, 149926, 148925, 170400, 170422, 66827,
    133822, 119444, 203260, 129313, 139792, 65357, 164496, 54164, 170453, 181554, 118707, 161038,
    89804, 120724, 170479, 194228, 218622, 65676, 173946, 152803, 139857, 170948, 208209, 203676,
    117868]
private theorem eq56c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [84762, 170501, 71800, 183297, 218198, 100992, 170524, 108632, 214701, 101090, 181227, 84913,
    89937, 17028, 122621, 170566, 38641, 128064, 212901, 215444, 203304, 13448, 161081, 113721,
    29676, 124501, 68490, 45976, 91557, 181597]
private theorem eq56c450 : m56c0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [161521, 19511, 29830, 25504, 17205, 17229, 31532, 25477, 54197, 76475, 297, 78109, 136490,
    49640, 121744, 31670, 141148, 97337, 134216, 17724, 94638, 90773, 49463, 72036, 127404, 25646,
    14398, 173981, 34594, 59636, 25618, 25649, 161577, 118981, 731, 34578, 34128, 55939, 61128,
    96538, 158038, 94690, 76703, 31956, 63103, 134788, 62951, 21619, 76582, 95450, 23620, 90786,
    17462, 162251, 79206, 171055, 78159, 68692, 34656, 23567, 403, 25688, 25800, 196635, 60468,
    101237, 150037, 14253, 66073, 134407, 23595, 5916, 50928, 81815, 70918, 18850, 34496, 31087,
    47684, 97444, 97486, 171094, 114059, 15032, 161795, 90077, 46303, 68778, 97545, 134849, 17398,
    31933, 96548, 33592, 150070, 92601, 47728, 20516, 90921, 174413, 114818, 72582, 18154, 137187,
    145433, 122234, 51729, 68024, 97016, 135872, 140105, 85131, 69237, 96372, 144526, 64312,
    86254, 55448, 164831, 91643, 92638, 59652, 137121, 63138, 47277, 77945, 105620, 161510,
    153789, 141741, 126131, 46844, 17781, 14709, 103950, 147906, 128396, 134374, 105308, 25302,
    72623, 22358, 85036, 77267, 119178, 105481, 7120, 130565, 35993, 135708, 63519, 119885,
    219762, 41318, 82323, 15321, 71766, 41338, 119205, 150865, 40799, 118184, 101627, 71034,
    20899, 188310, 59810, 149588, 171183, 14874, 26904, 9378, 64251, 73827, 158061, 56932, 60099,
    112084, 90689, 131620, 150695, 174096, 73605, 2290, 55800, 17982, 130815, 19742, 840, 188914,
    166547, 85859, 72521, 51579, 7679, 2419, 131221, 126964, 86192, 150363, 90942, 96639, 101569,
    26353, 153870, 121802, 72422, 166723, 101774, 7054, 162897, 62433, 20598, 171148, 98176,
    114741, 201366, 140502, 154380, 47860, 145027, 56811, 41133, 41755, 35425, 139399, 67268,
    119869, 23025, 25336, 187437, 122993, 42205, 131507, 8107, 71022, 26867, 119968, 32199,
    141948, 8794, 140432, 155840, 171212, 60091, 73868, 91698, 15411, 130279, 98438, 111604,
    154639, 104707, 145087, 49968, 170841, 54442, 35653, 168878, 203525, 142149, 27640, 204318,
    187633, 169288, 172223, 198755, 126393, 223281, 42907, 171251, 42958, 202326, 114340, 112429,
    99599, 172267, 116415, 132396, 208001, 220926, 4013, 217764, 148541, 109607, 202373, 144611,
    170876, 207009, 102813, 116978, 198624, 159165, 172591, 16402, 141384, 123586, 185377, 95068,
    221590, 194779, 170884, 75202, 160630, 178351, 161437, 16563, 160726, 91443, 211436, 205648,
    221980, 125198, 18563, 173097, 177933, 124380, 86483, 104403, 94552, 136374, 81097, 221259,
    179127, 144700, 59211, 12722, 170819, 12776, 70479, 196773, 170933, 45580, 189649, 220221,
    29500, 152836, 213782, 118946, 207377, 13140, 181338, 157308, 214253, 202794]
private theorem eq57 : m56 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [17147, 32681, 140016, 19373, 19536, 5560, 139295, 31271, 17097, 52503, 60698, 19501, 23796,
    46216, 153171, 266, 50330, 92139, 17378, 124173, 620, 154937, 159356, 97289, 103369, 46234,
    25428, 380, 111462, 46137, 1217, 34724, 90882, 125468, 31285, 127904, 111528, 92405, 81177,
    61306, 5992, 52836, 1574, 97422, 137051, 59716, 1502, 41010, 15679, 135680, 60024, 179503,
    105789, 22435, 39066, 139253, 59692, 112137, 2360, 131138, 140746, 92560, 85118, 98044,
    144101, 35171, 72571, 77044, 115637, 73178, 155486, 119835, 1964, 40774, 150921, 200829,
    51935, 69326, 171186, 14900, 18309, 142035, 47138, 136203, 169094, 30440, 71233, 146504,
    93463, 209246, 36893, 4020, 36910, 118309, 160198, 33100, 28568, 186981, 107516, 196222,
    117331, 44853, 185666, 44916, 171647, 210098, 171811, 94580, 29471, 171660, 152849, 168255,
    13222, 153022, 113677, 201196]
private theorem eq58 : m57 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [33654, 32681, 17362, 21904, 5759, 19501, 153171, 25525, 620, 55876, 94711, 97289, 154937,
    34724, 17626, 17282, 92139, 380, 159356, 17378, 111462, 90882, 25428, 46137, 111552, 111528,
    46542, 137068, 127904, 137051, 159427, 81177, 49662, 103770, 13982, 55892, 176690, 119731,
    78322, 92405, 35171, 135681, 47459, 111596, 97690, 14277, 5809, 1574, 1275, 54072, 59692,
    2360, 56576, 7582, 145972, 161735, 47313, 46693, 145418, 72571, 77044, 155486, 148711, 153821,
    61799, 20969, 200829, 51935, 114755, 153242, 26943, 120145, 169094, 30440, 73644, 203011,
    129672, 173622, 209246, 36893, 146748, 154778, 28568, 83933, 185666, 16656, 210098, 219266,
    171811, 94580, 113517, 113604, 168255, 147756, 113677]
private theorem eq59 : m57 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 18 20 m59 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [5489]
private theorem eq60 : m57 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [5489]
private theorem eq61 : m57 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [33654, 18716, 32681, 17110, 25148, 19507, 21904, 54197, 97337, 76648, 5759, 103674, 23796,
    141148, 78109, 25525, 49640, 81177, 17282, 92139, 25646, 97492, 127404, 55876, 21619, 173981,
    97289, 25776, 76582, 34128, 55892, 171669, 161766, 31956, 97535, 122223, 134258, 94711,
    137051, 79206, 68692, 34656, 137068, 134216, 5809, 13982, 1275, 158038, 111552, 119155, 97486,
    68025, 97544, 1170, 17398, 105212, 47684, 17462, 33592, 50928, 14270, 161795, 22358, 135681,
    35462, 49925, 2286, 95865, 15977, 97690, 78159, 49662, 63103, 134857, 66073, 134342, 150070,
    49691, 135207, 46844, 102067, 119731, 14709, 78332, 134374, 121802, 159445, 35171, 128456,
    17809, 77265, 122879, 2554, 148711, 57116, 20810, 54405, 26904, 47970, 27263, 73831, 55008,
    158061, 98427, 73887, 26929, 101658, 103868, 150695, 145087, 120145, 69078, 49968, 87761,
    183533, 22028, 136012, 92601, 59652, 118153, 105417, 162946, 85859, 77945, 122817, 130260,
    51579, 126131, 161735, 162926, 47313, 46693, 145418, 167994, 24412, 72422, 85036, 121811,
    99021, 59770, 52855, 47084, 56811, 1911, 9544, 113989, 129863, 119859, 103540, 149588, 114755,
    60091, 153242, 155707, 111604, 8185, 130294, 23118, 48082, 203525, 135378, 42473, 202511,
    120193, 171749, 182001, 93495, 119325, 132488, 171760, 28041, 171807, 88553, 151605, 146748,
    154778, 109607, 74148, 167049, 163769, 167175, 173658, 48552, 48589, 168730, 175170, 222562,
    83933, 107574, 195697, 12245, 219266, 215365, 177933, 86447, 86483, 133651, 81097, 221259,
    12645, 144700, 59211, 108209, 192910, 13140, 113604, 167644, 19331, 108566, 220936, 202794,
    122023, 65800, 17044, 108730, 104546, 171855, 175433, 168805, 153552]
private theorem eq62 : m56 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [161521, 25477, 153171, 81760, 76475, 17724, 17229, 94638, 136490, 17205, 25618, 111462, 97444,
    118981, 55939, 17378, 17626, 25800, 171094, 90773, 72036, 25688, 196635, 620, 127904, 111528,
    97016, 18850, 134788, 34578, 62951, 94690, 164831, 59692, 47728, 129569, 105308, 23648,
    122234, 51729, 85131, 14874, 9378, 86254, 55800, 80274, 56029, 59845, 46542, 70918, 26081,
    5916, 23620, 115564, 137121, 114059, 63138, 56576, 72521, 141741, 7679, 126964, 86192, 90942,
    128396, 101774, 53274, 80781, 162511, 17827, 62433, 77044, 119178, 18154, 137187, 114741,
    145628, 21764, 145433, 135708, 140105, 114015, 171183, 8794, 50520, 130279, 98438, 136838,
    52579, 51533, 169094, 2290, 64513, 173622, 172267, 209246, 36893, 48451, 60963, 202373, 88891,
    168671, 175104, 172645, 160630, 167411, 125198, 185666, 173052, 18563, 16656, 190432, 12776,
    207377]
private theorem eq63 : m62 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [19397, 18790, 17251, 153171, 81760, 76475, 25477, 5652, 150267, 29748, 52816, 17491, 25618,
    167900, 17378, 144148, 25800, 17626, 61893, 178, 5973, 67773, 181609, 31464, 52503, 26081,
    72036, 31640, 25688, 620, 53234, 145628, 154937, 46542, 14157, 31046, 19631, 54535, 196635,
    19777, 63138, 71714, 129569, 86210, 162511, 23648, 119178, 21764, 122234, 188274, 51729,
    97016, 48056, 86254, 169094, 55800, 80274, 31917, 56029, 59845, 150037, 51197, 134788, 31792,
    164831, 7020, 114059, 56576, 102016, 7679, 147988, 126964, 86192, 101774, 17827, 17669,
    191755, 15654, 217041, 135164, 135708, 22785, 60044, 155634, 80358, 51934, 25353, 15897,
    98438, 150685, 136838, 80591, 3266, 188173, 110784, 149441, 217836, 173622, 209246, 217146,
    88891, 168671, 175104, 172645, 167411, 147055, 220520, 185666, 94569, 133690, 202213, 84441,
    12776, 103163, 113654, 168322]
private theorem eq64 : m62 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 18 20 m64 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [5489]
private theorem eq65 : m62 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [5489]
private theorem eq66 : m62 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [5489]
private theorem eq67 : m56 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [5489]
private theorem eq68 : m56 ||| fastAccum 4845 maskTab 14 pool (4, 1, 2) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (4,1,2) (7,-8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (4,1,2) (5,-8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (4,1,2) (3,-8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (4,1,2) (1,-2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-4,-3) (1,0,1) R09.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-4,-1) (1,0,1) R09.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-8,7) (1,0,1) R09.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-8,5) (1,0,1) R09.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-8,5) (1,0,1) R09.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-8,7) (1,0,1) R09.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-4,3) (1,0,1) R09.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-8,3) (1,0,1) R09.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-8,1) (1,0,1) R09.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-8,1) (1,0,1) R09.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-8,3) (1,0,1) R09.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-4,1) (1,0,1) R09.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-4,1) (1,0,1) R09.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (4,1,2) (-3,-4,3) (1,0,1) R09.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 19 dirs17 dirs19 (4,1,2) (-1,-2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 19 dirs17 dirs19 (4,1,2) (0,-1,0) (1,0,1) R09.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 19 dirs17 dirs19 (4,1,2) (0,-1,0) (1,0,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo1.R09.NegY
