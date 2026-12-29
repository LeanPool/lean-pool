/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R03Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R03.PosX
/-- Packed bitset 0 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask0 : Nat := sunMask% [
  "fff12f64f5e6fff5a020f135f5f9bd22ffb202f120g12/20f12401f1282ff326ffffff4cff64f0f13050f1",
  "f0aafbfbc4ff64bffabf23ff2f6ffeefa2f23f33fb3f22f23f33f33g13/22ff2f22f3ffa2f2ffffffffbaf",
  "f2ff2f22f73fb3f66f6efb2ff2ffff46fc4f466fff6e474f47557fd7544f4744ef566g12/64f5644cf46c6",
  "ff666ffffff4cf464fff47fddfdff66f6e6ffffff0ff820g15/83111f93507f87803f920g12/bff9ad01f9",
  "a823faf219fd2009f820f1f86051f83023faaf83ff223ff26f22f66faffeef66f67fbbfbff22faff22f36g",
  "13/3ff37f22f2ff2ffa6f26ffff2afa6ff2f26f7ff27f33f3ffa2ff6faff224f5f6feaff6e4ffffffb1ff3",
  "5a5f234aff324g12/a1f324a1f22cffffffa5f724bff23cf1f224f1f275a3f2a6a1ff24ffffff48f5a34ff",
  "4ad68f23359f93d48f0314eff2g13/68ff2548f2296af223f8f52168ff2ffcf46d5af039ffffffc9ff21df",
  "fdb919f53f1ffdb139f5351ffd3f9bfdb91bf533g12/39f53d3bf73b3ff73319f53119f733f9f53159f531",
  "ffffff99fff10ff02013f5330fffa064f47511f93500f03802f162g12/20f1f400f06822f2a202f5245bf1",
  "31f4f12154f13062f2f280ff31bff9f971ff333fffb531f93f31f9b533f9f1fbf931g12/31f93531f97933",
  "fb3331fd31b9fd31f1f93171fd3933fbb3b1ff31affa22a2fe2fafffe2a2fa3fb3fb37ffffffa2fb22g12/",
  "a2ffe6affa6aa2fa62a2ff2aaafa22fffa62f2feb2a2faa2a2ff222ffff74cfff70ffff1ffffffb9fffffc",
  "fff58afff1g12/39fffd0ffff9fbfffb08ffff08fff1f8ffff59fff13afffbffffff0ff62f02f62f0ff6f4",
  "22fa3313fb35f2f23006f320g13/2f3a40fff2b2ff2a2ffffff0af220faf220f2f23432f2a282ff202ff0f",
  "022f6f2aff4f021f0f13ff9f520f0f432f3f2g12/64f5f4ffffff33f3f3fff5f0a8f0f0f1f1f174fff666f",
  "7f6a0fff00ff02100ff2fffffaf20f03199f9bd00f13f03f130g18/00f02affffff00f520fffffff2fa225",
  "0f03222f2a288ffa82ff23233f762fff6a2f3f233ffffff33f377f3f3f2g12/abf32623f22a23f322f3f73",
  "26bf222f3f22273f3b2a3f2a2a3fff26ff66f32f6222ff6aaaefabb33fb372fff7f22f3f2g12/22f3affff",
  "fff23f22222f7232af222f6f6e673f333aafaafa2fff28ff8aa08f4320ff4a228f133f9f93709f0324af12",
  "2g12/29f36f08f06a2af6220ff5a208f023fff4227af2362ff2af88ff222ff62222f622ffffff22f2b33bf",
  "b37ffffff22f332g12/22f36662f22e22f232f2f7226eff66f6f6e67af27222f2a2afff6f8ff6a800f6aa0",
  "ff7a864f67dd9fbfd80f2f802ff28g12/20fb2c08f22a2af22f00f7a808f2a8f0ff6852f33862f2aa82ff2",
  "a0ff02420f5260ff4af28f03df9f9bd20ff3402f12cg18/00f03da2f22f00f524fffffff8f8ac50f034f2f",
  "2a791ff35cfffec0ff622ffffff2ff6311ffff50ffa310ff320g12/2ff32c0ff2a83ff333fffffffffaa8f",
  "ffe665ff6342ff2f28fff2f9ff8aa8ffcabffffffbff8fb9df9bf8cfcfaaef9aag12/acf9ae8cfcaeaffaa",
  "afcfdaa8ff8aafcf8eag12/cfffee3ff22035f7b32ff4a020f03131f9f520f13022f120g12/20f12420f03",
  "823f22228f520f8f061f1ff20f0f03026f6a2f1ff35"]

/-- Packed bitset 1 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask1 : Nat := sunMask% [
  "fff12f64f566fff5a020f135f1f93522ff3202f120g12/20f12401f1282ff326ffffff4cff64f0f13050f1",
  "f0aafbfbc4ff64bffabf23ff2f6ff6ef22f23f33fb3f22f23f33f33g13/22ff2f22f3ff22f2ffffffff3af",
  "f2ff2f22f73f33f66f6efb2ff2ffff46f44f466fff6e474f47557fd7544f47446f566g12/64f56444f46c6",
  "ff666ffffff4cf464fff47fddfdff66f6e6ffffff0ff820g15/83111f93503f83003f920g12/bff9ad01f9",
  "2823faf211fd2009f820f1f86051f83023faaf83ff223ff26f22f66faffeef66f67fbbfbff22f2ff22f36g",
  "13/3ff37f22f2ff2ff26f22f7ff2af26ff2f26f7ff27f33f3ffa2ff6faff224b1f6f6aff6a4ffffffb1fb3",
  "5a1f234aff324g12/a1f324a1f22cffffffa1f724bff234f1f224f1f275a3f2a6a1ff24ffffff48f5234ff",
  "4a568f23359f93548f0314aff2g13/68ff2548f2296af223f8f52168ff2ffcf4655af031ffffffc9ff219f",
  "fdb919f5371ff5b139f5351ffd3f9bfdb91bf533g12/39f5353bf73b3ff73319f53119f733f9f53159f531",
  "ffffff99fff10ff02013f5330fffa064f47511f93500f03002f122g12/20f1f400f02822f22202f5241bf1",
  "31f0f12150f13022f2f280ff31bff9b931ff333fffb531f93f31f93533f9f1f3f931g12/31f93531f93933",
  "fb3331fd3139f931f1f93171f93133fbb3b1ff31affa22a2fe2fafffa2a2fa3fb3fb37ffffffa2fb22g12/",
  "a2ff26affa2aa2fa62a2ff22aafa22fffa62f2fa32a2faa2a2ff222ffff74cfff70ffff1ffffff39fffffc",
  "fff50afff1g12/39fff50ffff9fbfff308ffff08fff1f8ffff59fff13afff3ffffff0ff22f02f62f0ff6f4",
  "22f23313fb35f2f23002f320g13/2f3240fff2b2ff222ffffff0af220f2f220f2f23432f2a282ff202ff0f",
  "022f6f22ff4f021f0f13ff9f520f0f432f3f2g12/64f5f4ffffff33f3f3fff5f028f0f0f1f1f174fff666f",
  "7f6a0fff00ff02100ff2fffffaf20f03199f9bd00f13f03f130g18/00f02affffff00f520fffffff2f2225",
  "0f03222f2a288ffa82ff23233f722fff6a2f3f233ffffff33f337f3f3f2g12/23f32623f22a23f322f3f73",
  "22bf222f3f22273f33223f2a2a3fff26ff66f32f6222ff6a2aafabb33fb372fff3f22f3f2g12/22f32ffff",
  "fff23f22222f7232af222f6f66673f333aafaafa2fff28ff8aa08f4320ff4a228f133f9f93709f0320af12",
  "2g12/29f32f08f06a2af2220ff52208f023fff0227af2362ff2af88ff222ff22222f622ffffff22f23333f",
  "b37ffffff22f332g12/22f32622f22e22f232f2f7226eff66f6f66672f27222f2a2afff6f0ff22800f62a0",
  "ff7a864f67d99fbfd00f2f802ff28g12/20f32c00f22a22f22f00f72808f228f0ff6852f33822f2aa82ff2",
  "a0ff02420f5260ff4af20f035f9f9bd20ff3402f124g18/00f03d22f22f00f524fffffff8f8ac50f034f2f",
  "2a791ff35cfffec0ff622ffffff2ff2311ffbf50ff2310ff320g12/2ff3240ff2283ff333fffffffffaa8f",
  "ff6665ff2342ff2f28fff2f9ff8aa8ffcabffffffbff8fb9df9bf8cf8faaef9aag12/acf9ae8cf8aeaffaa",
  "afcfdaa8ff8aafcf8eag12/cfffee3ff22031f7332ff4a020f03131f9f520f13022f120g12/20f12420f03",
  "823f22220f520f8f061f1ff20f0f03022f2a2f1ff35"]

/-- Packed bitset 2 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask2 : Nat := sunMask% [
  "g15/dff70f1fffffffff7ffffd3g16/ecfdffd1f1ffeffbffffffffcdfffff2f1fff2f3ffeafbffccg10/2",
  "bffffeffeffa2f3ffb3fbffffffffb3f3g14/26ffff33f3ffa2f2g15/7fbfffffbff76feffb3g10/e6f6f6",
  "fff6f474fcf557fdf557f5f5dff5g14/76f7fe5df5ff7ff7f6ffffff5dfdf7fff7fffffdff66f6f7g33/df",
  "5f7fffef7fdg17/dfffdfdfdf7fff6fffffffdfcf6fffcfcf5fcfcfffffff7fff6ffffffbafefffffeff66",
  "f6ffbbfbff66ffffb3fbg14/3ff3ff33fbffaffaff77ffffbbfafff2f2fffff2ffbbfbffa2g13/efefffef",
  "fffffffbffffdeffffcbffbg14/bffbfdg18/bffffefffafefffafdaffafefffffeffffff7bf7f3ffffff7",
  "bf3f379fdfd5dfdf7dg23/7df7fd7bfff3ffffff7bfffffffdfdg12/d9g10/1df5ff5ffdf579fff51ffdff",
  "dffdfdfff5g20/3bf7fbbff7f3ffffff19fff3fbf7f3f9f7f1ffffff99fff3ffffff1ff5ff9fffff6ff4f5",
  "5ffdf56ff7fedff1g14/2ff1ff5ff5fd3ffff30fffff5ff9f3fff3f1fff1f46ff2f2dffff7ffffff7ffff3",
  "7ffff57fffff3ffff57ffff5g18/3ffffdfffff93fffff3g10/3fffff1fffff93ffff3g12/aafeffaffff6",
  "e6feg14/b3g16/aefff6bffbfba2faf2a7ffffebfefffffef7f3fff3a2faf2a2fff2ffffff4cfff70ffff5",
  "ffffffb9fffffcfff59g17/bdfffd5ffff9fffffb09ffff2bfff3fafffff9fff13ffffbg12/e6f6ff7ff6f",
  "f6efeff7ffffffefffff7f7g15/6f7g20/6ffefffef6fff6f6ff76f6fff7g10/aafefbffffffa9f8f9ffff",
  "ffeefdfdbbfbg14/effdfdffffffbbfbfbffffffe9f8fbfffffffcg11/afffbffffff51g10/eafcfdfffff",
  "f5dfffff3f7g20/59f5ffffffff43g11/2fef7f0f4f662f6f6c9fffeffffff33f7f3fffffffbfbfbffffff",
  "77f7f7g18/bffbff33f3fb33f3f3f3ffff7bfff3f7f7f7f3fbf3b3f3f3f3fff3ffffffb2f6f6bff7ffaffa",
  "ffb3fbf7ffffffb3f3g14/a6f3ffffffffa3f2ffe3ffffabfaf6f7f6fef7f7f7eaffffabg10/bbf7f3dff7",
  "f7fff1f3f9f9ffddf5f7g18/bffbffddfdffbff7f3dfffff99fdfbfff5fbfbf3f7g30/22f2f33bfbf7ffff",
  "ffb3f3g14/a6fbf773g11/3ffff6ffff7f6f6f7fafafb23faf3g12/00f7ff0ff7ff64f7ffd9fbffc4f7ffd",
  "bg16/24fbff19f3ff2affff89ffff29fbfff2fffff2f3ffeaf3ffc2g10/60fffe0ffcffa8f8fdfbffff6cf",
  "ff4dffdg20/11f9fdb2ffff01g11/efcfcf1f8fffbfbf7bbfff7ffffff2ff6f6ffffff2ff6f77ffff76fff",
  "f7g21/3fe3ff3ff3ff3f7g11/efffef6fff6f62ffff6ag26/8ffddffffdcfdffbff9g15/ef9g11/efffdff",
  "ff9ff9fffef8g14/dg11/3fffff3ffdff3ffbff3ff9ff7ffdffbffdg14/3ff9ff3ff9ff3fffff3ffffffff",
  "dg14/7g11/"]

/-- Packed bitset 3 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask3 : Nat := sunMask% [
  "g37/3g16/eeg10/effbffffffffeffffff2fbg14/eeg11/bg28/b3g16/3fffffbbfbg21/7fbfffffbg21/6",
  "feg14/77ffff77fff7g18/7eg10/7g76/eg45/efffffefeg13/7fffeg24/bg11/b7g22/bg24/6g17/7g15/",
  "eg12/bfffffeffffebg17/bg28/efffbfeg17/eg11/7g12/7fffff7ffff7g42/7g89/bbfffbbg11/7ffff3",
  "fffffffbfffbffffffbbfffbg24/7fffff6ffffeg18/2ffbffffffff3g11/7ffbf3fffbf3fffbg25/7g12/",
  "7g29/3g10/bg17/3g11/bg21/eg26/b3g16/aeffffbffbfbaffaffffffffeffefffffffffbfffbffffffa2",
  "fffbg223/eg22/eeffffbg17/eg11/bffbffffffffeg36/bg29/bg23/bg11/bg11/afefffbg11/bg11/3ff",
  "f7g18/77fff7g18/bffbffbbfbfb33fbffffffff7ffff3fffffffbg11/3fffbfffffffffef6g13/7g40/ab",
  "fefff3ffffeffef6f7fefeg12/abg15/bg77/bfbg40/7ffbffffffffb3g16/eefbg15/3ffffeffffff6fef",
  "7fbfbfbg19/ag22/e6fffffbg16/aeg10/2afffffbffff6ffffff2g16/e6g11/efffeg23/6g31/efffff7g",
  "11/efefefffbg25/6g18/6ffff7g21/bfebfffff3ffbg13/efffff6g12/eg137/3ffbff7fffffbg17/3ffb",
  "ffbffbff3g41/"]

/-- Packed bitset 4 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask4 : Nat := sunMask% [
  "g15/dg39/eg29/efffffef3fffffffffdg19/effffffffbbg41/af2g32/bbg147/eg35/6fffffffffdfeff",
  "fffeg17/6fffffffafffffffeffffffffbbg43/eff7ffffffffeg11/6ffffffffabg15/efffeffffffffbf",
  "fffdeffffcg47/efffefefffag21/bfffbg13/9fdfdddffffdg30/bfffbg15/dfdg27/7g61/3g11/bfffff",
  "ffff7f7ffffffbbfff3g30/eg35/7ffff3ffffffdffffbfffffdfffff5g11/7g24/bg47/bg52/6g37/efff",
  "6g12/afffffeffefffffffffbfff3ffffffabfff2fffffffcfffffffff5fffffff9fffffdfff5g19/dfffd",
  "g11/bfbfffffffffbfefffffbfff1g19/eg23/eg23/eg22/eg12/eg27/bg47/dfffffffffbfbfffffffffb",
  "fbfffffffeg15/bg30/dg41/5g14/efffff6f7ffffffcdfffeg115/afffeg43/eg11/bf6fffbfffffffefe",
  "fffefeg12/bbg13/7f3g15/dg41/7f7fffffffffdfbfffdfffff7f7g129/7g17/bffcfffffdg29/6fffff9",
  "fffffeg36/cfffefffcg14/eefff6g31/effff0dg11/efcfcfffcffffffffbffff7fffffffff7g56/7ff3g",
  "17/efffff6ffffffffag140/dg38/7fffff7ffffffffdg26/"]

/-- Packed bitset 5 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask5 : Nat := sunMask% [
  "g36/d3g16/ecfffff7fdffeg11/dffffff2fbfffffbfffeffffccg16/effeffffffffb3fbg35/bffa2fag1",
  "5/7fbfffffbfff7ffffbbg141/7fffffef7g19/dfffdfdfdg15/df7fffdfcfffdfdfffffff7fffefffffff",
  "ag16/bbg10/b7g23/3ffffbg30/bffffb3g13/efefffeffffffffbg10/cbg17/bffbg29/bfefffffdfffff",
  "eg131/7g43/bfffbbffff7ffffff7ffff3fbfffffffff7ffffffbbfffbg30/7ffffedg17/6fffffdfffff3",
  "ffff30fffff5ffff3fffff1fffff5ffffffdg16/37ffff5ffffff3ffff57g23/3g10/93fffffbg10/3ffff",
  "f1g11/bg15/effeffff6g19/3g16/eefff6fffbffffffffeg18/bfff3f2faf2e2fffafffffffcffff0ffff",
  "dffffffb9fffffcfffd9g17/bdfffdfffff9ffffff09ffff7ffffbfafffffbfffdfffffbg145/efffffbg1",
  "9/dfdfffffffffbg11/bg21/ag65/dg25/ef7fffffffffefefdfffefffffff3fff3g18/77fff7g18/bffbf",
  "ffbfffb73fbf3g11/3fffffffbfffff3fbf3f7g13/ef6bg41/befbffffffffb3fafffbg11/7fefefffff7f",
  "affffbbg15/bg71/bfffffbg42/3bfbf7ffffffb3g16/aefbf7f7g11/bfffffffff7f6fef7fbfbfbg36/df",
  "fbffdfffffdg17/ag11/6g11/7g20/bg15/cfffe0ffcg14/7cfff4g24/d5fdfdbeffff0dg11/efcfcfffdf",
  "ffffff7bg16/6g17/7g27/bfeg11/7g17/6g11/6g31/dg29/ef9g23/9fffef9g32/3g11/3fffff7fffffbg",
  "20/dfffff9ff3fffff3g35/"]

/-- Packed bitset 6 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask6 : Nat := sunMask% [
  "g19/bg71/bg22/2g11/bbfbg32/6eg63/6g42/7g11/7g76/eg47/efffefeg17/6ffffffbg11/7fffffbg29",
  "/7g14/effffffffbffefffffefffffeffffffffag16/eg12/bfffffeffffeg42/bffffefffffefffag13/e",
  "ffffff7ffff3ffffff7ffbg13/7g30/7g47/3g11/7ffff7g42/bg11/bffffbg18/bbfff3ffffff3g23/eff",
  "ffeg18/6g11/3g28/eg11/7g18/7fffffbg10/7g18/7g28/bg11/bg66/eefff7g21/efffffefffbfffbfff",
  "fffabfff3g237/bg32/eg11/bffbffffffffeffbfffffffffeg103/efffffefeg138/bfffffbffbg38/abf",
  "efffbffffaffefefffefeg12/abg10/bg71/bg12/bg130/ag23/eg23/6eg10/2afffffbffffeffffffefff",
  "ffag37/bg44/beg17/efefefffaffffffffbffff7ffffff3g23/eg35/3ffbg32/ag119/7g11/7g47/7g41/"]

/-- Packed bitset 7 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask7 : Nat := sunMask% [
  "ffff3ffdffeg52/d6g26/3f9fffbfbg14/2ffffffffeefffffffbbffbg34/bfffff2g21/3ffbff7ffffb3f",
  "feg112/d75g25/7fd7cg25/7fffef7fff6fdfff7fdfdfefffffffffdfdfffffff7ff66fff77fabffeffffe",
  "efffffffbbfffffffeff67ff6g20/bfffffffeef3ffffffbg13/6fff7f7ffa3ff6ffff7bff7fffffff6e7f",
  "fffffbbffbff7fff6ffffeg20/3ffag12/7fffebefffffff3f6fff3f2b6g31/9fbbdddfcfdg25/bfba9fbf",
  "fabfbffbde9ffbg41/bg11/bg34/73bg17/bfffffffff777ffffffbffff39fffbd1fffb3ffffbg13/dffff",
  "f4fffeg25/7fffb3ffffffdfffbbg10/bg12/7fffffbg10/bfffffffbg40/bffffffb9fffff9ffbg11/bbf",
  "fffbbffffffbffbffffffafffffe6g54/afffafeffefefffffff3ffb3f3ffb3a3ff62fffff7fdfffffffff",
  "7fffffffbfffffdfff5fffff5g23/dfffffbg11/bfffffffbfff1g19/7ff7g22/efff7ff6g40/effffffff",
  "f7fe7ffffffff7fffffffffdfffffbg57/bfffffffffdfbfbg23/bg16/eg13/d5f57fcfff7cg19/dfeefff",
  "ffff5ffff5g13/7ff77fff6f6ddg118/33ff3fffffbg19/77fffeg24/73f2bf7bff3ffbfbbbg13/bfbffbb",
  "fffeg10/bbfffcaefffffffff9ffffff7effff66g21/2fffff6f6fffffffff9fbfffffffff2f7fff2ag115",
  "/9ff7b9g27/6ffdfffecg21/66f7ff7af1fffafdffefefffffffff739fffeaaffff7a5ffff561fffffffcf",
  "ffffffffbfffff7fff647fffcg19/9fdfdfbfefff9fff5g13/3fcfdf3fff7fffff7ffffff2fff27g24/7g2",
  "6/6ag17/bg10/6f7fffff7afff7f9fffbg19/dffffffdg41/dffffdfffbg19/dfffff3ffbff35g16/b9f9f",
  "ff5ffff7g24/9g10/39fffffbfdg15/7fffff1ffff"]

/-- Packed bitset 8 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask8 : Nat := sunMask% [
  "g63/dg29/bfffbfbg23/effffffffbbg37/bg27/bg10/bbg147/eg37/dfffffffdg33/bfffffffefffffff",
  "fbbg10/eg24/bg10/7g20/6ffffffffabg19/6ffffffffbg10/6g57/efffff2f6g31/9fbfdfffeg31/dg10",
  "5/7fbg17/bfffffffff7f7ffffffbffff3ffffff9ffff3g18/dfffffcg41/dffffbg23/7g24/bg47/bg52/",
  "6g54/ag18/bfff3fbfff3abfff2fffffffdg17/bfffffdfff5g29/dg17/bfffffffbfff1g45/eg59/eg25/",
  "bg69/bfbg23/bg30/dff5ffcg24/dg10/5g22/7fff6f6ddg118/bbg65/bg23/bffffbbg15/bg23/eg47/bf",
  "ffffffff7f7fff7g149/6ffdg35/9g20/7fbfffffafffffaffffffe9fffffffcfffffffffbfffffffff7eg",
  "24/9fdfdfffffff9g17/bfcfffbfffffffff7ffffffag56/7g29/7ffffffffag29/dffffffdg41/dffffdg",
  "23/dg32/dg44/7ffffffffdg26/"]

/-- Packed bitset 9 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask9 : Nat := sunMask% [
  "fffffffdg55/deg28/bfffbfbg23/effffffffbbffbg34/bg27/bffbfffffffbbg145/dfdg45/dg11/dfdg",
  "19/bffefffffefffffffbbg35/bg40/bbg19/eefffffffbbffbg11/eg20/bffag17/bffffffffbfefffbfa",
  "feg31/dfffdddfcg30/eg59/bg11/bg35/bbg17/bg18/bffffbffffff9ffffbg24/dg41/dffffbg40/bfff",
  "ffffbg47/bfffffffffbg11/bg23/afffffeeg54/bfffag14/bffbbfbffffbbfffafffffffdg17/bfffffd",
  "fffdg29/dg17/bfffffffbfff9g45/effffffeg52/eg25/bg95/bg30/ddfdffdffffcg19/dfeefffffffdg",
  "26/efedg186/bfffffffbfbg13/bfbg23/eeg46/eg29/eg155/effdfffecg21/effffffff9fffag17/b9ff",
  "fefffffffag118/ag52/eag28/eg38/dffffffdg41/dffffdfffbg19/dg11/bdg16/bdfdfffdg40/bdg34/"]

/-- Packed bitset 10 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask10 : Nat := sunMask% [
  "fff7g27/eg23/4fffff7f5g27/6f3fffafbfffcffffbffbffffffffeffeffffffff33fbfffeg28/7ff3g27",
  "/3fbfff7f7ffbbg112/5ffff5g18/7ffff77ffffeg21/dfdddfdfdg12/dffdfffffffff7fdfcfffffff7ff",
  "f6fffffffag16/bbg10/e6g16/7ffffff3g10/6g24/7ffffa2ffffbff3f7f5f6fefff6ffffffffb3fff5f5",
  "fff4effff5g13/5f7f6f1f7ffffffffbdfffffffbfffffffffbf6f5f3f2f6g123/7fffffff3g42/7bf7fbg",
  "17/bfffffffff7f7ffffffbbfff31ff7f1fff5ff8g17/5ffffccg17/6ff5f65ff5f9g12/dffdfbg11/8fff",
  "efffffff5bffbffffffffbg11/bff9g29/dfffff9ffffffffbffffffffdg17/bffffffffbffbfffffeffaf",
  "fff2g18/e7fff6g12/effffefffbffffffffabg17/3fff3f3fbf3a3fff27ffff7fcfff70ffff9ffffffb9f",
  "ffffdfff5ceg17/dfffd7ffff9ffffff09fffffffffbfffffffbfff1fafffbg13/7ffff4ffff4ffffff53f",
  "ff5fefffcd7fff4g13/6fff45g17/dg12/2fff4f6fffffffff4fffbfbfff7f3g15/bf7f6fffff7fff7g15/",
  "5f5g21/bfbfffffffefff7fffffff2fff1g24/ddfdfd57ffffd7fffdg18/ddg10/4dg17/7f6f6f7f6f6cdf",
  "ffcg111/7fff3f7f3bffffbg37/7f7g14/bbfffffffbfbg13/bfbffb3fff3bffffffff7f3bg16/77ffff7f",
  "ffff7g18/7ff7ffffffffbg10/bfffffffff7f7g12/3ff7f3fafefbg12/3bfbf7ffffffe6fff7g12/e6f7f",
  "777f7fffffffffbg17/afaf3ffffffefffff9ff7f9fff7fbg15/bffdfffffcffffcg12/effffc5ff7fffff",
  "fff1fffffdg20/3fafffffa5ffffff4fdfe0ffcfffffffffdfdfd7cfff4e6fffeg18/5dfdfdffffff2dg17",
  "/6fcfff7fff7bffff7fffffffff6g19/7g11/6g15/7fefff7g17/bfbfffffffff6f6fffff2ffffffbffbff",
  "fffcg14/ddffffddfffffeg19/dg20/dg23/dg12/5ffff3g11/35fdff75fffff7g17/5f5fffff1ffffffff",
  "3dg23/7f7fff7ffff"]

/-- Packed bitset 11 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask11 : Nat := sunMask% [
  "g55/cfffff7f5g33/afbfffdg16/effeffffffff33fbg32/7ff3g33/7ffffbbg141/7fffffeg21/dfdddfd",
  "fdg12/dffdg21/7fffefffffffag16/bbg10/e6g23/7g35/7ffffb3g13/efefffeffffffffbg10/ceg64/e",
  "g123/7fffffff7g65/bg18/bbfffbg12/9g17/7ffffecg17/6fffff5ffff9g17/bg48/bg92/effeffff6g1",
  "8/e7g25/bg33/7fffff3fffafffffffcffff0ffffdffffffb9g10/ceg17/dfffd7ffff9g17/bg17/bg13/7",
  "ffffcg11/57g10/d7g17/6g22/dg18/6g67/dg23/bg21/ag34/57fffff7g22/ddg35/7f6feddfffeg115/7",
  "f7f7bg42/7g41/bfbffbbg33/77g101/3bfbf7ffffffe6g16/e6f7f777f7g53/7fbg15/bffdfffffcg17/e",
  "ffffc7ff7g35/3fag123/6g47/7fefff7g19/bg17/ag15/cg14/ddffffdffffffeg19/dg44/dg12/5ffff3",
  "g11/37ffff75fffff7g17/dfdfffff9g33/7fffff7ffff"]

/-- Packed bitset 12 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask12 : Nat := sunMask% [
  "g63/dg33/bfbg20/effeffffffffbbg34/7ffbg27/bfffff7ffffbbg190/dffdg11/dfdfffffff7g11/bg1",
  "6/bbg10/e7g23/bg10/7g24/7ffffb3g11/5fffefff6ffffffffbbfffffdfffdeg24/1g10/bdfffffffbff",
  "fffffffbf6fff3f2f6g131/bg65/bg11/7ffffffbffffbg12/8g23/cg23/dffff9g17/bg36/bg11/bg47/b",
  "g47/affff2g23/7g30/ag18/bfff3f3fff7b3fffafffffffdg23/dfffdg29/dfffffff9fffffffffbfffff",
  "ffbfff1g24/cg11/dg11/dg23/dg17/dg16/7g23/bg69/bfbg23/bg228/bffffbg54/bbfffffffffbg13/b",
  "fbffbbg45/7g18/7ff7g29/7f7g131/bg18/dfffffcffffcg18/5ff7ffffffff1fffffdg20/7fffffffag1",
  "71/7g19/bfffffffff6g38/dfffffddg70/dg12/5ffff3g11/bdfdfff7g40/3dg23/7fffff7ffff"]

/-- Packed bitset 13 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask13 : Nat := sunMask% [
  "g63/dg35/bg20/effeffffffff3bfbg32/7ff3g35/7ffbbg117/5g75/dg21/7g11/ag16/bbg35/7g35/7ff",
  "ffb2fffffff3f7fdf6fffff6ffffffffbbfffffdfffcg45/bg17/7f6g131/bg65/bg18/bbfffbg12/9g22/",
  "eg24/dffff9g17/bg24/bffbg20/bff9g35/9g17/dg29/bfffffeffeffff2g45/bg39/3fffa7ffffffcg52",
  "/7ffff9g17/bg36/cg11/dg35/5g17/dg32/bfffff7f7g15/bg53/bg21/ag232/bg84/bfbffbbg112/3fff",
  "f3fbfffbg12/3bfbf7g31/7f7g44/9ffff9fff7fbg18/dg29/7ff7g14/dg20/7g125/6g53/7g17/bfbg17/",
  "eg30/dfffffddg70/dg17/3g11/35fdfff7g31/1g33/7fffff7ffff"]

/-- Packed bitset 14 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask14 : Nat := sunMask% [
  "g63/5g27/6f3fffafbfffdg16/effeffffffffbbg34/7ffbg27/3fffff7ffffbbg147/eg45/dg11/dfdfff",
  "ffff7fff6fffffffag16/bbg10/e6g23/bg10/7g29/a3g13/efefff6ffffffffbffffdfffff4g57/efffff",
  "2f6g123/7g50/7ff7fbg17/bfffffffff7f7ffffffbffff3g12/9g23/cg23/5ffffdg12/dffffbg11/9g11",
  "/7g12/bg11/bg47/bg44/effeffff6g54/eg18/3fff3f3fff3e3fff2fffffffcg17/bfffffdfff5g29/dff",
  "fffff9fffffffffbfffffffbfff1g19/7ffffdg11/dffffffeffffd7g22/dg17/dg12/6fffff6g21/bg69/",
  "bfbfffffffeg15/bg30/d7ffffdg23/ddg10/5g18/7fef7f7f6f6cdfffeg115/3f7f7bg59/bbfffffffbg1",
  "5/bfbffbbg15/bg23/7g27/7g19/bfffffffff7f7g129/7fbg24/cg23/5ff7ffffffff9g26/7fafffffaff",
  "fffff4fffe0ffcg15/cfff4eg23/7g11/2dg17/7fcfffffff7fffff7fffffffff6g53/7g29/6f7fffff6g3",
  "0/dffffffdfffffeg40/dg23/dg17/7g14/dg44/7g35/"]

/-- Packed bitset 15 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask15 : Nat := sunMask% [
  "604ffff14f8f60e1cffc65cff6f3af714f8f7f4fffe46fcf6c458fecf5cf77f59f6041cfffffff65f19ff0",
  "418f7f51ffe2618fe8dfcf284a88f8cc89a460c0f8408022f2f2244fa03041b02461c0644cc4ffffff3751",
  "b9604f93ffffff215090a0f092bbd9f9626cc03052e8a24a80fffffff775d5f84080e2f082f17f91b04190",
  "a464c0a24481ae62efb551f1e04082ffffffa15090a040a0bb51f1aae888a052c8654ed4f54cc4656cc4fd",
  "4cd46ffcc46f4fccffffff7f6cc4f5ccf46d4cf575ddd5edccceffffff6d5cf4e54cc47f5df5676cc5655e",
  "cc226faafaefaaf36feafaefaeaafffefbffbf326ffe266fee226faaffffffb77fbf6f7faafffffff37fba",
  "a67faa7f7ffb226fbbb37fffa8ca88fcccdcfffffff8c888a8f8afacdf88b8c998aef8cca8cc88afdac8ff",
  "ffffe8c88affffffa9f898aaeaeabbdff9eeedccfcdeccg108/ecce8af44f8ae064c2f84c86ffffff215f8",
  "2304592ffffff2044822eefe23557b36f468affffff2554f2a8cc8a3b55f32f6c822056fa2f4aafff44af3",
  "f71ffff51f52ff1a02f6ffa3f41b02f60e12f44e02f40e23f51bf6f4fa2ffffff2f50b0aff0a03f51f52f6",
  "0a02f52e8fa6bf1f247f16675f5fb6ff122f1f1224fff3a41f12661f1a2c5f12f41f13751f16241f3fffff",
  "f2355f1a2c1f1fb51ff37f1f12273f9a8eafcf9ccf8296af0fccef4g12/306fff2478ffffffff2c48f0355",
  "9f16049f2ffffff215af1ffffff3b5df1226af064fefc644eddf456892860c9fc44cd20f089246f8db8e99",
  "f7d73d921448bacc8c9755599f4418bffffff215099a042893b51f92260892052c9655fdff44fd664ffd6f",
  "c5fd664fff6e44fd6744fff646fd6644fd6fcffd6755fd7646fd6ffffffe57fd6fc4fd67f5ff7666fd6f67",
  "ffea8cafcf0f484a8e8ccf951bd20f084644fc43041943ff1d5226fe72e40c4f55f9f75519fffffff2372b",
  "6a040953b51f56664fff8dadc715f91f0449ffffffffacc8860f480604f9071559f6f66e2715597fef4f07",
  "55591g12/615490e044807b55f162748860f6cc236ab2f366a2a362f6ffe6e62ff3f2677fe6fffffff7f2e",
  "22366b2afeaeabfffbb6363a2ffffff2f7fb2ffffff7b73f32362a2effaeae2eac4f6e6c4aaebdcffeb8ef",
  "2ff84ffffffb3f39da6f6c4ffffffaeeac4bff395e3e28fffffffabfefce7e6c4bbf3f5a2e384a2f2ccb9d",
  "f99fddd99b9fddffddd99b9fd99b9dff9f9dd99ffffffb9ddf9bddfd9bddfdff9dd9bffffffb9fd99b9dd9",
  "bbbfffbbbff99ffffff22efa2f3fff3fffffffae2b222f3a232efaf32f3b2aeeffa22e6e22ee2e277f7f7g",
  "12/23ffb2a2e2a2bbfbf32fe2a2e2f2ea22db80f05580207fc0fcd5c6acf988645ff47251902471d4285d8",
  "0ac59c43d5191605f8fffffff2551f2f05180ffffff2af1806273ea6c6ecffc64802460c0fce8a8adfcf83",
  "57f913661b02660c0b5f591ace0c075f5d5e46183ffffff3f719fa464c03f71f92e60883f73fba8ca84f2c",
  "480a0e0c0f8d084f0f28062efa274ddf424e0c030c4902dc0c0b5d5f970c082ffffff21d0f0afc090fbd1f",
  "122efa2a0f2c8f04a80f044af2070f0ff4080b1f391a24f807041912560cff044f02c40c03773b36444c6g",
  "12/a040f03bd1f1aae8886f53c830faa8f0d48a20f0c8f87f8c22f2aa205f88f2519864f4cc20549a2c50c",
  "d3f519960548affffff21d09db171993b55f9227fc82052c8"]

/-- Packed bitset 16 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask16 : Nat := sunMask% [
  "604bfff14f8f6061cffc45cff2f3af714f8f7f4fff646fcf60458f6cf1cf75f19f60418fffffff61f19ff0",
  "418f7b51ff62618fe8dbcf204a80f8cc892060c0f8408022f2f2204f803041902461c06444c4ffffff3551",
  "91604f93ffffff215090a0f092bbd9f92260803052c8a04a80fffffff575d5f84080a0f080b15f91b04190",
  "a460c0a04481ae62efb551f1e04082ffffffa15090a04080bb51f1aae888a052c8654ed4f54cc4656cc4fd",
  "4cd46ffcc46f4fc4ffffff7f6cc4f54cf46d4cf5755dd5edccceffffff655cd4e54cc47f5df5676cc5655e",
  "cc226faafaefaaf36feafaefaaaafffafbffbf326ffa266fea226faaffffff377fbf6f7faafffffff37fba",
  "a27faa3f7ffb226fbb337ffba8ca88fcccdcfffffff8c888a8f88fa8df88b8c998acf8c8a8cc88afd8c8ff",
  "ffffe8c88affffffa9f898aaeaaabbdff9eeedccfcdeccg108/a8ce8af04f822064c2f84482ffffff215f8",
  "2304592ffffff2044822e6fe23555936f4482ffffff2154f2a8cc8a3b55f32f64822056fa2f4aafff44af3",
  "f71ffff51b12ff1a02f6ff23f41b02f60e12f44a02f40e23f51bf6f4fa2ffffff2f50b0aff0a03f51f12f6",
  "0a02f52e8f24bf1f245f16675f5fb4ff122f1f1224fff3241f12661f12245f12f41f13751f16241f3fffff",
  "f2351f1a241f1fb51ff33f1f12253f9a8caf8f9ccf82168f0fc4cf4g12/304fff2478ffffffff2c48f0355",
  "9f16049f2ffffff2158f1ffffff3b59f12268f064fefc644eddf054892060c9fc44cd20f089204f89b8c99",
  "f3571d9214489acc8c9355199f0418bffffff215099a040893b51f92260892052c9655fdff44fd664ffd6f",
  "c5fd664fff6644fd6744fdf646fd6644fd6fcffd6755fd7644fd6ffffff655fd6f44fd67f5ff7666fd6f67",
  "ffea8cafcf0f484a8e8ccf9519520f084644fc43041943ff1d5226fa72c40c4f55f9f71519fffffff2372b",
  "6a040953b51f56664fff8dadc715f91f0449ffffffff8cc8860f480604f9071559f6f66e2715591fcf4f07",
  "55591g12/615490e044807b55f162748060f6c8236ab2f366a22362f2ff66e62ff3f2677fe6fffffff7f2e",
  "22366b2afeaeabfffbb6363a2ffffff2f7fb2ffffff3b73f32362a2affaeaa2ea84f6e6c4aaebdcffeb8cf",
  "2ff84ffffffb3f395a6f2c4ffffffaee2c4b7f395e3e28fffffffabfafce7e6c4bbf3f5a2e384a2f2ccb9d",
  "f99f9dd99b9fddff9dd99b9fd99b9dff9b9dd99ffffffb9ddf9bdddd9bddf9ff9dd9bffffffb9dd99b9dd9",
  "bbbfffbbbfd99ffffff22efa2f3fff3fffffffae2b222f3a232efaf32f3b2aeeffa22e6a22ee2e277f7f7g",
  "12/23ffb2a2e2a23bf3f32fe2a222f2ea205b80f05580207fc0fc55c4a8f988645ff43051902471d020558",
  "02c51c0355191605f8fffffff2151f2f05180ffffff22f1802273ea646ecff464802460c0fce888adf8f83",
  "57f913461902460c03575912c60c07575d5646183ffffff3f719fa460803f71f12660803f73fb20ca80f0c",
  "48020e0c0f8d080f0f08022efa274d5d424e0c030c4902dc0c035d1f170c082ffffff21d0f0afc090fbd1f",
  "122efa220d2c8f04a80f0448f2070f0ff408031f191204f803041912560cff044f02c40c03773b36444c6g",
  "12/a040f03b51f1aae8882f53c830fa88f0548820f0c8f85f8822f2aa205f8830519864f4cc20549a2c50c",
  "93f519960508affffff215099b151993b51f9227f882052c8"]

/-- Packed bitset 17 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask17 : Nat := sunMask% [
  "ffffffffeg13/dfffffffffdfdfffffffff6fffffdfdg11/dfffdg13/dg15/7fffffdfdffeffefffefeg11",
  "/eef6fef7f66feefffff7ff6fe6f6eeeeg26/7ffff7g14/e6ff7fffffffcdg21/eeefdfffdffffffffefcc",
  "ffdfddffefeffffffffddfdg15/ceeg14/ddfcef7ffffffffeg23/eg68/7ffefffffeeffefeeg11/efefff",
  "eg19/e6feg17/eeffffffff7ffffe7fefffffffff6fffff7g12/ddg11/effffeefffffeffffddg10/edfff",
  "dfdfffffffffefcg11/dfffefefffffffffedefffdfcg110/cffceffefceg10/cefffffffdffdg14/ecg10",
  "/dfffffffecg12/7fedeeg14/c5g136/7fff7ff7ffffffff7ff7g35/7ff7g17/7fffffffcfffcfffcfeg11",
  "/eg13/7ffffff7cfffffffffcfffcfddffdfceffeffffffff5ff5g23/efeg20/eff6ffefff7feg14/77eg1",
  "8/efffffffff7ffff67eeg14/effefffffdfffcg13/dfffffffff5fdfffffffff6g17/dfdfffefdfffffff",
  "ff7fffff4g17/7ffffcfffffffcg15/6fee6f4cfecf7fdf7fffdf5f6ffeffecdfcfdfffffddg14/7ffdg16",
  "/cfffff5fff5fffddg12/efeffeef4cffcf7fddfffefe6f5fffffefdfcffdddg15/dfddffeg12/dfdfeffe",
  "eg29/7f77g16/77g58/6ffd4ffeedeg11/ef7fff7g10/dffffed4fffffffeefdcg26/eeg10/effffeffdef",
  "dfffdffdddg11/dffffffffddffdg13/ddffdfddfdffffffffddfdg11/dfffdg25/eg24/7f6effff7fffff",
  "fefffffeeeffeffeg24/7feeeeg11/eg11/dffffddg11/dfffffffff7fffffffdffffddfff7fdg10/ddg21",
  "/7g17/7g112/effefffffeeg11/ef6ffe6f6fffef7fff7fffff7f7g21/eg11/7g16/e6f7fffff6ffc5ffee",
  "eg11/cff7fff7f66fcdf7ffd7fffccff67efdfffdfdg10/dg14/66eg11/dfdff7fcg26/7fffffdfffff7g1",
  "1/5g13/dg44/"]

/-- Packed bitset 18 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask18 : Nat := sunMask% [
  "g22/dg21/efffffffdg11/dg33/7fffffdg139/eeg16/ccffffddg33/eeg18/eg112/eg18/eg25/e6feg27",
  "/7ffffeg12/7fffff7g12/ddg11/efffffefffffeffffddg10/edfffdfdg27/efefffffffffedffffdg134",
  "/eg25/eeg34/effeg15/7g136/7fff7ff7ffffffff7ff7g35/7g20/7g11/cfffdg13/eg20/7g14/dffdg17",
  "/7g26/eg22/effeffefff7feg15/7g29/7fffffffeg41/dfffffffff5fdg27/dfdg21/6g17/7g12/dg15/6",
  "ffe6fdffecf7fdf7g10/efffdg29/dg16/efffffffff5fffddg12/efffffefffffffffddfffffe6g15/ddg",
  "34/dfdfffffeg29/7g83/6g41/7g50/effffefffefffffffffdg22/dffdg17/dffdg55/eg26/7g12/effff",
  "ffeeg32/eeeeg105/7g17/7g115/eg20/6ffe6f7fffef7fff7fffff7g53/6g28/cfffffffff7fffffffdff",
  "fffcfff7eg34/7g17/7g28/7fffffdfffff7g11/dg58/"]

/-- Packed bitset 19 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask19 : Nat := sunMask% [
  "ff5g12/defffffefffffffff6g18/dffffffeffffdbg16/dffffefafffffffffefffffdfffff5ebg10/eef",
  "fffffff3fffffdcfag15/ceeffffffff757g16/7fbff7g11/36ffff95g113/5ef4g26/6feeg13/dfcfdff4",
  "ef5fdddfdg15/dfdffceeffffffff76ffff7fffeff7ffbfaffafffffeffffffefbfffffbffbff6fffeffff",
  "fffeefeffffffff77g17/7ffbffffaffffffff37ffff3fffffffebefffcg12/ecfbfdbffddfacfffdbcfff",
  "ffffcccfdffdefcg21/dbdfbfeefffffffffeffefffffeg119/bfffff3fffff7fffffffbffbbfbf7b7g38/",
  "77fbfbffbg14/b7ffbfffefffffdg17/dfffffffafffdg11/cfffffefefffdg19/9g29/9fff7f3fffff5ff",
  "fffffffdf5ff4ffffff5f7ffffffffcffdff47ffff5dfbg14/55f9fff7g11/7fbff7ff9fffefefffefffff",
  "ff2g19/2g17/eeff6ff7g20/bg19/6fffeff7ffffcf7fbfff7f9fffffff9ffffff6ffff8g11/dcffffddff",
  "dfd7ff9g14/7ffbff67g11/7fbffffffff5ffff4fffffffff6fffffff5fffffddffff5g11/cfffffcfff6f",
  "55g22/e4g11/6fffff7ffeffdffef2f7a7g11/dffffb5f7cfeff1f5b4fffffffeffefffd7f6g21/7bff3d7",
  "bg14/adffcg112/baf3f6e3g10/e6fffffff7g19/eg12/bbg16/bbg23/efffef6f7f6f7g11/eg32/eeg27/",
  "7e6fffffffffbeffffbfffeg112/b3f3fff3g13/bffb7fffffff2f7b7ffffffffeefffef6e7f7f7g21/ee6",
  "eg23/b9fff5bbfffff9ffffeefffdfdff5ffcffffbcfffffffffdedffdfecff55g16/55fbff57eg10/7faf",
  "f7g116/efff6ag11/eeffffbg12/efffffffffefffff6fefff7g17/7fbfffeg13/ag13/bfcag14/dfffffb",
  "dffff8f5bg14/cc6effff7bg20/af7fffffffffbefffffdg13/bg14/7fffffdfffff7ffbffffffffdfdfff",
  "d5fffff77bg16/7bff7ffbffffffff77ffff7ffff"]

/-- Packed bitset 20 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask20 : Nat := sunMask% [
  "g32/eg30/dg17/dg57/deg29/7g17/7g23/7g224/bfag15/efbfffffbfffffeg23/77g17/7ffbg14/7ffff",
  "7g13/dg25/efffdg41/dfffffeg10/effefffffeg131/7g11/bg44/7ffbfbg17/b7ffbg113/bfffff7g17/",
  "7ff6ffffffdg22/7dfbg14/7dfbg20/7ffffffffefffeg49/eg23/bg23/efffffffcg17/bffffff6ffffcg",
  "17/dfffdfd7ff9g14/7ffbff6g28/5g17/7fffffdfffffdg21/ef57g23/6g17/7ffefffffef2fff7g11/df",
  "fffffffeffff9fdg63/afffeg139/7g33/bg47/6f7fef7g11/eg32/eeg27/7eeg10/effffbfffeg113/bg3",
  "1/ag17/efefff7g23/eeeg25/9fffdfbg20/7ffdg27/dg16/7dffff7g17/7g116/eg17/eg35/eg41/eg15/",
  "cg29/dg58/eg34/7fffffdg53/7g22/"]

/-- Packed bitset 21 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask21 : Nat := sunMask% [
  "g63/dg34/eg12/eg11/efffffffffbfffffdeg30/7g157/5g53/5fdfdfdg15/dg21/7g11/bg17/bg35/7g3",
  "5/3fffff7fffffffefefffdg15/bfdfffdfffcg21/efcg21/dg19/eg131/3g65/bg19/bfffbfffeg31/eg2",
  "1/efeg23/bg51/dffffeg23/effffffdg17/dg29/efeg11/2g85/7fffefffffffdg17/9g29/dfffdfffff9",
  "g17/bg83/6g38/eg14/efff7f7g17/df7g25/7g23/7g21/afffcg113/af3f7f3g19/7g75/efffff7g91/bf",
  "ffffbg117/3f3fff3g43/efefff7g51/9fff7fbg47/cg21/7fbg15/7feg119/efff7g49/efff7g17/7fbg1",
  "7/eg31/dg107/7fffffdg23/dfffffff7g17/7g15/7fffff7ffff"]

/-- Packed bitset 22 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask22 : Nat := sunMask% [
  "ff5g13/eg15/7g25/effffdg17/dg22/dfffff5ebg10/eeg14/dcfag27/5g19/bg15/7fffff5g221/7ffbf",
  "bffbfffffeg14/bg29/77g20/bg14/7ffff7g13/dg18/bffdffaeg13/dfffffffefeg21/dbg18/eg131/bg",
  "17/bg45/7fbg19/b7ffbg140/4g17/dfffff5fffffdg48/efeg11/ag65/bg23/efffffffdfffbg37/ddfff",
  "fddffffd7ffbg17/bg26/5ffff5g17/7fffffddg26/ef55g47/dffeffffbg17/bfffcfeg21/d7g23/7g21/",
  "afffeg115/3f7fbg19/7g179/bg116/bbg49/efeeff7g50/bbfff5bbg20/7g30/dg17/5fbg20/7g116/eff",
  "f7bg17/bg28/7fefff7g17/7fbg17/eg16/bg47/efffffbg33/eg34/7fffffdg32/bg16/7g26/"]

/-- Packed bitset 23 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask23 : Nat := sunMask% [
  "g32/eg30/dg22/eg36/efffffffffbfffffdeg30/7g33/bfffff9g117/cg26/effeg20/eff5fdfdfdg15/d",
  "ffffeg10/7effff7fffefffffffag17/bg11/6g23/7g35/3fffff3fffffffffefffeg25/cg23/dg27/eg10",
  "/effeg131/7g21/7g41/7fbfbg17/bfffbfffffffffdg25/efffdg19/eg23/bg51/dg11/5g17/7fffffdg1",
  "7/5g17/7g13/efffefffffff6g19/3g45/bg19/7fffefffffffcfffffffffdfffffff9g11/ag17/dfffdff",
  "fff9g17/bg17/bg13/5fffffffff6fffffff5fffffdfffff7g17/dfff6g26/eg11/eg14/efff7f7g19/7ef",
  "fff3f5g17/7f6g21/7fff3g17/afffeg139/7g33/bg17/bg31/7f7f7g85/bfffffbg117/3g19/bfff7ffff",
  "fff6f7g15/ef7f7f7f7g21/eeeg25/9fff7fbfffffdg17/cg23/cfff7g17/7fbg15/7fag119/efff7g47/7",
  "fefff7g17/7fbg17/ag15/eg15/dg11/efdg16/eg28/eg47/7fffffdfffff7g17/dfffffff7g17/7fff7g1",
  "1/7g10/"]

/-- Packed bitset 24 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask24 : Nat := sunMask% [
  "ff5fffffdfbfffeg35/dfbg10/dg17/dg16/7fffffdfffff5ebbfffffff7f6eaffffeef6f7f7f54faaffff",
  "f3fffffffc4ee7ffffffffdffbg14/77bff4feg10/6ff6fb5ffbfffebbg22/eefffffbg15/eabfffeeffff",
  "ffbg21/eeg18/eg110/7ffbfbffbff3ffeffffffefffffffbg17/e6feg11/bg15/7ffff6ffafffffffff7f",
  "fff77g12/dg12/eefeffaffddfaafbfdbbfffffff8feebffdg24/dbffbefefffffffffeffeffdffeg111/e",
  "faffffffff66effffff6ffffffff7ffbg13/a66f3g26/77fffaffeg14/b7ffbg113/bfbfffffef7fffffff",
  "ffef7f7fb6ffffbf5f3fffffffafffbfffffffffdfbg14/75fffaf7g11/7f7fffffffffefefffffbfffffa",
  "fffff6g35/effddfbg14/dg26/efffffffddfbbfaefebffffeffeffafff6feffbffbffffffff94ffffddff",
  "ffdffbbg14/5fbfff6fag21/5g10/6fffefffffff6fff6f75g26/effdg22/e4g14/6ff7ffeffdefef9fdbf",
  "fbg11/6f7a6fd4feffbf5b7fffffffaffeffed6g22/77fff5d7bfffffffffeffffag119/bfffbf7f7g11/7",
  "f7f7g32/bbg45/efefffffffaeg40/efeeg26/7e6efffffffffeffffafffeg112/bbg25/7efeffbffbg10/",
  "ee3fefeeg23/bffeeeeg23/bbfffdbbg16/bfff7fffffffbbg10/bbfffffffffdfbg15/5ffff7g17/7g121",
  "/bff7f7feffffe6f7f7a6f7ffaefffff7fffffffff7f7fff7fffdg19/7fffff7g13/6f5ffffffffbfffffb",
  "ffff6ffffffeffff7bfffefeffff5bg17/efffffbg22/7g10/eg22/7g11/7fffffdg19/7g29/5fff5f7g20",
  "/"]

/-- Packed bitset 25 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask25 : Nat := sunMask% [
  "ff7g49/bg45/7fffffdfffff7eg19/efefff7fd5ffafffff3fffffffdg12/dffbg14/7ffffcfeg10/6ff6f",
  "f5ffbfffebbg22/eefffffbg16/bbg11/bg21/eeg18/eg110/7ffbffffbg12/eg25/eefeg11/bg15/7ffff",
  "effefffffffff7fffff7g12/dg12/efffffaffddfaffffdfffffffffdfeffffdg29/efefffffffffefffff",
  "dg134/eg11/bg13/aeg29/7ffffeffeg14/b7ffbg113/bg23/7ff7ffffffff7g11/bg11/bg14/7g20/7fff",
  "ffffffefefffffbg11/eg38/ddfbg14/dg26/eg10/bg11/effeffafff7fffffffbg23/bg15/7fbfffffeg2",
  "1/7g29/5g29/dg23/4g17/7ffffffefefffdbg14/6ffe6fddfeffbfdb7g10/efffdg23/7ffff5dg16/ag14",
  "1/7f7g32/bbg45/efeg79/7g12/effffbfffeg139/7g20/eg32/eeeeg29/bbg16/bfff7fffffffbbg10/bb",
  "fffffffffdfbg20/7g17/7g121/bg11/eef7ffa6f7fffefffff7g59/6f7ffffffffbfffffbg11/eg17/bg2",
  "3/bg33/eg34/7fffffdg76/"]

/-- Packed bitset 26 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask26 : Nat := sunMask% [
  "ff5g60/dg17/dg16/7fffffdfffff5ebg20/ef7fffddfaeg13/ddg11/dg17/7fbg15/6ffefb5g221/7ffbf",
  "bffbff3ffeffffffefffffffbg17/eefeg27/7fffffffafffffffff7ffff77g12/dg12/efffffaffddfag1",
  "4/8feffffdg24/dbffbffefffffffffeg152/bg17/bg26/77g21/b7ffbg113/bfbg17/effffff7g32/bg14",
  "/7ffffeg25/efeg11/ag89/efffffffdfffbg13/effffff7g16/9cffffddffffdfffbg20/6g23/5g22/7ff",
  "feffdg26/effdg23/6g23/dffefdfdbg14/7f7eefddfeg17/efffd7g23/7fff7f7bg14/ag119/bfffbf7f7",
  "g11/7fff7g79/efeg51/eg27/7e6g10/effffbfffeg112/bbg46/effefeeg26/eeeeg23/bbfffdbbg20/7g",
  "19/bbfffffffffdg17/5ffff7g17/7g121/bg11/eeffffaeg71/eg16/bffff6g11/7bg29/efffffbg22/7g",
  "10/eg22/7g11/7fffffdg49/7fff7g22/"]

/-- Packed bitset 27 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask27 : Nat := sunMask% [
  "ff7g95/7fffffdfffff7ebbg19/efff7fddfaag13/d7ff7ffffffffdg17/7fbffefeg10/6ff6ff5ffbg218",
  "/7ffbffffbg38/e6feg11/bg15/7fffffffefffffffff7fffff7g12/dg18/affddfag14/cfeefffdg24/db",
  "fffffefffffffffefffffdg114/efeg26/7ffbg14/6eg28/7g22/b7ffbg113/bg19/eg39/bg19/eg25/efe",
  "g56/ddfbg41/eg10/bbg13/effafff7g16/96ffffddffffdffbg15/5fbfff6feg21/7g28/75g29/dg22/e4",
  "g14/eg11/efffdg15/7ffeefddfeg17/efffdg23/7ffff7dg16/ag123/bg19/7g32/bbg47/eg79/7efefff",
  "ffffffeffffbfffeg160/eg32/eeeeg29/bbg16/bfff7g19/bbfffffffffdg22/7g17/7g139/ag72/6g16/",
  "bg53/bg33/eg34/7fffffdg49/dg26/"]

/-- Packed bitset 28 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask28 : Nat := sunMask% [
  "ff7g49/bg45/7fffffdfffff7ebg17/effefffffdcfag14/cceefffffffffdg17/7fbg15/6fffff5g221/7",
  "ffbffffbg12/efffffffbg17/eefeg27/7fffffffefffffffff7fffff7g12/dg12/efffffaffddfaffffdb",
  "ffffffffdfeffffdg24/dbfffffefffffffffefffffdg146/bg44/7g22/b7ffbg113/bg23/7ff7ffffffff",
  "7g11/bg11/bg14/7g20/7fffffffffefeg53/effddfbg41/eg11/bg13/effefff7g16/bg30/7fffff7feg2",
  "1/7g29/5g29/dg23/4g17/7ffffffffefffdbg14/6ffa6fdcfeffbfdb7g10/efffdg28/7dg16/ag143/7g3",
  "2/bbg45/efeg79/7eeg10/effffbfffeg112/bbg31/bffbg10/eebfeffeg26/eeeeg28/dbbg20/7fffffff",
  "bg11/bbfffffffffdg17/dffff7g17/7g121/bg11/eeffffa6g11/7g59/6g16/bg11/eg17/bg23/bg33/eg",
  "34/7fffffdg49/dg26/"]

/-- Packed bitset 29 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask29 : Nat := sunMask% [
  "79g17/cfdfffffffff5ffffffefffe46fffffffffecfdfffffdffeg11/6ffdfff2fdffff7fffff7fffecff",
  "ff2efffffeeg12/eff26feff266fffbfefff666g15/b77fff666fffffffff6f7fffb7g10/6ffeffbf7ffff",
  "afff3g19/6fef2f37ff1ffffffe46ff4ffffffbe6fffb57ff9e26ef2g12/b3fff9fb7g11/7eff6ffff4g13",
  "/dfdf47ffdf46f6ffeffffffffeffcffffff6d6dfdfdfdfdg12/6ffdffefedfcff7dfd6f6fffe77ffe2aff",
  "fbfaeffafffffffbfffeeefffefbffffbaefffff7g15/bf7fff6ffffaffffffff7ffaaefffaff7ffb2f6ff",
  "bfbffffaffffcffedfeg12/affeffaffffcbffdffeffffcffffffbffffdffffffffeffefffffffffcfcfff",
  "ffefffffdefedfcfffefeg109/cfffefceffefffffff9fff6ffffff3ffff2g24/bd7ffbff6efeffffff7f7",
  "ef3baecfafbfff3ffffffb97efa3ffffffffdg11/dff2ffdf82feffabfedff6fefffffffff2fedfebfffff",
  "6ffffaffffff6ffcf8affff8fffdfd6feffafffefefffff9fffff3g11/53ffdf12fefffffedff6feffffff",
  "fff3f6dffbf7df9g12/6f7df3affdffff7dff3ffff1af7ffba8fffcf9ecfffffffffcfef4g12/b1efff757",
  "fffffffff2ceffcbffdf96f6ff2ffffff6ffef1fffffffb7ff32f7ef0e7fefe6efffffcg16/2dfffdfc6ff",
  "db8efff7ffffdffffffbdfffdfd7ff9fd7ffbffffff7f7ffbaaeff9fb7ffd3f6ff9ffffff6dfffffceg10/",
  "cffff6cfffffdfffffcefff6ceg16/dfffffcefffffffffeffffffeefffffffff6feffffeffffa8fffef0f",
  "cf6fffffff9fdfda4fcf4e6eff4b0edg14/afedfcf7fffff5g10/effef6ffecf5fffff7fffffffafefef9f",
  "ff1f0eg10/afcf8fcfcf8f06ffff3g17/efffeff7dfbg14/7cf1f2eef3fb7dfbff7cf8f8fefeg24/3ffff3",
  "777ff7g18/bfffffbffffb737ff3ffffff7f7ff3fffffffb7g14/beafff6f6eef6g11/ef6g16/eefff6fff",
  "fffaeeffeffffffe7eeffffffffeffefee7eefefbfff7efefffa2fffeb9fffffdfdfbfffffffffdf9fdfdf",
  "9b9fff9f9fdg21/dfffff9fffbfffffffffdffbbfdfbfbg16/aafffbg13/afefb37fff332ffffb2ffffeee",
  "fffffffffaefffff7g16/6ffff3f6eef7fbfffb2feef3f3ffffabfffff1fdfffffffffdfdffbdfdffff7ff",
  "ffbfdff657fffffffffad7dffbd7dff6b7fffffffff6f7dfff3fdffffffff2ffdffe37ffffcfffffcfffef",
  "ffffffcfcfcfdfcfffdfff5fffdfff6fff5fffffffdfffdf5fdfdf4fff7fffffffffdfffefcfcfffdfffff",
  "dfdfffffffefff6f6fff2fffffffefff6f7fff76efff2f6g16/2ffffef7ffff77fff6g11/2effff6ffffff",
  "2ffff2a6fffffcfffffdfdg11/cfff5fffff66ffff4edfff56g10/dedfff7fffff57g16/6fefffffdffffe",
  "cffff7fff3dfffff5g11/dffff37ffff35fffff7fdff77g10/3fffffbffdff75g13/dffb7fdffffffff3ff",
  "fffbfffff"]

/-- Packed bitset 30 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask30 : Nat := sunMask% [
  "g54/effdfffffdffeg41/bg23/37g35/7ffffe6g10/7ffffff7g10/effeffbg40/dg19/efffffdfffdg42/",
  "effffcg21/dfdfffffeg18/effdfdfdfdfdg15/dfffffffdffffffeffffff7fffe2ffffffag29/eg28/6g2",
  "9/bffffffbffffaffffefffffeg12/bg10/cg18/bffffdg29/effffffeffffefffffeg127/bfff7g54/7ff",
  "ff3g18/bbfffb3ffffffffdg20/7ffffefffdg14/2ffdffffffff6ffffaffffff7ffffbg17/bg11/9fffff",
  "3g12/3ffff57g23/3g10/9g17/3g12/bffffbbffffbeffffefffefffffffffeg17/3g16/eefffefffffbg3",
  "0/effefff7fffefffffffcg16/bdfffffffffdg18/bdfffdfffff9fffffbg11/bfag10/bffffbg121/2fff",
  "7fffffff9fffdfffff7f6fffff2g19/dfdg23/7fffffdg13/afffffffffdg13/efffdfdfdfdg33/dg21/eg",
  "13/efefdfffeg30/77g22/bg10/b73fff3g11/3g33/ef6g54/e7feg15/7fefeffffffefffffbbfffebg10/",
  "bg11/bg47/bg17/bg18/affffbg13/afffb3ffff7fffffff2g16/aefffff7g16/7ffff3f6feg20/affffff",
  "ffdg17/dg26/affdfffffdff6g11/7ffdg139/efffffeg47/eg29/eg11/eg15/dg15/dg11/efdg15/dfdg2",
  "7/eg29/5g11/dffff37fffffdfffff7g16/3ffffffffdff77g17/7g22/"]

/-- Packed bitset 31 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask31 : Nat := sunMask% [
  "g98/7g34/7fffff66g47/7ffff7g18/7ffffffffbg25/bfff9g19/eeffffffffbfffffbg17/dg23/7g26/6",
  "ffeg20/6g41/6ffff7fffefffffbfefffeg11/efffffffbg39/affffffff7ffbfefffeffffffff7g18/dg2",
  "9/dg49/effffffffeffefffffeg131/7g11/bg44/7ffbg19/b7ffbg113/bfffffbg17/3ffeg32/bg14/7ff",
  "bg17/7ff7ffffffffefffeg27/3g17/efffefffffbffeffag11/bg14/7ffff7fffefffffffeg24/7ffffbg",
  "33/bffffffff7ffbfeg29/cg23/dfffffdg23/dfffffeg17/eeg28/cfdg15/7fff7f6effff1fdg16/edg31",
  "/dg13/afffefffff3g17/bfffffbf37ffff3g25/dfbg37/bg33/3f7g33/bfbg45/6fefefeg11/eg31/eeg2",
  "8/7eefeffffffffeffffafffeg11/bg11/bg47/bg41/bg17/bfffff3fffffff3g17/eg29/eeeg15/3g13/d",
  "g22/7g30/dg16/7g23/7g116/6fffffeg11/6fffff7fffffeg23/eg11/eg17/eg11/6g31/7fffff76ffff7",
  "g19/dg27/6g18/7g28/7fffffdfffff7g25/dg44/"]

/-- Packed bitset 32 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask32 : Nat := sunMask% [
  "ffffff33f337fffffff7ff3733f33bf3f33333f33f33ff3733f33f77f777bbfbbb3bf3bffbfbfbfffff733",
  "f33333f333ffffff33f773ffffff2af3fafeffe63ff333g12/33f33f33ff33a6f26a66f666aafaaaffffff",
  "f6ffa26efff622f222aafaaaffffff22f332ffffff22f726f2f6a6ffffff33f7ff22f626g12/2af62e66f6",
  "6eaafeae33f73ffbffffeefefe2bf626affeafffffff22f73ffffffff2f3a3f3f3f7f7f333f3fbfbf6f667",
  "f7f33fffff77f2f22bf6f6f7fafaabf2f22ffafaebfefff7f2f223fff2b3fffffff2ff33ffffff2ff32fff",
  "faaf3ff33faffaaf2ff22f3ff33f3fff3f3ff22f6ff66faffaaffff66ffff2af6ffeff2ff22f2ff22fffff",
  "ff2ff3ffffffff76ff66f6f6e6ffffbb22fa2b22f22233f33f33fff322f22a66ff66aafaaafff26fffffff",
  "6ffff622f3fa23fa22fffffff2f732ffffff22f322f2f6ae37f33322f22b2ff22277ff7f33ff3322f22af6",
  "ff66fafaaa6ff22ff2f2a26ffef6aafaaeg12/aafbbeffffffb2f7a3fffeaf77f7b3ffffff32f6e7b3f7bf",
  "37ffb3f3f6fb76f7e7bafeabb2f7aff6f6e77ffef732fff332fea3ffffff32f7b3ffffffb2fb2efafaafb7",
  "fb37e6fe6fbbfb37b3fb3fffffffb2fa2ee6feeeeffeeea2ff2ffafaaeffffffa2faf6a2fa26ffffffb3fb",
  "37ffffff2ffbe2f2ffa637fb3323fa2bf2fa323bff3f33ff3f22fa2af7fe66aafbaa22fa2ff3ffb3fefef6",
  "2afe2226faaaffffff2ffb32ffffff22f3bffaf2f637f33326f23b2ff23fbbfbbff3ff3322f23a66f676ff",
  "ffff22f23ff6f2b26efeff22f2b226f233ffffff22f332g114/e6f76ffff6e737f3f3aafaab2af22337fb3",
  "f33ff333ff2fbffffffaeffabg12/6efef722f223a2f223ffffff32f3f3ffffffeefbaffefaffbffbbfbef",
  "bafaefaefbffbffffffffaeffafeefeefffffffbefbbffffbffeeg10/eeffafffffffaffbbfffffff23f32",
  "2ffffff77f333ffffff33f333b3f3bfbfffbb22fffaffffffaafbaafffffff2f3a26efeff22fa22f2f222f",
  "fffff2afb32ffffff33f322fff6f6fffbbbffffff23f362ffffff33ff3fabfaaae7f666abfaaa23f2aff3f",
  "2b26ffef623f22223fff2ffffff23f3b2g13/3f3b7bffbbf22f22f2af2f633f3ff33ff3f22f32effffffaf",
  "ffafaafeaff3f2f66efef622f26633f337ffffffaafbffffffff3efb2ffef2afbffbbfbbfaaf7ef23fffff",
  "ff3bff7fffffff7ef66ffefeef3ff22ffaf2af7efefffff2af3bf22ffffffffef77g16/3a637f33333f3bb",
  "22f32233f33f77ff7fffffffeefeeeffffff22f22ff2ffa2ffffffa2f222a2faf2ffffff22ff3fffffff22",
  "ff2ff2ffaf77ff7f62ff3f22ff2f33ff3f33ff3faaffbf66ff6fabffaf22ff2ffaffaf6effff22ff2f22ff",
  "2fffffff26g10/22f32afff6a67ff33b22ffab2ff2227ff77f33ff33a2f26affffffbafaaaaaffaff2f2a2",
  "6efef6e6f66633f3f3ffffff22f372ffffff32fb3fffffef37f33f2ff72f62f32f73f33f73ffbf26f33ff6",
  "f76faafbff22f3affafbffeeffff7ff36f2aff2fffffff22f37g115/3ffbf7fffae63fff776ffa6f2ffa6e",
  "3fff7fffff7f2ffefe6ffe67affaee2ffa6ffffae6fffef62ffa666ffae6fffffffffb77"]

/-- Packed bitset 33 in the quad geo2r03pos x certificate. -/
noncomputable def certificateQuadGeo2R03PosXMask33 : Nat := sunMask% [
  "ffffff33f337fffffff7ff3733f33bf3f33333f33f33ff3733f33f77f777bbfbbb3bf3bffbfbfb7ffff733",
  "f33333f333ffffff33f773ffffff22f3faf6ffe63ff333g12/33f33f33ff3326f26a66f666aafaaaffffff",
  "f6ffa26efff622f222aafaaaffffff22f332ffffff22f726f2f6a6ffffff33f7ff22f626g12/2af62e66f6",
  "6eaafeae33f73ffbffffeefefe2bf626affeafffffff22f73ffffffff2f3a3f3f3f7f7f333f3fbfbf6f667",
  "f7f33fffff77f2f22bf6f6f7fafaabf2f22ffafaebfefff7f2f223fff2b3fffffff2ff33ffffff2ff32fff",
  "faaf3ff33faffaaf2ff22f3ff33f3fff3f3ff22f6ff66faffaaffff66ffff2af6ffeff2ff22f2ff22fffff",
  "ff2ff3ffffffff76ff66f6f6e6ffffbb22fa2b22f22233f33f33fff322f22a66ff66aafaaafff26fffffff",
  "6ffff622f3fa23fa22fffffff2f732ffffff22f322f2f6ae37f33322f22b2ff22277ff7f33ff3322f22af6",
  "ff66fafaaa6ff22ff2f2a26ffef6aafaaeg12/aafbbeffffff32f7a3fffeaf77f7b3ffffff32f6e733f7bf",
  "37ffb3f3f6fb76f7e7bafeab32f7aff6f6e77ffef732fff332fea3ffffff32f7b3ffffffb2fb2efafaafb7",
  "fb37e6fe6fbbfb37b3fb3fffffffb2fa2ee6feeeeffeeea2ff2ffafaaeffffffa2faf6a2fa26ffffffb3fb",
  "37ffffff2ffbe2f2ffa637fb3323fa2bf2fa323bff3f33ff3f22fa2af7fe66aafbaa22fa2ff3ffb3fefef6",
  "2afe2226faaaffffff2ffb32ffffff22f3bff2f2f637f33326f23b2ff23fbbfbbff3ff3322f23a66f676ff",
  "ffff22f23ff6f2b26efeff22f2b226f233ffffff22f332g114/66f76ffff6e737f3f3aafaab2af22337fb3",
  "f33ff333ff2fbffffffaeffabg12/6efef722f22322f223ffffff32f3f3ffffffeefbaffefaffbffbbfbef",
  "bafaefaefbffbffffffffaeffafeefeefffffffbefbbffffbffeeg10/eeffafffffffaffbbfffffff23f32",
  "2ffffff77f333ffffff33f33333f3bfbfffbb22fffaffffffaafbaafffffff2f3a26efeff22fa22f2f222f",
  "fffff2afb32ffffff33f322fff6f6fffbbbffffff23f362ffffff33ff3fabfaaa67f666abfaaa23f2aff3f",
  "2b26ffef623f22223fff2ffffff23f3b2g13/3f3b7bffbbf22f22f2af2f633f3ff33ff3f22f32effffffaf",
  "ffafaafeaff3f2f66efef622f26633f337ffffffaafbffffffff3efb2ffef2afbffbbfbbfaaf7ef23fffff",
  "ff3bff7fffffff7ef66ffefeef3ff22ffaf2af7efefffff2af3bf22fffffff7ef77g16/3a637f33333f3bb",
  "22f32233f33f77ff7fffffffeefeeeffffff22f22ff2ffa2ffffff22f22222faf2ffffff22ff3fffffff22",
  "ff2ff2ffaf77ff7f62ff3f22ff2f33ff3f33ff3faaffbf66ff6fabffaf22ff2ffaffaf6effff22ff2f22ff",
  "2fffffff26g10/22f32afff6a67ff33b22ffab2ff2227ff77f33ff3322f26affffffbafaaaaaffaff2f2a2",
  "6efef666f66633f3f3ffffff22f372ffffff32fb3fffffef37f33f2ff72f62f32f73f33f73ffbf26f33ff6",
  "f76faafbff22f3affafbffeeffff7ff36f2aff2fffffff22f37g115/3ffbf7fffae63fff776ffa6f2ffa6e",
  "3fff7fffff7f2ffefe6ffe67affaee2ffa6ffffae6fffef62ffa666ffae6fffffffffb77"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2592/"])
private noncomputable def m2 : Nat := certificateQuadGeo2R03PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo2R03PosXMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R03PosXMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R03PosXMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R03PosXMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R03PosXMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R03PosXMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R03PosXMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R03PosXMask8
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := certificateQuadGeo2R03PosXMask9
private noncomputable def m12 : Nat := (sunMask% ["g2592/"])
private noncomputable def m13 : Nat := certificateQuadGeo2R03PosXMask10
private noncomputable def m14 : Nat := certificateQuadGeo2R03PosXMask11
private noncomputable def m15 : Nat := certificateQuadGeo2R03PosXMask12
private noncomputable def m16 : Nat := certificateQuadGeo2R03PosXMask13
private noncomputable def m17 : Nat := certificateQuadGeo2R03PosXMask14
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := certificateQuadGeo2R03PosXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo2R03PosXMask16
private noncomputable def m20 : Nat := certificateQuadGeo2R03PosXMask17
private noncomputable def m21 : Nat := (sunMask% ["g2592/"])
private noncomputable def m22 : Nat := (sunMask% ["g2592/"])
private noncomputable def m23 : Nat := certificateQuadGeo2R03PosXMask18
private noncomputable def m24 : Nat := (sunMask% ["g2592/"])
private noncomputable def m25 : Nat := certificateQuadGeo2R03PosXMask19
private noncomputable def m26 : Nat := certificateQuadGeo2R03PosXMask20
private noncomputable def m27 : Nat := certificateQuadGeo2R03PosXMask21
private noncomputable def m28 : Nat := certificateQuadGeo2R03PosXMask22
private noncomputable def m29 : Nat := certificateQuadGeo2R03PosXMask23
private noncomputable def m30 : Nat := certificateQuadGeo2R03PosXMask24
private noncomputable def m31 : Nat := certificateQuadGeo2R03PosXMask25
private noncomputable def m32 : Nat := certificateQuadGeo2R03PosXMask26
private noncomputable def m33 : Nat := certificateQuadGeo2R03PosXMask27
private noncomputable def m34 : Nat := certificateQuadGeo2R03PosXMask28
private noncomputable def m35 : Nat := certificateQuadGeo2R03PosXMask29
private noncomputable def m36 : Nat := (sunMask% ["g2592/"])
private noncomputable def m37 : Nat := certificateQuadGeo2R03PosXMask30
private noncomputable def m38 : Nat := certificateQuadGeo2R03PosXMask31
private noncomputable def m39 : Nat := (sunMask% ["g2592/"])
private noncomputable def m40 : Nat := certificateQuadGeo2R03PosXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo2R03PosXMask33
private noncomputable def m41 : Nat := (sunMask% ["g2592/"])
private noncomputable def m42 : Nat := (sunMask% ["g2592/"])
private noncomputable def m43 : Nat := (sunMask% ["g2592/"])
private noncomputable def m44 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [6798]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 24 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [44104, 39795, 25023, 6855, 117521, 50297, 50320, 65829, 163655, 7000, 225218, 168355, 25139,
    40502, 178296, 17274, 63823, 72646, 22534, 188277, 79682, 70588, 22686, 29572, 81315, 70666,
    68333, 496, 203120, 210785, 150468, 170081, 118678, 125079, 129299, 618, 81398, 162912, 44632,
    179949, 31974, 31789, 87640, 7521, 90872, 141245, 184600, 50973, 86039, 100404, 234477, 7412,
    172811, 71055, 71017, 113308, 193592, 1210, 1290, 68450, 70746, 25891, 81439, 22858, 137780,
    28938, 18251, 78810, 1243, 17633, 105828, 8221, 23170, 66275, 78632, 1178, 24247, 180164,
    44789, 91617, 187352, 65909, 151683, 8097, 208776, 24354, 29621, 126830, 184661, 17873, 66070,
    146814, 64105, 97508, 69151, 101625, 157204, 120661, 18112, 137747, 18287, 233188, 180758,
    17981, 25697, 78700, 176609, 45604, 18177, 77007, 60292, 129366, 81654, 34125, 194656, 164325,
    81724, 41249, 71197, 168951, 168986, 86517, 141891, 178363, 65376, 225676, 141845, 77966,
    32093, 102220, 164434, 61497, 2238, 38977, 18562, 2989, 185103, 108621, 106734, 45460, 105944,
    32218, 19831, 184758, 89784, 26597, 160410, 246329, 32241, 32167, 9827, 47386, 84915, 134537,
    46181, 11917, 66940, 89991, 113661, 64559, 80074, 35696, 92534, 246350, 93141, 79865, 66664,
    41388, 151138, 115349, 231301, 158507, 45296, 60917, 18550, 38831, 99365, 46607, 78934,
    217350, 125643, 220548, 225654, 26066, 81764, 26080, 9357, 46783, 9372, 84705, 82188, 47375,
    61642, 26157, 81853, 115526, 222415, 107065, 26641, 87846, 26693, 10046, 86089, 151024,
    246367, 174039, 118513, 47092, 3790, 174074, 3813, 127672, 121997, 74305, 150006, 211204,
    181003, 182463, 142003, 167354, 11594, 203165, 87449, 18737, 10496, 170556, 175965, 60637,
    108054, 198842, 147824, 188873, 2566, 10711, 92507, 2581, 35695, 157494, 10743, 18837, 81111,
    42770, 53478, 130155, 146462, 47237, 43881, 141314, 47701, 222532, 200895, 113861, 212476,
    108942, 100847, 46565, 106680, 170397, 225622, 200104, 60567, 68396, 242756, 81057, 32483,
    138445, 82267, 11068, 193246, 11095, 11113, 114418, 2353, 3190, 102838, 154739, 82330, 26720,
    92749, 42517, 99620, 127660, 73972, 115596, 101829, 129721, 106449, 100873, 170692, 53238,
    202062, 122105, 11631, 71228, 106803, 176686, 85126, 108201, 176645, 78816, 60900, 185008,
    176872, 175881, 69231, 68648, 40578, 106069, 29273, 207436, 168473, 10495, 138270, 170566,
    79100, 246371, 12130, 229818, 221449, 187979, 62159, 180650, 12248, 190370, 246397, 62219,
    246405, 74556, 147477, 242840, 246426, 130527, 165161, 54868, 141430, 140544, 244521, 119412,
    179385, 242021, 103511, 203231, 181130, 39334, 148119, 232338, 42786, 223619, 85278, 231080,
    213546, 179302, 130783, 179319, 90264, 122506, 185770, 246434, 167460, 246455, 245273, 185793,
    190689, 62401, 83236, 246473, 202245, 246485, 218426, 83369, 83382, 145881, 246509, 150188,
    246521, 103695, 138997, 139017, 237733, 128684, 246534, 244073, 156412, 246544, 159234,
    246569, 246587, 13660, 112882, 20875, 229550, 243474, 13749, 101747, 116560, 193517, 139187,
    65668, 233435, 201422, 179339, 199353, 14043, 234207, 180380, 246600, 202459, 208009, 231972,
    56438, 229185, 246622, 215784, 104121, 116958, 246632, 111078, 30496, 246654, 240650, 246031,
    72115, 230693, 111198, 149521, 234248, 189306, 131899, 193405, 245371, 111290, 219783, 212226,
    218861, 193420, 246656, 27504, 171809, 112660, 246678, 163327, 5783, 239537, 225111, 246694,
    14892, 181679, 246052, 175226, 246716]
private theorem eq2c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [5909, 181688, 234563, 155590, 72153, 132187, 132226, 156990, 37419, 246720, 14987, 27556,
    204982, 153616, 6102, 236576, 246746, 112782, 111446, 246762, 236257, 224126, 210465, 137235,
    27572, 226855, 37523, 75800, 200505, 111559, 153824, 181854, 246771, 63307, 21643, 234438,
    57436, 246796, 233713, 153924, 212062, 216031, 156119, 246810, 246827, 246839, 154099, 218988,
    166483, 111715, 246850, 218040, 98087, 83607, 189454, 173459, 95167, 87042, 80610, 246866,
    133101, 176096, 246885, 95202, 189470, 218109, 220565, 49581, 161758, 154330, 180453, 133244,
    105210, 57844, 182826, 162636, 144865, 133339, 246905, 181965, 85454, 133361, 191831, 240916,
    241104, 150416, 76273, 15938, 76293, 150231, 186959, 197683, 187616, 133482, 202758, 246922,
    49833, 166734, 124223, 70198, 234461, 111930, 230291, 196694, 58147, 198481, 231647, 149095,
    246930, 166955, 200020, 16583, 246944, 246974, 172563, 246980, 214247, 105693, 223798, 247006,
    247012, 247038, 247040, 124670, 80659, 172687, 22174, 220303, 175537, 16781, 208727, 238710,
    59053]
private theorem eq2c450 : m2c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [16804, 169385, 176255, 63906, 95831, 59171, 97622, 86144, 38554, 102067, 31300, 31208, 65014,
    23990, 59339, 28455, 59315, 59150, 7059, 67993, 59250, 67983, 22620, 71000, 193207, 17038,
    170035, 59299, 63971, 38584, 50443, 86480, 162736, 40887, 151802, 44748, 40294, 24228, 7292,
    95865, 234016, 68031, 51069, 195333, 24189, 80775, 120538, 127160, 79701, 29536, 25531, 80716,
    45048, 40610, 64308, 72890, 115156, 211166, 96047, 1032, 19598, 38723, 81485, 1347, 45170,
    129261, 72429, 156598, 44904, 65850, 84621, 1368, 68008, 91676, 26497, 23080, 18889, 38715,
    25395, 221335, 51934, 19628, 51501, 9680, 172851, 155391, 122268, 79773, 108891, 151846, 2967,
    66342, 136101, 46500, 2302, 2314, 98258, 40058, 52551, 151747, 115476, 233928, 86668, 77329,
    92409, 127880, 54309, 29169, 18195, 22936, 7243, 8997, 115280, 178305, 200145, 201137, 119996,
    117618, 1590, 184888, 146839, 19084, 60893, 154670, 35316, 176818, 29983, 164922, 92190,
    107734, 138071, 108045, 227091, 160268, 168042, 46010, 23060, 84695, 121925, 147591, 201158,
    25848, 86549, 147906, 109129, 92453, 42673, 24673, 30083, 190270, 90965, 115554, 54470,
    216302, 32676, 125369, 65529, 99730, 65285, 11675, 96372, 77439, 20469, 185408, 8456, 149938,
    169538, 8676, 207363, 184479, 71402, 167914, 66106, 68098, 137557, 60961, 194505, 8897, 1762,
    45437, 92244, 164473, 97580, 23388, 146707, 60532, 170468, 141383, 92338, 51861, 183247,
    170402, 46728, 9841, 179525, 35049, 46247, 92493, 185241, 32330, 176258, 73674, 151271,
    213057, 145534, 134860, 206006, 30268, 247057, 27043, 165246, 155998, 159639, 160139, 12976,
    165419, 13067, 247074, 193166, 187471, 122743, 233290, 103646, 27222, 13435, 247094, 237719,
    190847, 77685, 247111, 55740, 247126, 201244, 247150, 222944, 93746, 36911, 107860, 69946,
    193938, 229564, 240589, 123134, 224688, 247158, 214528, 171610, 114057, 223085, 169815,
    184043, 67457, 27471, 94172, 144208, 150656, 41675, 150818, 94547, 15102, 144368, 223218,
    15165, 222267, 215817, 139641, 243810, 241364, 144668, 6478, 247168, 218871, 221868, 72309,
    105002, 230223, 244464, 247189, 191619, 212087, 247208, 212997, 230226, 128472, 118657, 95103,
    30640, 49468, 67739, 85395, 247216, 140898, 27787, 100132, 172391, 49847, 98717, 145017,
    240995, 238178, 203671, 133550, 21806, 247240, 201551, 58543, 220268, 158316, 182177, 247251,
    237041, 187205, 247274, 242219, 159472, 234376, 158880, 159564, 89562, 50120, 202964, 97471,
    242235, 167074, 124814]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [30845, 77899, 63772, 167118, 50281, 25060, 25033, 33977, 30920, 39831, 167140, 77, 72659,
    100707, 124916, 7866, 84324, 150984, 86201, 50830, 44345, 91594, 78001, 28720, 17204, 120784,
    125038, 32010, 28511, 34254, 8295, 86220, 29467, 200871, 1058, 18926, 8374, 30211, 91327,
    77945, 17153, 59264, 95893, 40459, 65933, 972, 45090, 96217, 198720, 51135, 84830, 193580,
    1802, 51965, 220849, 180886, 209320, 45834, 164482, 147612, 26107, 207113, 52679, 10765,
    62058, 101943, 45115, 1197, 33748, 64232, 192337, 189949, 125590, 107752, 155409, 46644,
    79592, 24424, 8974, 99538, 61618, 69524, 11294, 84999, 214596, 3288, 121484, 26232, 151188,
    222674, 18798, 151254, 62016, 32715, 3539, 175372, 26340, 151348, 167498, 216659, 43188,
    49066, 166266, 177858, 144553, 126424, 247295, 186715, 246224, 247299, 70181, 63596, 89484,
    214276, 241165, 247313]
private theorem eq4 : m3 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [77893, 63772, 22284, 63758, 97485, 25060, 44141, 44124, 137409, 24025, 135880, 100707, 120516,
    192223, 50409, 78556, 126866, 7585, 40250, 85827, 22560, 64965, 184562, 135893, 33601, 25383,
    220834, 44345, 262, 7104, 90903, 91594, 28734, 44253, 17190, 170055, 172740, 68986, 38619,
    247328, 120617, 101960, 8001, 946, 42320, 28072, 1331, 29479, 102199, 8295, 17296, 101943,
    40539, 8267, 44835, 90892, 229785, 124992, 8374, 220849, 91901, 34965, 193648, 212316, 162766,
    184815, 122142, 17076, 66268, 44954, 91800, 174434, 45274, 65960, 193580, 24170, 189769,
    125437, 40002, 51965, 201313, 19667, 213212, 140349, 1663, 175912, 2851, 222654, 136617, 3007,
    222667, 172840, 174270, 86536, 101026, 151175, 170582, 145591, 97613, 109447, 66606, 62058,
    53439, 101857, 167498, 128670, 232154, 106196, 212963, 43190, 49066, 126424, 186715, 213969]
private theorem eq5 : m3 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [77893, 167114, 97485, 25060, 120524, 29121, 16888, 77, 50409, 72627, 39831, 50394, 85827,
    72669, 238663, 40250, 44345, 25383, 17796, 68986, 59264, 91594, 28720, 212449, 150984, 40441,
    184689, 189697, 78001, 77945, 63854, 141751, 29479, 120617, 8429, 60144, 44835, 8001, 200860,
    86220, 26358, 262, 17190, 17076, 8267, 1197, 1058, 24529, 189769, 8374, 9886, 91327, 76991,
    95893, 40459, 45090, 96217, 7986, 34254, 84830, 124992, 1802, 51909, 193648, 107267, 118331,
    212316, 222667, 45834, 147612, 99538, 179372, 19311, 69524, 84764, 66606, 122142, 122218,
    66268, 164183, 101943, 972, 45115, 167319, 91800, 45274, 65960, 193580, 229785, 220849, 19667,
    213212, 173720, 99397, 175912, 174603, 136617, 100783, 3007, 60958, 138348, 209320, 9189,
    136093, 138111, 46644, 86430, 174475, 198818, 232252, 69518, 89898, 11294, 84999, 164614,
    54449, 62016, 113493, 163134, 35227, 122405, 213421, 151348, 247351, 167498, 27240, 232154,
    247365, 32856, 153268, 75295, 192924, 106196, 247390, 247397, 150645, 147155, 80413, 228540,
    43188, 166266, 144353, 247412, 132506, 126424, 224982, 94893, 186715, 244208, 247426, 238086,
    148794, 33224, 213908, 63596, 89484, 214276, 80641, 238517]
private theorem eq6 : m3 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [30845, 63772, 63758, 167118, 22284, 44124, 50281, 44141, 96, 25033, 24025, 126, 180716, 167140,
    30920, 126866, 64965, 77, 22560, 184562, 220834, 100707, 40771, 124916, 72412, 90903, 7866,
    42320, 25383, 86201, 84324, 101960, 28720, 68986, 29467, 25252, 1312, 956, 22724, 7248,
    120864, 84630, 247328, 8374, 8295, 85827, 59264, 101976, 170055, 120784, 1331, 18926, 168819,
    66022, 51135, 84830, 124992, 212316, 47394, 10765, 62058, 68684, 109194, 28072, 95993, 44954,
    96217, 193580, 120884, 3007, 222667, 147712, 81644, 40673, 8974, 61618, 170582, 214596,
    195071, 24754, 122142, 122218, 60725, 69390, 151348, 207525, 244189, 167472, 138953, 232440,
    167507, 83596, 43190, 49066, 226869, 144553, 132845, 221873, 247442, 70264]
private theorem eq7 : m3 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [77893, 6809, 63732, 22253, 44137, 44124, 97485, 24025, 95829, 63935, 115036, 137409, 22560,
    64965, 16888, 102077, 31300, 68986, 31208, 97622, 287, 17296, 50409, 59339, 85827, 22426,
    64026, 44253, 140244, 7059, 120516, 38554, 59150, 44345, 188254, 67975, 22620, 59295, 33601,
    7104, 63971, 97889, 17190, 189697, 7585, 50443, 164077, 193207, 38619, 25383, 91594, 180202,
    59299, 66268, 90892, 28072, 40539, 25923, 7399, 120617, 68998, 234016, 220834, 17076, 80716,
    7173, 45274, 25463, 69405, 179106, 51065, 946, 154621, 44748, 1032, 31988, 44974, 108769,
    91712, 40441, 180109, 189769, 125039, 81152, 24189, 25531, 44954, 174434, 129261, 141210,
    213122, 79701, 728, 229785, 40610, 51158, 8001, 24170, 247470, 18889, 183223, 134430, 64073,
    29479, 81485, 1347, 44835, 1368, 84630, 18386, 95865, 44605, 28667, 64308, 8295, 41166, 98761,
    98176, 128650, 44904, 114280, 164130, 1331, 38723, 91676, 25715, 120884, 23262, 19628, 180815,
    79773, 193648, 120961, 45834, 227435, 89770, 147591, 151751, 45568, 9886, 129646, 201159,
    198821, 77329, 92409, 73927, 179540, 99044, 155863, 24303, 46398, 24529, 45170, 86161, 51909,
    2711, 18460, 40002, 8676, 119541, 9680, 34965, 45680, 222640, 154670, 60460, 212316, 3007,
    192498, 137557, 222667, 209320, 138071, 80878, 207407, 160268, 208794, 162766, 198334, 46728,
    45598, 35033, 114397, 112485, 84897, 151175, 113396, 183280, 35744, 3152, 200117, 79825,
    136905, 52791, 92453, 90965, 47120, 196945, 46285, 74050, 24779, 185252, 84764, 102584,
    190219, 26933, 122142, 62058, 109194, 10821, 86048, 31492, 73148, 193580, 168963, 8997,
    221335, 184862, 207363, 170255, 61361, 66168, 117618, 71402, 146839, 172851, 34729, 136615,
    146824, 204005, 217361, 214386, 38946, 138038, 194065, 194505, 108045, 19768, 155409, 46644,
    46660, 147612, 172840, 174270, 8977, 101026, 170722, 10931, 170736, 81221, 247485, 52193,
    194743, 81810, 184501, 92631, 79654, 3131, 88081, 138469, 47466, 3172, 157307, 10089, 129671,
    185318, 92706, 10163, 170582, 35049, 230391, 202037, 97613, 74331, 44033, 112404, 109501,
    74126, 53439, 112461, 53463, 101857, 90746, 198931, 193772, 185514, 116004, 134988, 229721,
    4226, 242406, 138791, 165214, 207513, 12684, 181146, 247495, 27222, 209159, 195893, 176515,
    247150, 186157, 247365, 163527, 247511, 224696, 72062, 116883, 213759, 212963, 117042, 94172,
    107704, 48746, 244401, 247534, 236134, 232560, 70029, 101445, 132369, 15111, 166266, 215909,
    166354, 189672, 75848, 206940, 243810, 241364, 186715, 244464, 118657, 95058, 247551, 88991,
    133160, 213969, 140898, 247554, 215499, 210981, 247573, 76348, 100132, 58095, 174959, 198304,
    149071, 105618, 141062, 89484, 40208]
private theorem eq8 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [16804, 63758, 169385, 67957, 176255, 86144, 72627, 40250, 59171, 170035, 234077, 63906, 8374,
    42320, 17038, 194484, 50394, 184562, 78556, 159578, 46500, 65014, 170055, 65960, 60893,
    119216, 125422, 135868, 189724, 127160, 84830, 72890, 80775, 220849, 80799, 1590, 175912,
    183060, 23060, 25823, 115476, 77317, 86549, 125694, 53856, 65529, 103230, 106202, 67457,
    247586, 43190, 126424, 177986, 105394, 98717]
private theorem eq9 : m8 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [6798]
private theorem eq10 : m8 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [0, 39788, 169385, 67957, 179073, 28511, 145448, 72627, 40250, 25101, 33986, 28438, 173695,
    114302, 50394, 44289, 78556, 72669, 78748, 59171, 65014, 212449, 120871, 182931, 7279, 81138,
    121162, 99483, 135868, 38715, 1103, 44913, 18057, 65960, 69107, 84559, 1590, 173720, 183060,
    84881, 77317, 107958, 35143, 19548, 125422, 206340, 109746, 247605, 201244, 196297, 132506,
    126424]
private theorem eq11 : m8 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [6798]
private theorem eq12 : m8 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16804, 77893, 67957, 63732, 44137, 29121, 97485, 24025, 25060, 95831, 63906, 72627, 59171, 124,
    115036, 16888, 102067, 22560, 120524, 50409, 38554, 262, 59339, 78556, 65014, 31300, 44345,
    59150, 50394, 68986, 28455, 135868, 67983, 212449, 40250, 72669, 17796, 170035, 59299, 135893,
    17076, 91592, 7104, 184689, 189697, 63971, 66268, 174434, 50899, 120617, 51065, 50443, 44835,
    24228, 79701, 40441, 28734, 17296, 40539, 91712, 29479, 45170, 150998, 8374, 24189, 17190,
    64073, 101943, 1347, 127160, 69405, 124992, 189769, 97978, 80775, 18195, 1368, 41015, 72429,
    100970, 114302, 156447, 193648, 77329, 4063, 25531, 1032, 40610, 117618, 172851, 89770,
    162766, 136767, 9886, 115476, 86549, 179203, 92409, 126971, 127726, 66606, 122142, 24303,
    1058, 164130, 45274, 65960, 156598, 8997, 23262, 51909, 221335, 51965, 43611, 175912, 60893,
    222654, 154670, 212316, 3007, 98176, 209320, 9189, 45834, 138071, 179155, 60532, 170468,
    174662, 149865, 147591, 147612, 170367, 152013, 98291, 84881, 112485, 184497, 69518, 147906,
    79743, 42505, 54449, 74331, 35143, 84764, 78112, 20416, 101857, 20469, 185408, 213023, 10821,
    38715, 24529, 91800, 193580, 229785, 155116, 8456, 8676, 155441, 192302, 201313, 220849,
    66168, 60404, 91873, 19667, 1590, 173720, 99397, 146839, 136617, 73508, 64403, 214386, 68098,
    183060, 26497, 71208, 19768, 125612, 207407, 164473, 60511, 174475, 141383, 183559, 172840,
    183247, 46728, 151747, 45598, 176859, 52193, 77317, 3773, 136135, 130332, 155863, 62016,
    99730, 88010, 79084, 122218, 232878, 127513, 82709, 197745, 83251, 247351, 122743, 128670,
    227643, 226517, 232154, 247150, 224470, 179587, 247365, 69946, 193938, 247616, 153268, 247158,
    75295, 214528, 106196, 223085, 139344, 212963, 242085, 247397, 228540, 48819, 244401, 101445,
    166266, 229263, 132506, 166354, 106504, 126424, 186715, 144668, 247636, 128472, 95103, 133160,
    177986, 140898, 39552, 166688, 247659, 63596, 209290, 128553, 105618, 247251, 89484, 85610,
    202964, 238517, 167074]
private theorem eq13 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22264, 169385, 39788, 27932, 59315, 7059, 176255, 97622, 85827, 193207, 17038, 78001, 86064,
    81485, 86480, 137711, 28644, 234030, 145448, 95865, 72890, 200860, 44748, 1709, 70325, 164195,
    72719, 8429, 201286, 34419, 184968, 122268, 174603, 198334, 152129, 86668, 32676, 31212,
    30938, 45090, 99312, 60144, 1802, 178305, 127777, 19084, 100783, 108045, 45437, 3038, 160268,
    40058, 107283, 89898, 92453, 42673, 122405, 74728, 139115, 192924, 67457, 171677, 247390,
    247665, 43188, 148794, 100132, 203343, 133805, 89562, 192179]
private theorem eq14 : m13 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -1, -5) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [6809, 39788, 169385, 63794, 44124, 22253, 64965, 283, 33601, 97622, 193207, 127337, 78001,
    140327, 145448, 85827, 86064, 44913, 120871, 90892, 81138, 150984, 180815, 182931, 72719,
    220834, 201286, 47120, 96112, 137815, 28644, 95865, 28667, 125039, 98761, 120939, 129646,
    101026, 73602, 84897, 142288, 28438, 76887, 183223, 30938, 44974, 8295, 41166, 44748, 184726,
    40551, 207363, 52053, 194065, 108045, 160268, 34845, 174270, 198334, 89898, 10163, 170582,
    92453, 179540, 97613, 32676, 112404, 93371, 247686, 206340, 111048, 213759, 171677, 107704,
    43188, 243810, 247554, 100132, 174959, 141062, 89562, 192179]
private theorem eq15 : m13 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -3, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [22264, 6809, 22210, 39788, 27932, 63794, 95799, 76887, 127337, 137815, 78001, 61278, 120871,
    31485, 86064, 140327, 200860, 180815, 97889, 25395, 96112, 137711, 28644, 81138, 756, 72890,
    8429, 60144, 28438, 183223, 25715, 158897, 220834, 125039, 201286, 98761, 128780, 119863,
    184968, 122268, 100775, 152129, 89898, 142288, 10009, 86027, 82638, 31594, 118296, 95973,
    30938, 1331, 60330, 213122, 99312, 72719, 184726, 40551, 127777, 71402, 19134, 45437, 66379,
    174270, 42661, 45568, 238997, 216910, 130203, 88197, 53442, 141125, 4135, 206340, 247701,
    122405, 111048, 213759, 171677, 221081, 247390, 43188, 225511, 76130, 189575, 179689, 247723,
    244037, 192179]
private theorem eq16 : m13 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -1, -7) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [6809, 169385, 44124, 7059, 64965, 176255, 17038, 33601, 86144, 97622, 193207, 85827, 220834,
    42320, 81485, 90892, 234016, 46424, 180815, 247328, 95865, 72890, 8429, 79773, 31208, 91676,
    64308, 125039, 41166, 60133, 44748, 122268, 60460, 160268, 198334, 101026, 176258, 22620,
    44974, 25395, 1331, 38723, 8295, 40294, 40002, 207363, 120939, 201137, 45680, 34729, 146824,
    217361, 137557, 194065, 136101, 108045, 98258, 227435, 23060, 187420, 174270, 151175, 10163,
    170582, 92453, 47120, 97613, 92493, 32676, 102584, 109501, 73672, 112461, 53463, 13067,
    190847, 77685, 224696, 213759, 67457, 15111, 243810, 247554, 100132, 41825, 105394, 174959,
    240946, 201547, 141062, 89562, 192179]
private theorem eq17 : m13 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, -3, -5) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [6798]
private theorem eq18 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, -3, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [27932, 29121, 42304, 30874, 33949, 39831, 63906, 262, 28455, 188285, 70588, 70666, 31212,
    31300, 77945, 59315, 59339, 38554, 59153, 25060, 435, 173945, 84411, 135893, 72659, 7138,
    118224, 71024, 223576, 70746, 141751, 45120, 45228, 18057, 40887, 68443, 164076, 34217,
    162912, 100767, 118678, 99312, 7587, 78001, 150984, 7511, 44570, 50899, 172765, 700, 22515,
    120617, 179106, 33703, 151802, 22547, 127380, 34254, 30938, 96217, 44515, 34278, 34289, 42025,
    40459, 24523, 73148, 84472, 200860, 140327, 189847, 65369, 60144, 68033, 33673, 40466, 95893,
    1347, 17633, 70341, 69181, 72890, 97514, 38584, 1247, 25705, 77126, 126830, 44810, 8374,
    28720, 211166, 89724, 31842, 84621, 134169, 156598, 38649, 157204, 168920, 162261, 105882,
    195333, 66048, 189830, 24247, 29536, 146800, 65909, 80775, 101943, 91713, 107188, 25395,
    45090, 25531, 168815, 77966, 1461, 125168, 151980, 78431, 160399, 65376, 150296, 136581,
    207096, 220849, 51497, 51664, 150031, 127777, 119863, 167914, 99397, 172855, 155391, 2057,
    100783, 92190, 125612, 77076, 86430, 128948, 1802, 213153, 195462, 156734, 112389, 168840,
    174603, 247740, 53511, 115217, 61497, 18562, 164922, 155400, 9189, 25678, 194762, 106664,
    168949, 23353, 51810, 45437, 163735, 19768, 53553, 66379, 164473, 127574, 45984, 125138,
    203991, 121925, 18627, 174680, 26603, 217350, 92209, 152013, 45590, 32167, 101678, 20054,
    52626, 138428, 20094, 138449, 81849, 147906, 10009, 216911, 92411, 190256, 44030, 170595,
    129713, 198925, 10495, 24476, 18932, 73297, 117618, 25984, 158505, 19090, 142367, 61014, 2314,
    117645, 46613, 138111, 141383, 147612, 51861, 23080, 172840, 46730, 79980, 179372, 60567,
    198818, 61618, 70389, 69524, 89898, 77329, 79729, 98784, 77383, 115538, 115713, 32583, 42517,
    81946, 30083, 109324, 82388, 127880, 26232, 52880, 146852, 46296, 34880, 3457, 169913, 115642,
    165000, 87995, 155218, 185407, 18737, 71224, 81088, 208834, 2642, 175372, 185408, 99073,
    90749, 121742, 43611, 42574, 122268, 3038, 125643, 141891, 151747, 201158, 114397, 90935,
    73602, 84881, 77317, 134537, 11058, 35357, 92662, 109272, 3140, 88081, 35403, 80035, 136888,
    129652, 53737, 192605, 170516, 102838, 53744, 240364, 35817, 70903, 69573, 150073, 84997,
    136135, 196888, 32596, 162979, 118551, 130203, 26251, 66517, 20317, 18685, 2503, 93315, 88173,
    109463, 190138, 35141, 114208, 180924, 34913, 128879, 62016, 142028, 99730, 151271, 11675,
    78112, 12051, 3597, 3613, 18837, 108064, 170661, 81111, 2625, 26340, 130155, 149899, 81230,
    100452, 147889, 114566, 146960, 150954, 81958, 164614, 52931, 92890, 217117, 24710, 193718,
    40149, 3519, 85730, 229280, 155863, 102927, 182449, 160452, 96372, 121674, 82100, 60725,
    115827, 185453, 213320, 187979, 115878, 142433, 62175, 231324, 246397, 157546, 205811, 184535,
    130420, 12355, 185532, 74614, 152308, 247757, 214870, 54918, 235324, 71762, 12475, 118372,
    247760, 231358, 120469, 151308, 150111, 232330, 130599, 247777, 242021, 231373, 232071, 71819,
    165214, 122405, 142621, 42786, 200330, 219417, 213534, 4557, 39387, 223901, 247800, 148146,
    157673, 245232, 160614, 160626, 146600, 227593, 247812, 247834, 90803, 90369, 247853, 68227,
    88667, 159913, 122574, 228317, 247074, 185793, 192787, 219500, 171215, 165503, 165515, 36524,
    143027, 148280, 241899, 167498, 138900, 219545, 218426, 85800, 165595, 36653, 36694, 219628,
    244073, 207793, 199217, 20890, 226517, 214294]
private theorem eq19c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [80132, 20953, 226569, 152933, 247860, 225318, 190940, 47996, 186053, 230750, 231965, 193376,
    247874, 190978, 75157, 131358, 101285, 120231, 131391, 159653, 231798, 221685, 241646, 160899,
    199334, 178748, 240535, 179337, 48276, 110728, 69946, 13969, 153161, 227363, 177483, 48341,
    183399, 196073, 113756, 234507, 247889, 206297, 224093, 159299, 208974, 247914, 135368,
    247929, 126209, 161024, 247947, 64789, 75295, 223060, 114057, 116928, 247961, 144071, 200422,
    153339, 181647, 192924, 246632, 184043, 37280, 211585, 169836, 182686, 80310, 153427, 150656,
    68927, 146616, 62917, 75475, 62928, 247976, 14760, 149584, 247997, 194166, 144278, 150735,
    81029, 218861, 248003, 137214, 132087, 244415, 132118, 14865, 225988, 196277, 232852, 246716,
    132198, 48917, 63069, 148665, 198424, 178920, 15056, 41675, 246746, 94509, 43188, 246760,
    126292, 166266, 6179, 173854, 144368, 244693, 118187, 222267, 166354, 189673, 126424, 210529,
    24935, 37695, 57339, 224982, 241364, 181876, 144614, 57426, 126503, 244109, 233713, 207167,
    223276, 247295, 104968, 144668, 107916, 49162, 6478, 247636, 247168, 39528, 70128, 248019,
    191619, 191663, 172135, 154988, 247208, 218988, 179660, 141584, 166511, 128472, 154197,
    218044, 105115, 148794, 247547, 202726, 99193, 213958, 88991, 95202, 189468, 214007, 180453,
    57803, 216040, 100132, 166688, 111930, 203343, 234305, 128500, 238188, 33449, 218222, 67856,
    91240, 173598, 227925, 191978, 89264, 161966, 248044, 178176, 248058, 248068, 206228, 248084,
    168697, 218902, 201547, 58543, 246930, 129230, 246944, 146402, 105661, 23925, 84039, 246982,
    145284, 238892, 214276, 166982, 133876, 248099, 85568, 147405, 27856, 145312, 50034, 167024,
    50080, 124670, 84223, 89572, 145411, 241165, 198629, 135830, 95704, 95715, 248124, 76803,
    50201, 218309, 239168, 87354, 238517, 167074, 202998]
private theorem eq19c450 : m19c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1)
  c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, 1, -1) (0, 1, 1) (c19c0
  ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [70283, 167715, 167114, 50281, 39788, 22321, 22264, 43926, 163989, 63971, 68333, 59299, 33977,
    180716, 91510, 25178, 33559, 22671, 43401, 71000, 188732, 127342, 59390, 29372, 141089, 31426,
    72627, 33620, 40250, 17259, 40419, 40280, 23990, 65820, 67993, 7063, 59464, 44373, 59404,
    40502, 169960, 140243, 17038, 65829, 25126, 120524, 81398, 164238, 102077, 128741, 34231, 728,
    197515, 17354, 198720, 50938, 69085, 163976, 16922, 187738, 119839, 136050, 72419, 167224,
    108791, 7292, 113307, 72719, 70725, 24262, 34125, 95865, 173959, 84830, 229783, 42420, 7949,
    207013, 61264, 23159, 146656, 126842, 45048, 120771, 24332, 149920, 114287, 71017, 51087,
    201974, 18487, 41203, 2840, 24076, 29168, 8439, 65933, 28628, 70325, 66020, 208776, 60343,
    8456, 41390, 155446, 102468, 225622, 61884, 20384, 25427, 18199, 119189, 24317, 24505, 113174,
    41015, 34328, 61306, 136326, 115280, 64336, 200895, 29233, 115342, 78016, 60802, 79577,
    102688, 8526, 108537, 138316, 61463, 97991, 19210, 160410, 32233, 145650, 235550, 187800,
    176283, 178374, 118539, 100527, 217376, 10321, 35077, 35559, 165054, 53090, 71307, 217421,
    219222, 107112, 74086, 17960, 38715, 41128, 45006, 164019, 1197, 50549, 18359, 17597, 120824,
    178305, 81582, 201137, 164298, 45310, 136607, 1656, 121202, 129876, 65411, 78934, 167939,
    109066, 173753, 91448, 158999, 176671, 34824, 23453, 220548, 9866, 53639, 9405, 102739,
    176727, 81807, 146687, 84941, 185036, 106693, 41451, 66895, 35761, 35417, 52725, 86709, 74245,
    129664, 130032, 129682, 154765, 151229, 187452, 147674, 52804, 35501, 66984, 109337, 40576,
    3367, 11296, 73974, 101829, 218632, 42286, 42759, 61866, 66581, 142189, 159150, 137640,
    187395, 30201, 173203, 65565, 150590, 35636, 93421, 138247, 205580, 117954, 243294, 228257,
    243202, 248132, 130509, 248153, 163798, 88454, 62314, 177016, 248168, 82880, 190544, 83006,
    55278, 115061, 201625, 27208, 229050, 190609, 122546, 204303, 185830, 204402, 13749, 182590,
    143397, 211405, 156859, 193920, 248188, 103986, 161009, 158111, 181567, 206142, 97042, 248196,
    57711, 208624, 248208, 248230, 63570, 228783, 247723, 63596, 133743, 76626, 105693]
private theorem eq20 : m19 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, 3, -1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private noncomputable def c21 : List Nat := [6798]
private theorem eq21 : m20 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 7, -1) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [6798]
private theorem eq22 : m20 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 5, -3) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [68776, 67959, 25119, 7000, 33966, 44289, 167, 50401, 22292, 79682, 50443, 40985, 40525, 30881,
    221316, 28049, 364, 207070, 25101, 24100, 70652, 115134, 137711, 79460, 44872, 63834, 314,
    72647, 59232, 86479, 87422, 189732, 29479, 7679, 18066, 17366, 8097, 40627, 248246, 102222,
    122296, 47384, 176872, 45605, 81437, 1210, 102176, 98155, 7648, 7226, 90721, 179430, 73516,
    114408, 170506, 100511, 47131, 98213, 98802, 122330, 185229, 180836, 210806, 100886, 170833,
    74590, 248262, 54976, 62327, 200273, 204230, 116226, 215009, 135139, 112601, 178695, 217815,
    184514, 207929, 207947, 228444, 247616, 116907, 106183, 41864, 235441, 89453]
private theorem eq23 : m20 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 7, -3) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [6798]
private theorem eq24 : m20 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 5, -1) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [167715, 67957, 25023, 97487, 6863, 63794, 28369, 39788, 22264, 95799, 7000, 163663, 44176,
    178296, 188732, 117521, 63823, 63971, 50443, 312, 91512, 22671, 40250, 40765, 59299, 40280,
    40419, 120524, 76887, 25101, 59464, 65829, 72627, 50297, 170019, 22686, 50409, 65014, 102077,
    22534, 81323, 29501, 28426, 33986, 44289, 482, 213122, 163924, 125079, 124, 79682, 25427,
    61278, 25265, 197515, 79460, 201286, 137780, 45604, 134086, 158897, 24529, 100404, 65960,
    128741, 137711, 7292, 179949, 31974, 114302, 64281, 1178, 107171, 72429, 162782, 118441,
    98761, 59948, 207013, 31961, 8097, 187736, 86064, 78810, 78632, 45170, 71017, 184689, 81437,
    34580, 1058, 91800, 29479, 7243, 72719, 728, 193580, 168901, 208776, 18195, 34125, 68010,
    129366, 60330, 134106, 66070, 90721, 176694, 91873, 45460, 238997, 181003, 122105, 198842,
    95973, 18251, 175272, 127160, 41390, 115280, 200895, 18978, 51651, 231301, 81578, 121821,
    60404, 173720, 146839, 184968, 60893, 193648, 212476, 108942, 64407, 38985, 209320, 138071,
    207407, 46010, 34826, 147591, 170367, 220548, 9827, 152129, 98291, 242756, 232252, 112485,
    69518, 138445, 61642, 175122, 102851, 3367, 73974, 29273, 130332, 141995, 61778, 11353, 99678,
    209873, 173130, 126971, 180836, 151576, 138239, 86027, 100830, 1368, 60292, 41015, 8456,
    225676, 179970, 81724, 162304, 213212, 2803, 136617, 107267, 98241, 71197, 164567, 105944,
    60532, 174475, 184797, 145658, 26066, 225622, 26080, 176859, 247485, 241222, 119739, 81057,
    61113, 115526, 222415, 224440, 115703, 86087, 174570, 35769, 3752, 176872, 69231, 68648,
    187452, 46973, 66940, 184306, 120090, 3790, 90948, 127646, 40576, 73962, 106069, 168473,
    66209, 158577, 52997, 98213, 98802, 23533, 142189, 122330, 217407, 54115, 127726, 202062,
    248282, 219016, 74576, 152331, 62314, 213421, 232338, 109989, 122543, 83063, 177253, 229050,
    150142, 152601, 231923, 83251, 13264, 108245, 139115, 232175, 201181, 224470, 236232, 193938,
    207883, 168571, 223718, 5460, 237248, 110941, 248302, 247616, 223085, 139344, 248317, 56657,
    111274, 228540, 248324, 107492, 236126, 248338, 111337, 132262, 204982, 98505, 248359, 6050,
    225511, 139641, 94893, 186715, 33224, 176097, 189575, 179689, 105136, 49833, 49847, 49913,
    247659, 198481, 231647, 248373, 101595, 221986, 83998, 247723, 63596, 231744, 133743, 128568,
    105693]
private theorem eq25 : m19 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, 1, -3) (0, 1, 1) c25 =
  m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16804, 167114, 59131, 39795, 63834, 50281, 176255, 22321, 40985, 141089, 31426, 24100, 96062,
    31801, 120592, 43401, 25126, 86480, 81138, 198720, 31880, 71000, 169960, 17038, 84830, 180739,
    128780, 7648, 95865, 41177, 178305, 100527, 217376, 159150, 30201, 8439, 24505, 114287, 1290,
    34328, 64314, 8526, 138316, 53533, 3000, 138530, 46607, 120431, 53551, 248389, 126951, 32233,
    114408, 205563, 39114, 61884, 150590, 152087, 201001, 55278, 110415, 248413, 62667, 14831,
    108516, 139704, 76130, 228760, 228783, 89453]
private theorem eq26 : m25 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 3, -5) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [16804, 22210, 23953, 59131, 39795, 63732, 78556, 77893, 25119, 127337, 28438, 135868, 95831,
    17296, 164195, 91617, 72647, 120871, 79701, 81138, 756, 128780, 155441, 25139, 17274, 18177,
    7648, 174434, 137815, 91413, 114408, 184497, 142288, 66606, 97835, 118296, 66268, 24497,
    150998, 105828, 184726, 51909, 201139, 222654, 2238, 98176, 176441, 46607, 120431, 126951,
    198804, 99620, 74329, 122030, 108112, 200225, 175965, 213477, 248178, 62667, 214528, 108516,
    215943, 133087, 76130]
private theorem eq27 : m25 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 1, -7) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [22210, 63732, 63834, 70295, 16838, 184554, 25119, 77893, 22321, 301, 31426, 193200, 135868,
    78556, 141089, 7866, 43401, 169960, 97835, 40985, 17354, 72647, 24100, 86480, 34328, 147496,
    81138, 24262, 167224, 71000, 118296, 24505, 120871, 44754, 91413, 128780, 176441, 53551,
    126951, 96467, 100527, 108112, 152087, 44150, 18894, 66268, 17960, 164195, 120771, 125104,
    7648, 174434, 137815, 41344, 84830, 41371, 51909, 201139, 45834, 120431, 248389, 137873,
    114408, 142288, 46193, 86699, 175881, 102446, 47131, 69590, 52916, 150590, 159164, 66606,
    201001, 55278, 103986, 62667, 108516, 215943, 139704, 228760, 89453]
private theorem eq28 : m25 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 3, -7) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [16804, 23953, 59131, 39795, 78556, 176255, 77893, 135868, 172740, 96062, 81398, 95831, 25126,
    164195, 86480, 113308, 234030, 91617, 17873, 105828, 128780, 25139, 72646, 17038, 79701,
    180739, 66606, 71000, 40502, 17274, 84830, 170556, 66268, 18177, 44835, 95865, 229783, 51909,
    178305, 222654, 107734, 46607, 53551, 82267, 99620, 207436, 217413, 175965, 247686, 55278,
    248422, 103542, 13021, 203884, 130915, 247150, 175640, 32856, 248178, 214528, 112660, 75933,
    76130, 111801, 187096]
private theorem eq29 : m25 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 1, -5) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [167715, 67959, 70295, 6863, 25023, 28369, 63794, 39788, 22321, 63834, 22264, 25119, 95799,
    7000, 33977, 65820, 31426, 23990, 40250, 33620, 40280, 30881, 22671, 188732, 59299, 40419,
    50443, 120524, 71000, 40985, 72647, 50401, 25101, 91512, 59464, 65829, 43401, 28426, 59232,
    44150, 187738, 169960, 29501, 24100, 81138, 207070, 141089, 364, 7866, 44289, 102077, 140243,
    134086, 197515, 17354, 198720, 120592, 72627, 50297, 124, 7648, 147496, 137711, 79460, 156589,
    167224, 120771, 128741, 179949, 72719, 164238, 24262, 105865, 41371, 114302, 98761, 59948,
    29479, 65960, 25265, 113307, 69024, 84830, 64314, 90721, 29168, 18894, 34328, 78699, 194709,
    91413, 149996, 61264, 34125, 8439, 114287, 70652, 72429, 29679, 18112, 137780, 8101, 147539,
    81437, 45048, 64281, 1058, 172771, 168907, 208776, 41390, 178305, 19162, 214383, 54099,
    180836, 25427, 7679, 7226, 175272, 174434, 120824, 86480, 41344, 8456, 40627, 200895, 81582,
    78016, 147441, 113612, 38985, 19722, 52101, 53551, 45460, 220605, 190079, 158999, 81807,
    175122, 52725, 3367, 73974, 158570, 100527, 141995, 61884, 35557, 142227, 163778, 126971,
    54115, 107112, 11660, 17960, 23159, 24505, 86064, 65332, 115140, 173695, 60343, 225676, 18978,
    201139, 60404, 162304, 2803, 184968, 102222, 210728, 107267, 53495, 98241, 195385, 173734,
    71197, 129593, 23330, 189953, 120431, 248389, 92260, 91448, 174475, 176671, 34824, 68863,
    86432, 9316, 220548, 9866, 225622, 242756, 114408, 69518, 205563, 32284, 235550, 224440,
    115703, 86699, 107966, 86087, 174570, 35769, 96311, 176283, 175880, 154765, 242774, 187452,
    164768, 248445, 100511, 35501, 47131, 127646, 40576, 127494, 26219, 10230, 86752, 106069,
    52918, 10272, 42286, 98213, 98802, 159150, 122330, 122005, 150590, 53231, 152087, 159164,
    10558, 100830, 205572, 117954, 243294, 243202, 248282, 77530, 74590, 248132, 243302, 201001,
    55278, 218737, 115061, 215009, 229050, 135139, 150142, 122679, 103986, 223718, 211537, 97042,
    247616, 62667, 183419, 107480, 131949, 104429, 107492, 248338, 243005, 166132, 212984, 248463,
    248465, 244504, 248359, 6050, 108516, 233689, 139641, 94893, 139704, 28334, 154316, 154405,
    49847, 238199, 83931, 58311, 40373, 228783, 84015, 247723, 63596, 133743, 89453]
private theorem eq30 : m19 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, 3, -3) (0, 1, 1) c30 =
  m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [50281, 167114, 33966, 44176, 43926, 17259, 126873, 22644, 455, 115134, 16922, 180716, 7063,
    127342, 7347, 163976, 40502, 18066, 59909, 128780, 248246, 117803, 63971, 59390, 41128, 17366,
    42420, 120661, 248493, 184628, 248503, 126842, 102468, 195499, 129664, 100886, 314, 24076,
    18199, 96062, 106616, 134106, 41181, 51651, 107714, 142274, 108042, 102749, 84941, 130032,
    187962, 64497, 2430, 11304, 53090, 62314, 130728, 190544, 48321, 248516, 41864, 206810]
private theorem eq31 : m30 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 7, -5) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [22210, 16838, 97487, 178296, 81323, 44176, 193200, 17259, 22534, 115134, 50305, 65028, 87650,
    170019, 72808, 128780, 117803, 22686, 91800, 162300, 312, 118296, 78810, 137815, 728, 193580,
    134106, 180739, 207013, 115280, 176441, 147591, 180901, 151576, 100884, 39216, 66268, 18199,
    200876, 164195, 45171, 127160, 60330, 51651, 76947, 173720, 209320, 108042, 207407, 170367,
    98291, 106736, 138445, 142288, 222415, 69231, 68648, 46973, 66940, 3790, 217407, 127726,
    128851, 93421, 176296, 220367, 62314, 130728, 122543, 248543, 190766, 228536, 146501, 236126,
    111337, 178867, 21590, 172112, 227085, 198481, 231647, 83998]
private theorem eq32 : m30 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 5, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [50281, 167114, 22210, 97487, 77893, 33966, 126873, 180716, 115134, 17259, 22534, 22644, 17296,
    7347, 117803, 91800, 17366, 7292, 128780, 314, 193200, 24076, 118296, 200876, 78810, 106616,
    244927, 126842, 195499, 102749, 20101, 100886, 39216, 128851, 99714, 18199, 41128, 45006,
    60330, 193580, 134106, 248503, 41177, 51651, 209320, 108042, 26555, 207407, 121359, 170367,
    52584, 29263, 106736, 119739, 222415, 187962, 64497, 2430, 23533, 151576, 61236, 225739,
    130728, 122535, 248543, 48321, 146501, 178867, 248548, 248571, 76130, 189575, 206810]
private theorem eq33 : m30 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 7, -7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [50281, 167114, 97487, 63823, 178296, 43926, 65014, 44176, 17259, 7063, 44717, 22534, 126873,
    180716, 7347, 163976, 59390, 91800, 78810, 81398, 7292, 42420, 128780, 24076, 127160, 107171,
    728, 134106, 180739, 120661, 248503, 207013, 8093, 126842, 115280, 51651, 195499, 100886,
    18199, 41128, 60292, 96062, 60330, 193580, 41177, 167366, 41248, 209320, 138530, 207407,
    170367, 102739, 119739, 222415, 66895, 187962, 64497, 69231, 23533, 217407, 53090, 151576,
    128851, 235714, 62314, 122543, 193166, 153131, 80427, 111337]
private theorem eq34 : m30 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 5, -5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [16804, 39795, 50281, 59131, 167114, 28369, 176255, 31426, 40250, 63823, 67993, 50443, 59299,
    71000, 63971, 59150, 22671, 65014, 17038, 17204, 7063, 126892, 221316, 102067, 27967, 63854,
    72646, 68333, 59264, 29501, 91594, 200637, 7292, 127403, 25126, 81398, 44632, 7866, 31801,
    238663, 170035, 79682, 119839, 198720, 227379, 214728, 65086, 45604, 34125, 66020, 31974,
    72429, 187352, 114302, 59733, 23159, 65933, 100404, 95865, 203120, 41177, 79753, 60163, 8093,
    169960, 187736, 114287, 113174, 71017, 84830, 229783, 17650, 66070, 194709, 207013, 29433,
    105828, 8097, 25427, 45048, 126842, 149938, 18195, 1197, 91863, 1290, 86480, 96062, 127160,
    172771, 208776, 127733, 47384, 11531, 30211, 10496, 38715, 1058, 60292, 248587, 115280, 18487,
    200895, 115342, 81578, 180243, 38977, 53551, 19236, 170494, 185008, 26107, 207113, 30201,
    35696, 164183, 50549, 17597, 86479, 1368, 8456, 8997, 78816, 170263, 178305, 34690, 60369,
    60812, 81724, 71159, 60864, 45310, 155481, 19084, 108942, 154670, 18550, 32218, 46010, 84695,
    160410, 32233, 145650, 9827, 19916, 225622, 26080, 99538, 25848, 176727, 52650, 174703,
    222415, 40084, 216302, 92493, 211204, 217376, 185171, 39176, 217413, 65565, 60637, 176258,
    10558, 195048, 65274, 54213, 67072, 11713, 10711, 74135, 10765, 109540, 32765, 47701, 18251,
    147620, 86292, 119207, 108025, 91873, 1590, 146839, 1616, 60893, 115210, 122296, 100847,
    192337, 60958, 134267, 26497, 189949, 194505, 8897, 46607, 207407, 78934, 168042, 60532,
    164598, 91448, 68863, 52551, 184797, 42661, 220548, 26066, 115476, 176851, 232252, 106426,
    179525, 11907, 53787, 3790, 66984, 35506, 40578, 130332, 101829, 172986, 61778, 11353, 61176,
    23533, 99678, 142332, 3920, 69356, 142179, 175902, 53090, 150590, 53265, 65285, 31093, 121639,
    3539, 34939, 2566, 10773, 85126, 134400, 247057, 54647, 248607, 54693, 74590, 248132, 232338,
    151348, 178580, 88601, 55278, 122543, 195799, 242944, 13023, 135139, 62374, 203884, 193166,
    130915, 20791, 64673, 204308, 122743, 83380, 137655, 145881, 210281, 247094, 36717, 39477,
    71976, 148431, 235682, 13660, 112882, 204402, 110415, 13749, 182590, 174739, 201181, 217815,
    224470, 193881, 48120, 222944, 36864, 36911, 233435, 175640, 156859, 247616, 216496, 248619,
    171610, 248636, 223085, 169815, 234240, 150645, 80413, 186446, 112660, 48819, 194979, 166457,
    221868, 246810, 105047, 248649, 223307, 213908, 95103, 49468, 67710, 140898, 248381, 21885,
    221986, 63570, 89297, 248671, 63596, 16583, 172600, 182177, 223487, 247251, 158880, 202964,
    77873]
private theorem eq35 : m19 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, 1, -1) (0, 1, 1) c35 =
  m35 := by decide +kernel
private noncomputable def c36 : List Nat := [6798]
private theorem eq36 : m35 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 3, -1) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [44104, 25023, 39788, 7000, 22264, 117521, 72627, 77, 95831, 225218, 50394, 120524, 178296,
    22686, 68986, 40419, 22534, 59464, 212449, 17274, 17796, 203937, 33620, 201286, 50297, 168355,
    167185, 197515, 25139, 65829, 17076, 28644, 193207, 184689, 25383, 44835, 7521, 189697, 51069,
    34419, 50320, 50409, 120784, 81654, 86220, 41203, 17190, 86039, 78810, 38723, 68010, 113308,
    179949, 101955, 72719, 17873, 64314, 8429, 107283, 150359, 29169, 200871, 1210, 45274, 41015,
    79701, 193580, 24354, 121721, 212476, 34824, 9357, 233928, 61642, 82267, 73674, 74086, 198842,
    91327, 118846, 88317, 18177, 8267, 25891, 81437, 86064, 91800, 29479, 65960, 225676, 180782,
    141845, 200145, 173720, 113861, 64403, 107267, 99365, 146707, 89784, 19886, 225654, 121437,
    238997, 46783, 69518, 81057, 138445, 99620, 3367, 73972, 175965, 202062, 106803, 138270,
    163134, 19565, 142075, 114626, 213421, 248676, 159639, 160139, 247351, 159234, 247150, 56053,
    193938, 106196, 94893, 186715, 218871, 166483, 33224, 179689, 111801, 247723, 30779, 105693,
    247038, 80659, 175537]
private theorem eq37 : m35 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 1, -3) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [167715, 25023, 22264, 39788, 7000, 22321, 108756, 33559, 141089, 40280, 23990, 178296, 117521,
    33977, 126873, 50394, 163989, 43926, 22686, 65820, 16922, 33620, 40419, 120524, 59390, 59464,
    163924, 81138, 50297, 312, 22534, 72627, 197515, 50320, 65829, 128741, 137743, 101955, 72719,
    31880, 41203, 50409, 17190, 86039, 78810, 42420, 201974, 64314, 24076, 24505, 28628, 25891,
    68010, 173959, 193580, 180782, 64336, 2840, 107293, 114408, 69518, 138445, 159150, 41128,
    86064, 29479, 120824, 65960, 34328, 179134, 90721, 61306, 225676, 41390, 8526, 164365, 108537,
    138316, 25777, 107267, 53533, 41248, 194064, 23330, 109563, 174475, 34824, 9866, 19995,
    242756, 109243, 61642, 146687, 187800, 3367, 73974, 158577, 42286, 100527, 141995, 61854,
    39114, 61884, 126971, 219222, 170692, 74086, 213421, 247351, 153131, 248188, 106196, 208149,
    239040, 107492, 108516, 94893, 179689, 247723, 133743, 105693]
private theorem eq38 : m35 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 3, -3) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [6798]
private theorem eq39 : m35 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (8, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [30845, 44104, 63772, 169385, 100707, 25033, 24058, 23990, 110, 29346, 126, 33977, 97622, 40771,
    30920, 167140, 137409, 176241, 221316, 41989, 86144, 25252, 22724, 184562, 67997, 72412,
    17268, 22620, 29467, 164036, 87625, 87640, 200664, 90903, 100736, 68031, 129299, 234016,
    50930, 50830, 78294, 80716, 38733, 17742, 86480, 120864, 188758, 151683, 81654, 81485, 96217,
    18926, 73040, 8295, 44750, 8221, 73093, 128600, 70750, 44904, 86201, 24243, 146800, 172811,
    71108, 60260, 78615, 17836, 51247, 84830, 113034, 193429, 8048, 147530, 33748, 193592, 120784,
    50549, 18057, 117592, 17650, 72890, 44974, 87429, 84621, 96047, 81439, 112345, 19598, 113174,
    66022, 18305, 96408, 1142, 95993, 206488, 79865, 121142, 200145, 164410, 176818, 71208, 46609,
    160268, 92244, 86517, 45984, 23388, 38681, 151986, 141891, 52551, 109088, 1842, 41204, 60812,
    209251, 9680, 214788, 26497, 136101, 217336, 2302, 73805, 121290, 227091, 46644, 79592, 18621,
    23432, 187420, 101016, 168963, 60795, 164298, 136779, 164321, 113383, 115263, 170450, 189953,
    26035, 163723, 106680, 184743, 213241, 203773, 32135, 92338, 125643, 98274, 174270, 26066,
    154697, 222415, 115407, 118499, 96564, 100418, 35417, 61156, 46957, 52790, 11290, 96713, 3303,
    31020, 197625, 187396, 122077, 198925, 24754, 136352, 12028, 151254, 93400, 53286, 18824,
    26920, 10583, 82516, 138256, 96372, 11710, 10773, 62058, 115678, 47302, 168949, 81613, 38845,
    41266, 183243, 19916, 80013, 233928, 9436, 176729, 101175, 183280, 26656, 140499, 3094,
    193700, 35371, 26684, 35403, 129652, 80982, 176287, 73860, 246367, 28227, 52765, 66469,
    137433, 226634, 96676, 108968, 11917, 100504, 24673, 190270, 2457, 174074, 3813, 121484,
    196888, 195071, 29273, 39087, 185241, 142003, 32330, 108137, 183591, 176303, 11660, 151282,
    2562, 213059, 122396, 54309, 211321, 38864, 216343, 66630, 112437, 134400, 211338, 178363,
    19831, 23060, 170397, 9841, 53600, 9405, 182401, 90756, 82166, 77333, 134754, 102441, 3288,
    42673, 3790, 79036, 127674, 170599, 32620, 160098, 151188, 222674, 108673, 100873, 180920,
    176258, 152111, 146462, 212800, 237453, 159851, 231324, 248695, 165165, 65625, 71766, 54932,
    74719, 180062, 116156, 232330, 67156, 151348, 207525, 39361, 151370, 195720, 185630, 248717,
    109883, 125958, 248731, 193843, 248743, 248765, 162792, 248783, 206907, 248788, 241052,
    240410, 248807, 222785, 248828, 248840, 135206, 184119, 79208, 246203, 187467, 23650, 120164,
    248857, 219578, 55616, 233313, 62560, 232440, 128684, 146484, 246534, 144208, 14626, 104357,
    148526, 94299, 193420, 209728, 111296, 75551, 231112, 104465, 37385, 182701, 75601, 204928,
    197198, 189319, 5900, 28292, 181697, 30558, 148600, 37419, 235048, 211754, 14985, 33066, 6086,
    178920, 179627, 49066, 153667, 248874, 223218, 248883, 137235, 248910, 248914, 144553, 139610,
    75848, 243810, 63313, 248939, 191549, 33901, 128396, 21643, 127079, 172081, 132811, 216004,
    247295, 128403, 144727, 179909, 57538, 98668, 49256, 179661, 243388, 124170, 166493, 221873,
    212707, 230234, 247442, 83607, 151463, 149727, 247216, 133200, 49571, 154334, 140898, 111791,
    140044, 133262, 221093, 186858, 161780, 49638, 33343, 162648, 226126, 220163, 76220, 133387,
    49717, 178078, 15930, 175491, 105337, 105358, 178964, 230985, 166688, 174937, 105394, 166734,
    198298, 76416, 237475, 148975, 105498, 140140, 187087, 58631, 207302, 205473, 23919, 237032,
    246982, 156275, 127321, 248954, 223796, 154496]
private theorem eq40c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [238892, 240238, 242219, 162146, 167024, 84113, 205540, 38399, 146520, 158880, 172687, 135828,
    241769, 40208, 223524, 124814, 248965]
private theorem eq40c450 : m40c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1)
  c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (2, -1, 1) (0, 1, 1) (c40c0
  ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [6798]
private theorem eq41 : m40 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, -1, 3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [6798]
private theorem eq42 : m40 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, -3, 1) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [6798]
private theorem eq43 : m40 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, -1, 1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [6798]
private theorem eq44 : m40 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (4, -3, 3) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 23 dirs17 dirs23 (1,2,4) (2,1,1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-1,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-3,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-1,-3) (0,1,1) R03.union m3 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-3,-1) (0,1,1) R03.union m3 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done3 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,-1,-1) (0,1,1) R03.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-5,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-7,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-5,-7) (0,1,1) R03.union m8 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-7,-5) (0,1,1) R03.union m8 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,-3,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-1,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-3,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-1,-7) (0,1,1) R03.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,-3,-5) (0,1,1) R03.union m13 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,-1,-3) (0,1,1) R03.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,-3,-1) (0,1,1) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done2 : Certified 17 23 dirs17 dirs23 (1,2,4) (2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done18
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,7,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,5,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,7,-3) (0,1,1) R03.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,5,-1) (0,1,1) R03.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,3,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,3,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,1,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,3,-7) (0,1,1) R03.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,1,-5) (0,1,1) R03.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,1,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,7,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,5,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,7,-7) (0,1,1) R03.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,5,-5) (0,1,1) R03.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,3,-3) (0,1,1) R03.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,3,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,1,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,3,-3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,2,4) (8,1,-1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,1,-1) (0,1,1) R03.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,2,4) (2,1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,-1,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,-3,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,-1,1) (0,1,1) R03.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,2,4) (4,-3,3) (0,1,1) R03.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,2,4) (2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done19
    done40

theorem complete : Certified 17 23 dirs17 dirs23 (1,2,4) (1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo2.R03.PosX
