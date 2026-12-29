/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R06Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R06.PosX
/-- Packed bitset 0 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask0 : Nat := sunMask% [
  "f7f2e3f5c4f0f58080g15/cccf5f000fd8ab9fd88c0f7a222ffa223fd9e88f5e64ffffffff580f0fff66ff",
  "5800ff5a013bbbbbf8fccf9g18/cdf89889999a898ab9ffffffc9889c8b889b9b8c98cdeedcg14/dcdcb98",
  "89f89f899f3c28513c031038081g12/07f0898790058f9ab993982503f0014fc4458f8f835ff7f5ffffff1",
  "380f1f7d5fdf3802f13a4114f80df23e23ffdc4dg13/05f49f81901f01823f91995f45d47f09f01f81f49f",
  "75ff5ffffffff180fffddc5f31c01f23a23g217/33b3fb33e23a3ba2g14/bffafab3b22a7fe67fb3ab2fb3",
  "f22a7fee6fb3a6aafffeeeffffff33a3fff7f66e33a22fffffff03908003df38g18/07f18ff3900003923f",
  "a39f00cb90004b9f0583948147f644ffffff9390f05fd4447bd01f0bb111a38a80a1ee30b18a80g12/a5fa",
  "80b39a41ffffffa18a00efce46a98a01f98e80f5ee44ffffffb1fbf1f7df44b18a0g115/89caf80fea3fab",
  "aaaag12/05fb80ffffff0f8a31d5df550f8a00098b01c5fed4ffeec4ffffff118af055df55ffffff11aa11",
  "f1f2a0f9cabaf1c280g15/6c4f19210ffc2f1f38a00f18300f98321f5c6c6f5f644fffffff1f2f0fffffff",
  "3f22ff9af9903848003c0300380cg13/47ff808391f0f38231838c4047c46f0b80f3c794f047e644ffffff",
  "1380f677f66633800f03af31a98c8889ccbaabaeaag12/9dfdb9d99d9d89ceb9999dd9898c88c98c89c98c",
  "c8ddeeccffffff998cf8dddcccffffff8bfcfdg108/0185afffffff03f188g18/81b112f1f331f1c902218",
  "90009c105b195f14fe744ffffff9185f477f76671810f01a111ffffff23e6b2e7e6e6g12/27f2e2afb222a",
  "baabba3aa2g13/e7e6ef77f777ffffff33a3f277f76f33a22f33a23321f08021e0b13f9191g12/35f0f0a1",
  "90902ff2b1a3aaaf2188a0ab8889a18481f5e6c4ffffff3191f175d4c43182ff21a091f1e880f5c8b0f1ca",
  "80g13/df880f1f810f9cfb9f1e8f0f1d931f9c80ff3eea2f5ee44ffffffffc9f0f5ddd4f1cd0ff1e855058",
  "080fdf8b867a2e2g12/15f08085910145c6758588001591110d9001f7afa3cfeeccg12/55d44cffffff05e",
  "011"]

/-- Packed bitset 1 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask1 : Nat := sunMask% [
  "f7f2e3f5c4f0f58080g15/cccf5f000fd8ab9fd88c0f7a222ffa223fd9e88f5e64ffffffff580f0fff66ff",
  "5800ff5a013bbbbbf8fccf9g18/cdf89889999a898ab9ffffffc9889c8b889b9b8c98cdeedcg14/dcdcb98",
  "89f89f899f3c28513c031038081g12/07f0898790058f9ab993982503f0014fc4458f8f835ff7f5ffffff1",
  "380f1f7d5fdf3802f13a4114f80df23e23ffdc4dg13/05f49f81901f01823f91995f45d47f09f01f81f49f",
  "75ff5ffffffff180fffddc5f31c01f23a23g217/33b3fb33e23a3ba2g14/bffafab3b22a7fe67fb3ab2fb3",
  "f22a7fee6fb3a6aafffeeeffffff33a3fff7f66e33a22fffffff03908003df38g18/07f18ff3900003923f",
  "a39f00cb90004b9f0583948147f644ffffff9390f05fd4447bd01f0bb111a38a80a1ee30b18a80g12/a5fa",
  "80b39a41ffffffa18a00efce46a98a01f98e80f5ee44ffffffb1fbf1f7df44b18a0g115/89caf80fea3fab",
  "aaaag12/05fb80ffffff0f8a31d5df550f8a00098b01c5fed4ffeec4ffffff118af055df55ffffff11aa11",
  "f1f2a0f9cabaf1c280g15/6c4f19210ffc2f1f38a00f18300f98321f5c6c6f5f644fffffff1f2f0fffffff",
  "3f22ff9af9903848003c0300380cg13/47ff808391f0f38231838c4047c46f0b80f3c794f047e644ffffff",
  "1380f677f66633800f03af31a98c8889ccbaabaeaag12/9dfdb9d99d9d89ceb9999dd9898c88c98c89c98c",
  "c8ddeeccffffff998cf8dddcccffffff8bfcfdg108/0185afffffff03f188g18/81b112f1f331f1c902218",
  "90009c105b195f14fe744ffffff9185f477f76671810f01a111ffffff23e6b267e6e6g12/27f2e2afb222a",
  "baabba3aa2g13/e7e6ef77f777ffffff33a3f277f76f33a22f33a23321f08021e0b13f9191g12/35f0f0a1",
  "90902ff2b1a3aaaf2188a0ab8889a18481f5e6c4ffffff3191f175d4c43182ff21a091f1e880f5c8b0f1ca",
  "80g13/df880f1f810f9cfb9f1e8f0f1d931f9c80ff3eea2f5ee44ffffffffc9f0f5ddd4f1cd0ff1e855058",
  "080fdf8b867a2e2g12/15f08085910145c6758588001591110d9001f7afa3cfeeccg12/55d44cffffff05e",
  "011"]

/-- Packed bitset 2 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask2 : Nat := sunMask% [
  "ffffeg30/eg10/bg11/baffffbfffffecffffefffffffffdg29/cg26/eg18/cffdfcg14/eg21/bfa9bfaff",
  "9ffffffefffcg24/3g28/d75g10/7g10/d1ffffddffffe12fffbfffefefffaffbg20/ag14/bffffffffcff",
  "dffbffbffcg19/c9ffffddffbff9ffffebg224/bfeg21/bffffaffffff7fff7fffffffbfff3b7fff7fffef",
  "effffffeffffff7fefffffff7g43/bffbffffffff7ff37g11/df7fff1g10/7f6ffffff9ff5ff5ffff5fff1",
  "ff1ff1ffefefffafeg21/eg23/efffffbffbffffeg15/bffbffffdfffffcg147/bffbf3fffffffffbf3fff",
  "fff1fabffffdg14/6ffffff5fcg15/9fbfffffffefffeg24/7g11/bg10/bbdg10/7dffff7g11/3g11/76ff",
  "fbfffffffeffffbg25/bg10/33ffffffffed7fffdffffffdg17/9ffffff77ffc93fffeg57/cffdffffffff",
  "cfededg14/efffdfddfdg166/77g10/dfbfff9g12/7g16/777fff3f3g113/efffef3feg21/bffffbffffff",
  "7ffff3ffffff6fafbaffffffffeffffffff7g24/bfag219/"]

/-- Packed bitset 3 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask3 : Nat := sunMask% [
  "g249/7g28/dfdg21/ddg11/dg14/bg23/bg23/dffdffbfffffdg20/dfffffdfffffdg230/bg23/bg23/bg3",
  "9/7g43/bg59/7ffff7ffffff3ff7ffffffffbg77/bfffffffdfffffdg171/9fffffffdg21/dfdg77/bg12/",
  "7g100/dg99/dffdffffffffdffdg20/dfdg187/dg29/77ffffff3g119/bg49/bg45/bfbg219/"]

/-- Packed bitset 4 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask4 : Nat := sunMask% [
  "g162/cffdg38/bfbdffaffdg116/ag23/bg23/cffdffbfffffcg19/cdfffffdfffffdg230/bg23/bffffbf",
  "fffff7fff7g39/efffffff7g43/bg11/7ff77g43/7ffff7fff7ff3ff7ffffffffag47/eg29/bfffffffdg1",
  "77/5fffffffdg23/eg17/bg36/7g35/7g29/7g43/bg11/bffffffffefffffdg35/dfffffeg57/cg11/cffd",
  "g16/efffffdg169/7g11/dfbfffdg29/77ffffff3g119/7g47/6feg267/"]

/-- Packed bitset 5 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask5 : Nat := sunMask% [
  "g35/eg35/cg14/dg75/eg19/eg23/bbffaffbg116/ag23/bg23/cffdffbfffffcg20/dfffffdfffffdg230",
  "/bg23/bffffbffffff7fff7g13/7fff7g12/effffffffefffffff7g43/bffbffffffff7ff37g13/7fff5g2",
  "5/5ffff5fff1ff3ff3ffffffffag47/efffffbffbg20/bffbffffdfffffdg150/bfbfffffffffbfbffffff",
  "dfffffffdg21/dfcg15/bfbg48/bg23/7fffff7g23/7g17/bg25/bg11/bg10/7fffdg24/bg10/db7fffeg6",
  "9/cffdg16/efffdfdg170/7g29/7g16/777fff7f3g119/3g23/bffffbffffff7g11/6g22/7g24/bfbg219/"]

/-- Packed bitset 6 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask6 : Nat := sunMask% [
  "g116/dg45/dffdg38/bfbdbfbg13/dg78/dffffddfffffdg14/bg23/bg23/dffdffffffffdg19/ddffffdd",
  "ffbffdg230/bg23/bg27/7g25/7fffffffff7g43/bg59/7ffff7fff7ff3ff7ffffffffbg77/bfffffffdg1",
  "77/dg86/7g24/dg10/7g17/7g11/77g64/dg11/dg17/dg10/ddg62/dffdffffffffdffdfdg20/ddfdg178/",
  "dg35/77ffffff3g437/"]

/-- Packed bitset 7 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask7 : Nat := sunMask% [
  "g139/dffd9cdddfeafeg15/abefff9bfdfcfdefdg18/eb99dff8dfdd9g114/ebe7g20/9dfddfffffff8dd7",
  "7f999d7fffffff89fd5f89f5fffdffdffffffff9c5fffddd5fb9d57faff77g223/bbfffag18/bffffbffff",
  "ff7fef7fb3af6fffffff7fff7g11/eeffffff33effff7ff6eg42/9ffdcffffdfa17f77g13/5bff5f9bfdg1",
  "4/97f5ff5ff7c47bf5ff3ff7f3ffffffa3effab3ffccg12/bdffc8ff9febffffffabafeeffffffffcf5fff",
  "fffffdffccffffffb1fff9f7df5cb99f7g121/8fefffabffeeg24/0fcf7fd5df7fffffff0bcf5g37/1faf5",
  "g115/17ddf113g16/dfffd9dfddg20/9bddffd7fdfdffffd5fffffff3fdf777ff77bbdd7ffffff3fffffff",
  "9cdfabbffeag12/9dfdfdf99dff9ddfffd99dfdfffffffbefffddfdfdffffccffffff99cdf8ffffeefffff",
  "fdffdfdg124/d9g18/99bffff5ff7g14/ddfdfb1fff5fffff5ffffff91dff5f7ff77ffffff55ff55g114/6",
  "deff5g19/dfffeeddffeffffffffefefffffffffcfdffdfff7fffff7ffffff75dff5ffdfccffffff65ffd5",
  "fffffff5cffff7g23/dfffffdcffff5eg11/ef7ff7fffffdefdfffffffffcffff5dfdffddfeff5ef5g12/b",
  "67f7f7g12/bfffefafbfff67e77fb7bf77ffffffafff7ff7fff7ffefeg17/eg13/"]

/-- Packed bitset 8 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask8 : Nat := sunMask% [
  "g143/bffffffbg23/dffdfcg24/bfbdff8ffdf9g114/eg23/bg11/bg17/bffddfcffdg16/cdg11/dg230/b",
  "ffffag18/bffffbffffff7g17/7fff7g12/effffffbfeg51/bg11/3ff7g14/7fff5fdffdg14/9ffdg11/5f",
  "f3ff7f3ffffffffefffbg17/bg31/dg21/bg143/bffffeg42/bfdfdg37/1fag122/9g23/bg26/dffffffdg",
  "17/dg10/ddfffffff3g66/dffdg14/bfeg193/dg12/7g11/dg12/7g119/7ffff5g65/7g168/bg43/eg33/"]

/-- Packed bitset 9 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask9 : Nat := sunMask% [
  "g143/9ffffffefeg21/dffffcffeg27/effffbg114/eff7g32/eff77fffff7g13/eff5g16/c5g11/5fffff",
  "77g228/eg23/bffffff7fef7g13/7fff7g12/effffffffeg63/7ff77g13/7fff5fdffdg14/dffdffffffff",
  "7ff5ff7ff7f3g11/bffffdcg17/9g41/cg144/cfffffeffffeg24/efff7fdfff7fffffff7fff5g37/5fff7",
  "g115/5ffff9g23/bg30/dffffdfffffdg11/7g17/3g11/bg18/dffdfdg12/dfddg14/dffdfdfffffdg184/",
  "7g15/dfdffffff5fffff5ffffffffdff5g12/5fff55g114/6ffff5g59/7fffff7ffffff7fdff5g12/6fffd",
  "g45/efffffeg13/7fffffffffeg11/cg33/6ff7f7g24/6ff7g18/7ffffff7ffeg33/"]

/-- Packed bitset 10 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask10 : Nat := sunMask% [
  "g143/bffdffebg23/dffffcffeg21/bfffff8ffff9g114/eg23/bg11/bff77f9f9g15/eff5g16/cdg11/57",
  "fbff7g224/bffffag23/bffffff7fff7fffafffffffff7fff7g12/effffffbfeg51/bffffffffdfa3ff77g",
  "13/5fff5fdffdg14/9ffdg11/5ff3ff7f3g12/bg17/bg65/bg131/bffffeg28/7g13/9fff5g37/1g122/df",
  "9g23/bg33/dg17/dg12/7ffffff3g38/9dffbfffffdf9dg14/dffdg14/bfeg15/dffdg148/bfffffff7g17",
  "/dffffff5fffff7g11/dg12/7g119/7ffff5g23/efffffeg29/7fffff7g24/eg125/eg17/bfffffffbg21/",
  "bg13/eg33/"]

/-- Packed bitset 11 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask11 : Nat := sunMask% [
  "g139/dfffbffffffbg17/bfffff9ffffcg24/bdffff8dfff9g138/9dfdg26/bffddfadfdg15/dcdffffddd",
  "fbffdg235/eg23/bffffff7g41/3beg51/bg11/37f7g20/bbg16/bfffff7ff7f7fff7ff3ff7f3ffffffaff",
  "ffbb7fffcg13/dfffag26/dg22/5ffffffdf7dg132/bbfffeg24/5g59/1fag117/1ffff91g22/bg24/bfff",
  "ffdg23/7fff77bg10/3ffffffffeffag18/9dg10/ddg22/dffffdg12/bbeg146/9g25/7g18/dfdfb1fff7f",
  "ffff7ffffff91dff5f7ff77ffffff77fff7g114/6dfff5g59/7fffff7g25/dfffdfffffff5cg34/dg30/eg",
  "11/cffffddfdg25/67fff7g12/bg11/77g23/7fff7ffeg33/"]

/-- Packed bitset 12 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask12 : Nat := sunMask% [
  "g15/4f0g17/efff6f2ffffffff9dfeffb6fffff7fffffffcfff6g11/eg11/6ffffb4g37/bfffffebg11/cf",
  "feffffffffdfeefcffeeg23/eff8ffef9g114/affeg20/bffeffffbeffbfffff9f9fffcffcff9ffdffcffc",
  "g16/ccg11/dg230/bffffag18/bffffbffbf6e7fff7fbfafefbfffff7fff7g12/effffffbfeg51/bffffff",
  "ffe723ff77fbfffecffffdf5fff5g19/9ffcffffffff7ff4ff3ff7f3fffffffffefffffeg17/efffffeg14",
  "/effeffbfdg12/effffffffbg11/bffeg131/efeg29/7ffffff1ffe5f9fff5g19/dffeg14/1ffff7g11/af",
  "ff6f2g15/efefff676fff7f3ffaeeeffbg11/e6e6fff6f6fffffffffeg11/eg19/9g23/bfffff7fffffbg1",
  "0/7fffdffffffff7g14/dg13/7ffffff3g15/eg22/bfffbfffff9f9dg14/cfeceg13/bfeeg14/8ffcg149/",
  "77ffff773ffffefbfffdfffffdg12/6g18/7ff77f3ff7ffffffff3ff7f3fff6f6g12/bffefaffbfffbffff",
  "bafeeeg13/efefeffff7g10/eg15/3ffefbffffff3ff7f1g18/bffffbfffefafff7f3affeef2faeg10/e6f",
  "7fff7f7g18/bffeffbfaeg218/"]

/-- Packed bitset 13 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask13 : Nat := sunMask% [
  "g15/6f6g17/efff6f2g11/efff6fffff7g11/6g11/eg11/6fffff6g37/bfffffebg11/effeg10/efffffeg",
  "24/effaffeg116/affeg20/bffeffffffffbfffffbfbfffeffeffbfffffeg20/eg242/bg23/bffffbfffff",
  "f7fff7fffafefbfffff7fff7g12/effffffffeg51/bfffffffff7f3ff77fbfffeeffffff7fff7g34/7ff3f",
  "f7g17/eg17/efffffeg14/effeffbg23/bg14/eg131/efeg36/bffeg29/eg14/bg20/6f2g15/efefff676f",
  "ffffbffafeeffbg11/e6effff6f6g65/bfffff7fffffbg10/7g41/7g22/eg22/bfffbg23/efefeg15/eeg1",
  "4/ag153/7fffff73g29/7g18/7fff7f3g11/3ff7fffff6f6g12/bffefaffbfffbffffbffeeeg13/efefeg1",
  "5/eg15/3ffeffffffff3g23/bffffbfffffafffff3ffffef6fbg11/effffffff7g24/bfbg219/"]

/-- Packed bitset 14 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask14 : Nat := sunMask% [
  "g35/efffffaffffffffbffeffbg14/eg32/bg38/bfffffebg11/eg13/effeffeg27/affffbg114/eg23/bg",
  "11/bfffffbfbfffeg275/bffffag18/bffffbffffff7fff7fffafefbfffff7fff7g12/effffffbfeg51/bg",
  "11/3ff77fffffefffffff7fff7g19/bg14/7ff3ff7f3g54/eg29/bg11/bg136/eg36/bfff7fffff7g37/bf",
  "fff7g11/afffff2g17/eg14/afeeg14/efe6fffff6g41/bg23/bg22/7g12/7g28/7ffffff3g38/bfffbfff",
  "ffbfbg15/efefeg13/bfeg15/ag158/77g30/7g18/7fff7f7ff7ffffffff3ff7f3fff7f6g12/bffffbffbf",
  "ffbfffffafefeg13/efefeg31/bffffbffffff7ffff7g29/eg10/ef6g13/eff7fffff7g246/"]

/-- Packed bitset 15 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask15 : Nat := sunMask% [
  "g15/eg19/efffffbffffffffbffefffeg17/eg11/eg11/effffbeg37/bfffffebg11/effeg10/efffffeg2",
  "4/effaffeg116/effeg20/bffeffffbeffbfffffbfbfffeffeg29/eg242/bffffag23/bffbffe7fff7fffa",
  "fefffffff7fff7g21/eg51/bg11/3ff77fffffeeffffff7fff7g37/3ff7g17/eg23/eg14/effeffbg35/bf",
  "feg131/efeg29/7fffffffffeg29/eg14/bg16/afffff2g15/efefffffffff7f3ffafeeg14/e6effffef6f",
  "ffffffffeg11/eg19/bg23/bfffff7fffffbg10/7g41/7g22/eg22/bfffffffffbfbg17/efeg15/eeg14/a",
  "ffeg150/7fffff73ffffeg24/6g18/7fff7f7g11/3ff7f3fff7f6g12/bffefaffbfffbffffbefeeeg13/ef",
  "efeg31/3ffeffffffff3ff7f3g18/bffffbfffefaffffffaffeef6ffeg10/e6fffff7f7g18/bffeffbfag2",
  "19/"]

/-- Packed bitset 16 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask16 : Nat := sunMask% [
  "g143/bffffffbg11/cg11/dffffcffeg27/8ffff9g114/eg23/bg11/bg11/cffdffbfffffcg19/cdg11/dg",
  "230/bg23/bffffbffffff7fff7g13/7fff7g12/effffffffeg51/bg11/3ff77g13/7fff5g19/9ffdg11/5f",
  "f3ff7f3g54/eg29/bg148/eg36/5g47/1ffff7g69/7fffff7g67/bg22/7fffdg37/7ffffff3g66/cffdg14",
  "/bfeg15/8g159/7g11/dfffffdg12/7g24/7g119/7g47/6feg20/7g246/"]

/-- Packed bitset 17 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask17 : Nat := sunMask% [
  "g108/bfbfffffcg33/afaffbffffffcfcfffffffff9ffdfcg21/dffbfad9faffdf9g108/cfafdfafeg21/b",
  "g11/eg11/cfdfffffffff8ffdg16/8dffffddffbffdffffeg224/bbffffabg17/bffffaffffff7fe7g11/7",
  "6g12/eg12/3fa7fffff77g23/7ag18/bg11/3ff7ffffffffeg11/affff7g12/bfffff7ff777fff7ff2ff7f",
  "3ffffffaffff0fffffeg12/bffff2g20/dg14/4g12/bfffffffdff5g132/bffffag24/5f8ff9ffffff7fcg",
  "14/6g12/3fafffffdff5ffffffffaff9ffffefffcg47/d74g10/7g17/7g11/76fffefffbfefeb3fd731bg1",
  "7/7ffff3ffffffffc7b9ffffffdfcfffffffffdffdg14/5ff5ff7ff7773fc5ffffeff1ffffffefefbag18/",
  "bffffbffffffcfcffdffffffcfdfcfffffffcffdfdg12/bf8dffffddfdg120/9f9g14/bg38/dfdg25/9f9f",
  "ffffff77ffffff3fbff3g108/effffd6feff5g42/6fcfeg48/dffedcdffcfb8fffffag17/affffffffcfb9",
  "ffffffffdg29/cfffffddfdffcdffffedffdfeffdffffffeffffeg12/3ffffbffffff4feffdffffff5g35/",
  "5ffffdffffff8feff9"]

/-- Packed bitset 18 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask18 : Nat := sunMask% [
  "g116/cg45/efeg39/bfad9faffdg140/bg35/9g19/cdffffddffbffdg230/bg23/bffffeffffff7g15/7g2",
  "5/3fefffffff7g43/bg11/7g23/bffff7g12/bfffff7ff7f7fff7ff3ff7f7ffffffag28/6g35/6g12/bfff",
  "ffffdff7g162/5g11/7g29/7feg29/cg48/77g10/7g17/7g11/76g16/73g24/7g10/bg22/dg17/5g11/5ff",
  "fffff7g42/dg11/eg11/cg19/efffffdg225/3g121/eg45/efeg267/"]

/-- Packed bitset 19 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask19 : Nat := sunMask% [
  "g150/bg53/bfbd9faffdfbg138/bg55/cdffffddffbffdg235/eg18/bffffbffffff7g41/3fefffffff7g2",
  "4/ag18/bg11/3g41/bfffff7ff7f7fff7ff3ff7f3ffffffaffff3g18/bffff2g56/dff7g162/5g49/dff7f",
  "fffffffag117/3fdffbg18/7ffff3g51/dff7fff77bfddffffeff3ffffffffeffag30/dg41/bfeg213/bg1",
  "37/6g109/cg37/bg39/cfffffddffffddfffffdg32/3ffffbffffff7g59/affffb"]

/-- Packed bitset 20 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask20 : Nat := sunMask% [
  "g174/9ffdfcg24/bfbdffaffdf9g114/ag23/bg35/8ffdg16/cdffffddffbffdg230/bffffag18/bffffbf",
  "fffff7g41/3fefffffff7g43/bg11/7ff7g20/bg17/bfffff7ff7f7fff7ff3ff7f3ffffffaffffag18/bff",
  "ffag35/cg12/bfffffffdffdg162/5g61/ag122/1g23/3g33/dg17/dffffff77ffddffffeff3g42/dg23/c",
  "ffffdg12/bfeg223/77ffffff7g119/7feffdg95/dg216/"]

/-- Packed bitset 21 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask21 : Nat := sunMask% [
  "g108/bg92/dffffffffaffdfbg110/bg27/bg55/8dffffddffbffdg229/bfffffeg18/bffffaffffff7g41",
  "/3fa7fffff77g23/7eg18/bg11/7g41/bfffff7ff7f7fff7ff2ff7f3ffffffaffff7g23/2g48/bfffffffd",
  "ff7g162/5f8ffbg44/dff7g120/bffffb3ff73g19/7ffff3g48/5ff5ffffffff7ff5fffffff3ffffffffeg",
  "33/dfcg41/efffffdg123/bfbg219/6g105/efffcg35/cg41/cfffffddffffddfffffdg32/7ffffbffffff",
  "7g47/7g11/effffb"]

/-- Packed bitset 22 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask22 : Nat := sunMask% [
  "g109/c21g11/312f5f11df42116fdf99bf6a332f6633affffffff5554f511f1fc47dffc8fdff59f1g14/51",
  "11ff6f333f44dfffffffff093f2f1f1f9f165f6f9f9fbf623f6f233faf001f4ff55f5f113f1f4f5f6f00ff",
  "8fbbffbf0f1f0fffffff001fff4f1f1fc21fffffffff49f12f5f319fffffffcf99ef6a332f6633af55115f",
  "f4575fffffff4455ff40f58f55555f40111fffffff4411ff4f11fff27g10/3772fff77fff2776fffffafff",
  "772ff27fafff776ff6776ff37ffff6f76ffaffaff3f73ff277affffffffafffff2773f153fffffffff1571",
  "3f1f11df17f15f9f99bf77777g14/5555ff51f9fdddddf15f59f1d511f1513ffffffff1511ffdd99ff44dg",
  "15/1f9fdffb9f5fafbfaf22bf6f66ffef00ff5ff4df4f159f1fffffff00ffaf11df1f009fffffffff509ff",
  "ff2ff3f1fbfffffffff0ff12f1f11df0f114f8f99af6f776fafbbag10/56f5fff5f5f5d7fffffff9f591f0",
  "f511fffffff0f11ff4f191f011fffffffff1f31ff1f11ff231fffff99ff3333ff2333ff0919fffdddfff11",
  "fffd555ff01f5ff9bd9ff4555ffffffff455fff4111ff2ag10/89f9af1ff19g10/9af2af32f2afbaf08f15",
  "ffef76f19ffff4cf54f08f5ff19f11f0af92fffffff08f1ff58ff7fff1fffffffffcf756fbf33ff9f11ff8",
  "f99ffff776fef77ef8f114fff555f9f1f5fef554g25/8f11ffcf17ffff1g10/1332fff119ffa99ffff99af",
  "ff333ff2f3affffffff4555ff91f1ff455dff0fd8ff1711ff011fffffffff011fff2b33f5f1fffffffff13",
  "f33f1f11df37377fbfbbbf33333fbbbfbf9b9ddfffdddf131f3f57555f13f59f9bd99f131f1fffffff3f11",
  "ff53511f8c9fffffffff9db9bf9f999fae9fcf8f99afbfbbbfafbbaf9c99cffcddcf9fbf9fcfddffaffd8f",
  "9fd99g14/cb9ffcc999f009fffffffff01b12f3fb3bf46dd4f8f99af32b32fffffff11d35fffd54fffffff",
  "44d55f00ff8f11d11f00912fffffff44d5ff44ff5f445fffffffffabbbff9f999f22157fffffff2fb32f22",
  "3fbf00114ff4554fdddfdf46554f08f58f15511f0f110fffffff0013ff51155ff41fffffffff01312f1f11",
  "9f8a99cfafbfbff2332f22f3af40114ffcddcf111f9f5555ff00f5ff11511f00110fffffff1011ff481f1f",
  "f05fffffffff09712f9f719f0f514f8fd9ff22732ff673af0f514ff6776f11ff1f4f554ff0f58f115d3f13",
  "511fffffff1055ffc4575f445fffffffff4575ff5f55dfc65f5fefffff6677ff6677ffccfddff45f5f555f",
  "5f66ff5f66ffff55555f4c555fffffff4455fff5555g13/0f312f9fb99f0f714f8ff9af2fbb2f6f77ef0f3",
  "1cffff54f5f3f1f6ff54f0ff58f1f711f0f310fffffffffb9ffcfbf9"]

/-- Packed bitset 23 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask23 : Nat := sunMask% [
  "g110/3g14/6ffffffff3ff6fffffbffeffeffeg17/bg11/eg32/bffddg23/dfeffffffffeffeffbfffff8d",
  "fcffffffff9ff9g11/bfffffbfffffafffffffffdfffffdf9g33/ddffff7g10/5d7g15/457fff5f5ffff77",
  "fffeg12/5g250/bff5fffffbffafffffeg20/bg11/affffffffeg17/affbg16/d2fffffffff554fffddaff",
  "f7feg23/dfffddg10/5d3g15/5fffffdd9ff57g11/7dg16/ddfff37ffffb77fffbg17/555fff5f5fffbddf",
  "fff77g130/dg23/d7ffffddfffff7effff7ffffd76fffffffffdffffff7eg27/dfffffdg127/bg10/7ffff",
  "ffbffff7g12/dg11/bfffff5ffffd9ffffdbfffff3g16/dbffddg10/dfdbfffffffffdfcfffddg15/ddfdg",
  "11/bfffddffffffcfffdd9g20/effbff1g13/d6ffffffff7dd4fffffbff2f7affffffff1d75g14/4d55ff7",
  "ffafffd55ff6f72fffffffffdg118/57g12/d6ffffffffbfdfffffffff377bffefffff1f75ffffffff1ffd",
  "ff575fffffffff5751g15/7ffff8ff9g14/d7d7fffffffff77efffddfff677eg20/5ffdfff555ff7f7eff5",
  "5f7ff7777fffffffff5ffffddfdff57g22/67f5ffffffff677fffefffffcffdffffffff7fffffeff5ffeff",
  "fff57f5ffef77g14/dffdg15/7f7fffffffff777g15/77g18/bffff77fffffbfffffffff7g19/b"]

/-- Packed bitset 24 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask24 : Nat := sunMask% [
  "g110/3g23/7ff6fffffbffffffffeg17/bg44/bg141/ddg34/5ffffff5ffff7ffffeg12/5g250/bff7ffff",
  "fbffffffffeg20/bg11/effffffffeg37/d7fffffffff777g51/7g17/7ffffffdbg16/dg16/ddg11/7fffb",
  "g25/5fffbdg162/7fffffdg11/7fffff7g18/eg161/bg10/7ffffffbg17/dg11/bfffff5ffffddg11/7g16",
  "/dbffddg13/bg15/ddg15/ddfdg11/bfffdg37/bffbg14/eg11/efffffbg14/bg17/eg17/effag143/efff",
  "fffffbg17/efffffbg53/affbg110/7g23/7g17/eg17/7fffffeg11/5fffffef7g15/dg18/7f7fffffffff",
  "777g15/77g40/7g20/"]

/-- Packed bitset 25 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask25 : Nat := sunMask% [
  "g125/effffffffbg14/effeg29/eg32/bg27/dg13/effffffff8dg10/bffbg17/bg23/bg33/ddg315/bffd",
  "ffffffffbfffffeg20/bg11/effffffffeg86/dg75/ddfffbg11/bg23/dfdg166/dfffffddg16/dg47/dg2",
  "51/dfdg51/dfdg51/ddfffffffffbg11/9dg29/dg151/effffffffbfdg15/effffffffdg11/dg194/eg41/",
  "eg86/bg42/"]

/-- Packed bitset 26 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask26 : Nat := sunMask% [
  "g125/6ffffffff3ffffffffbfffffeffeg17/bg11/eg32/bg160/7g15/45ffff7f5ffff77g16/5g250/bff",
  "ffffffbffbfffffeg20/bg11/effffffffeg37/dg10/77g36/dffffdg10/7d7g15/7g23/7g17/ddfff37ff",
  "fff77fffbg25/5ffffddffff7g155/d7ffffddg11/7ffffdg18/7g28/dg144/7g47/dg47/dg10/dfffffdd",
  "g47/dg41/d6ffffffff7dg10/7g11/9f75g15/d55ff7ffefffd55ff7ff7fffffffffdg132/deffffffffbg",
  "23/9f75ffffffffbffdff5f5fffffffff5f5g159/7g53/5g42/7f7fffffffff77g16/77g23/7g37/"]

/-- Packed bitset 27 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask27 : Nat := sunMask% [
  "g110/bg14/eg11/eg14/eg17/bg44/bg141/ddg41/5ffff77fffeg12/5g250/bff7g14/eg20/bg20/eg38/",
  "2fffffffff777ffffdg46/7g17/7g42/dfffffffffbfffffbg25/5g11/7g155/7g23/7g288/bg11/efffdd",
  "g15/ddg13/bg15/dfbg26/dg26/eg20/9g30/dfffffffbg143/eg65/bg23/bg27/77efffddg27/dg13/7ff",
  "f55ffff777g10/7g10/77g22/6g17/eg35/57ffffeg36/7f7fffffffff777g57/7g19/b"]

/-- Packed bitset 28 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask28 : Nat := sunMask% [
  "g123/bbag13/dfddffffffeffebbg26/defdg21/bdbffffffbg13/ebffag15/dfffebffeffffffff99g10/",
  "bbfffffffffeeg30/bfbg16/bbg13/cg21/dg25/dffddfffbfffffffffdcg150/dg31/9g17/bg14/ddg39/",
  "efffffebbfefeeg16/df9f9g13/dfdf9fffbfffffffffdcdg21/efffeg13/efffefffffffffbg51/efffff",
  "ffbg35/ddfffbbbffffbbfff99dg21/dfdfffff9g38/ebfbag16/defebfbafeafbffedfddfffffffdbg10/",
  "ccfdffdff99g13/c8g40/dfdg17/dfdg71/bg15/dfffffffbffbg17/bdf9g17/9g14/bffffffffbg151/eg",
  "29/efffffffdddg14/cg23/bbbbg17/effbbbbffffffff9dfdg20/dffefffd99fffbg143/bbag23/effbfb",
  "ffffddcffffffffb9f9ffffffffeffffdfd9ffffbfffffffffdbdbg159/efffffffddg20/eg23/cg40/dff",
  "ffffffbffefffffffbfdfffffffdfbfdfffffffdg26/bffffbff"]

/-- Packed bitset 29 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask29 : Nat := sunMask% [
  "g125/eg16/dffffffeffeg29/efdg30/bg17/eg23/effffffff99g10/bg42/bfbg249/dg49/bg15/dg46/b",
  "fffffeg20/bg87/bg59/bg35/ddfffbbfffffbbfff99dg21/dfdg65/dfffbffaffafbfffdfdfffffffffbg",
  "11/cfdg64/dg17/dg89/dg263/dg64/bbg10/9dg29/dfffffbg145/eg28/bfffffdg12/bg16/bg17/bg159",
  "/eg114/bg48/bfffffff"]

/-- Packed bitset 30 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask30 : Nat := sunMask% [
  "g152/ebg28/efdg30/bg13/efffeg23/effffffffbbg10/bg10/eeg30/bg33/cg47/dg18/eg256/effffff",
  "bffffeeg18/bfbg17/bfffbg37/eg87/bg36/dfffbbfffffbbfff9bdg21/dfdg48/eg16/dffffffeffafff",
  "ffdfdffffffffdbg10/dcfdffdg17/d8g376/eg29/eg24/eg47/bbg47/bg145/eg23/effbg18/bfbg21/bf",
  "ffffffffdg162/eg53/eg40/dg11/efffffffbfffffffffdfbg36/bffffbff"]

/-- Packed bitset 31 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask31 : Nat := sunMask% [
  "g142/dfffffffffebg28/efdg22/dfffffffbg13/efffeg19/efffeffffffff9bg10/bg10/eeg30/bfbg31",
  "/cg249/bg73/efffffefbfeffeg20/bg13/dfdfffffbfffffffffdfdg53/bg59/bg35/ddffffbfffffbfff",
  "f99dg21/dfdfffffdg59/defffffeffafffffdfdffffffffdbg10/dcfdffdffdg14/dg43/dg17/dfdg95/b",
  "ffbg20/9g17/dg23/bg151/eg29/eg69/efffbg41/dfdfffbg145/eg26/bg34/dfdg15/dfdg168/ddg85/d",
  "g19/bfdfffffffdfffdfffffffdg34/"]

/-- Packed bitset 32 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask32 : Nat := sunMask% [
  "g124/bag13/dffdffffffeffefbg29/dg30/bg13/ebffeg19/efffeffffffff9bg10/bbfffffffffeeg30/",
  "bg18/bg14/cg65/dg257/efffffebffffeeg16/dfbfbg17/bfffbg33/efffeg87/bg36/dfffbbfffffbbff",
  "f9bdg21/dfdg45/bfbag16/dffffffeffafbfffdfdffffffffdbg19/bbg13/dg377/eg29/eg49/bbbg20/b",
  "bg10/9g31/bbfffbg144/bag23/effffbfffffdg10/bfbg16/bffffbg12/bg159/eg94/dg11/efffffffbf",
  "ffffffffdfbg36/bffffbff"]

/-- Packed bitset 33 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask33 : Nat := sunMask% [
  "g134/affffffffbfffffaffeffbg14/bffdffffffffeg32/bg17/6ffffffff75g10/7ffeffffffff81g10/",
  "bff9fff5f6ff6ffcfffffbg15/7fffff9f9g33/dg18/dg15/cddg160/7f7g21/7g25/9fffdg10/d7ffff73",
  "g11/5g34/bffffffffbffbffeffeg20/bffffffff5ffeffffffffeg37/7g28/bg23/7f7fffffffff7f7g21",
  "/bg28/31fffff9dfff33fffff37fff99dg16/7ffffdf5ffffddffff7g11/5g42/daffff7affafffff8fdff",
  "fffffffbfffffcf5dffcfdfffff5fffeg17/8g18/777fffffffff5fffff9dffff77ffff7fffff1f5g15/77",
  "7g27/5fffff9g16/7f76ffffffffaffffffffaffff7bffaf7bg17/9ffff5dffffffff5f51g23/bg14/7f7g",
  "10/3fffffbffff337fffbbffffbbg10/bfffff77g16/73g16/bg30/9fffffbdffffbfffffbffffebfeg11/",
  "dg11/efffdddg38/7ff6ffffffff6dfffffffeff3bg10/9df5g15/df5ff7ffcff7df5ff7bf7fffffffffdg",
  "131/7fefffffffffbg11/77fffbf7bff9354ffffffffbffdff575fffffffff575g21/dffdg122/777fffff",
  "ffff75g11/77ffff7ffffffddg14/7ffdg32/ddfdg15/7f7fffffffff7g11/bffffff7ffff77dg11/9ffff",
  "7g37/"]

/-- Packed bitset 34 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask34 : Nat := sunMask% [
  "g134/bffffffffbfffffeffeg17/bffdffffffffeg32/bg27/dg13/effffffffcdg13/dfffdfffffffdg98",
  "/ddg185/7g25/9g14/d7ffff77g11/5g34/bffffffffbfffffeffeg20/bg11/effffffffeg102/7f7g57/d",
  "fffff7fffff77g27/dfffffffdffff7g11/5g143/5fffffddg10/7fffffdg18/7g28/5g22/7ffeffffffff",
  "affffffffaffffffffag20/bg14/5ffbg23/bg135/dffffffdg47/dg39/7ff6ffffffff6dfffffffeg14/b",
  "df5g15/df5ff7ffcfffff5ff7ff7fffffffffdg131/7feg21/7ffffbfffff9ff5ffffffffbffdff57g10/5",
  "7g148/7g11/7g26/dg69/7f7fffffffff7g18/7g23/7g37/"]

/-- Packed bitset 35 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask35 : Nat := sunMask% [
  "g143/bffffffffeg29/eg32/bg41/effffffff9g11/bffdfffdfeg33/bfbg33/dg247/bfffdg29/dg43/bf",
  "ffffeffeg20/bg87/bg59/bg35/ddg15/dddg21/dfdfffffdg16/dg42/defffffeffafffff9fdfffffffff",
  "bfffffdfdfffcfdfffffdg58/ddg16/dfdg89/bffffffffbg20/9fffffdg11/dg23/bg190/dg60/efffbg1",
  "0/9dfdg15/dfdg11/dfffbg145/eg26/bg17/bffdg202/ddg119/dg42/"]

/-- Packed bitset 36 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask36 : Nat := sunMask% [
  "g143/bfffffeffeg17/bffdffffffffeg32/bg26/75g13/eg27/dfeff6ffeg21/7g41/dg221/7g25/bg15/",
  "7ffff73g11/dg34/bffffffffbfffffeffeg20/bffffffff7ffeg46/7g28/bg59/bg35/ddffff7fffff77f",
  "ffdddg29/dffff7g11/5g42/defffffeffafffff9fdg15/df5dffefffffff5g41/77fffffffff5fffffddf",
  "fff7fffff7g24/7g28/5g24/77g17/bffffffffbf7g18/bffff5g12/7g23/bg14/7f7g16/bfffff3fffffb",
  "g40/77g47/9fffffbdg16/bg30/dg39/7ff7ffffffff7dfffffffefffbg10/bdfdg15/dfdff7ffffffff5f",
  "f7bf7g141/7feg21/7ffffbfffffbbfdffffffffbffdg15/7g149/77g10/5g11/7fffff7ffffffddg81/7g",
  "11/bffffff7g23/7g37/"]

/-- Packed bitset 37 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask37 : Nat := sunMask% [
  "g143/bfffffeffeg29/eg32/bg41/effffffff99g10/bffdg17/bg21/bfbg33/dg34/cddg244/dg34/bfff",
  "fffffbffbfffffeg20/bg87/bg59/bg35/9dfffbbfffffbffff99g22/dfdfffffdg160/dfffffddg16/dfd",
  "g119/dfffffdg11/dg159/dg53/ddg52/dfffffffeffbbg10/9dfdg15/dfdfffffefffdfdfffbg145/efff",
  "ffffffbg25/dffffffffbffdffffdg11/dg186/dg17/dg89/dg11/9g42/"]

/-- Packed bitset 38 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask38 : Nat := sunMask% [
  "g109/eag13/bafffffffebffefdffdffffffeffefbg26/dffdfffffbg23/bbffcdfffffffffabffafbf9fb",
  "fbfdfffffffffefffefffffffe89feffffffff9bfffffffffefffefbfffbg15/bfffffbfbg16/bffffbfff",
  "ffffffcfddffefbfffeg29/cffdffffffffccdfffffffffcf9g22/bffaffffffffeg14/bffbg17/bg14/ef",
  "fffffffeffag17/bfddbg15/9f9dffdff9ffdfddg38/dffdffbfffbf9dg10/9fd9g26/bfbffffbbfffefff",
  "ffabbfffeeg16/9fbfbg13/bfffbf8cbg11/bfffffffff9fbfffffffffefffaf9fbfff8fbfefcg11/efbg1",
  "5/dg23/8g13/bfffffbfffafbg15/bfbdffeffffffffdffbbbfffffbbffabbg24/dffffffffedg18/bbfff",
  "ag11/bfbaffffdbg20/afbfff8g11/bg19/bbffeffag21/9g15/bfbfffdf99g22/9g11/9g33/bf99g10/dg",
  "22/edfffffdg28/ddg22/cdg11/dg118/ddg15/dfddffefdfeg13/effffffddg21/efffffffdg18/dfffff",
  "fffccdfffffffffafbbbfbfbfbfcfddefefffffbbbfafffffffb9dg27/bfdbbfcebg22/cdg22/eg14/effe",
  "g17/ddg17/dfffffdfefffffffffdg11/9g11/bbafffbfbfff99g10/bfaffffbffffdg11/9fbg10/dffffd",
  "bbfff9fbfffffffffd9ffffbfbg16/bffdffdbfeffbeffffdffebffaffffbg14/d9ffbg15/dfffffdfbfff",
  "ffffdfddfffffffffeg19/dfffeg17/eg17/dg23/cg13/dg20/afbfag10/befdfffffbfffafefffffbfbff",
  "fffffffdfbfbg16/bbf8fbfag10/bffffbfb"]

/-- Packed bitset 39 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask39 : Nat := sunMask% [
  "g109/eag13/baffffffffbffffdffdffffffeffeg28/dffdg30/bg124/bg14/cfddffffbfffeg29/dffdff",
  "ffffffccdfffffffffdf9g22/bg29/bg41/effeg152/bffffefffffebfffffeg16/dfffbg17/bf8eg22/9f",
  "bfffffffffefffafffffffbfbfffcg11/efbg15/dg23/cg19/bfffafbg34/bbg10/bbg24/dffffffffedg2",
  "3/ag11/bfbag26/bfbfff8g11/bg19/bbffeffag21/bg23/bg23/bg11/bg303/eg29/eg35/ccg10/afbbbg",
  "13/efffffbbbfaffffffff9dg27/bfdbbfeeg144/bbefffffffffb9g10/bfeg21/bfbg16/bbg16/bffffbf",
  "bg34/dffefffeg19/ddg18/dfffffdfffffffffdfdg10/eg41/eg17/dg23/cg38/eg23/afffffffffbg11/",
  "bfbg16/bbfffbg17/bfb"]

/-- Packed bitset 40 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask40 : Nat := sunMask% [
  "g124/bag13/dffdffffffeffefbg26/dffdg30/bg13/abg22/eg12/9bg10/9bfffffffffefffffbg19/bff",
  "fffbg18/bg14/cfffffefbfffeg29/cffdffffffffceg10/cg197/bfffbfbdg52/efffffebffffeeg16/df",
  "bfbg17/bf9fbg33/efffeg13/cg13/bg15/dg23/cg19/bg39/bbbfffffbbfffbbg24/dffffffffedg35/bf",
  "bag26/afbfffdg11/bg19/bbg194/dg23/dg250/afbbbg13/effffffbbg10/9g31/bbfdfbg144/bag23/ef",
  "fffbg16/bfbg16/bffffbfbg10/bffffbfbg34/dffebffaffffbg14/d9ffbg23/bfffffffdg54/eg41/eg3",
  "4/afffbg19/bfffbfefffffffbg11/bfbg19/afffbg15/bfb"]

/-- Packed bitset 41 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask41 : Nat := sunMask% [
  "g124/bag16/dffffffeffefbg29/dg30/bg14/bffag23/effffffff99g10/bbg19/bg15/bfffffbfbg16/b",
  "g16/ddffffbg46/eg162/dg49/bg15/dg46/bfffffeg20/bg17/bffeg38/eg27/bg59/bg36/dfffbbfffff",
  "bbfffbbg24/dg45/bfbag26/afbfff9g11/bg19/bbfffffag69/dg11/dg310/ddg29/dg41/bbbg20/bbfbf",
  "fffffff9dg29/dbbfffbg143/bbeg28/bg16/bfbg16/bg17/bffffbfbg152/eg41/eg38/bg33/bg11/bfbg",
  "34/bffffbfb"]

/-- Packed bitset 42 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask42 : Nat := sunMask% [
  "g109/eag13/bag13/dffdffffffeffefbg26/dffdg30/bffcg10/afffffbfbg15/eg12/9bg10/9bfffffff",
  "ffefffffbg19/bfffffbg18/bg14/cffdffefbfffeg29/dffdffffffffceg10/dfbg49/bffbg44/bg17/bg",
  "127/bfbfffffffffeg12/eg16/dfffbg17/bf8ebg11/bfffffffffdg11/efffaf9fbfffffffffcg11/efbg",
  "15/dg43/bg21/bfbdg27/bbg24/dffffffffedg18/bffffag11/bfbafffffbg20/bfbfff9g11/bg19/bbg4",
  "3/bfbg29/bg47/bg333/ccg10/afbbbfffbfffffffffeffffffbbg10/9g28/bffbbfcebg22/eg38/effeg1",
  "7/dg26/eg34/bafffbfbg15/bfaffffbg16/bfbg16/bbfffbfbg10/bffffbfbg16/bffffffbg10/dffefff",
  "fffffbg14/d9ffbg31/dffdfffffffffeg19/dg21/eg17/dg23/cg13/dg20/afffbg19/bfffbfffffffffb",
  "g11/bfbg16/bbfafbg17/bfb"]

/-- Packed bitset 43 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask43 : Nat := sunMask% [
  "fffffffffdf8ff9ddfff9dd9ff8ddfffadf8ff9dd8ffafffff8ddcfffddfffaffaffcfdcfffdfcff9fd9ff",
  "cdd8g11/affadd8ffffff1ff7f10f5ff0ff17f18f9ef89fbff9ff56feafaeffffffff4f76ff0faff04f47f",
  "44f46f5ffffffffcff8ffffff5ff6f00ff6f0ffffff4ffcf5ffffffff5555dfddddffffff4f5f4d6fe66f4",
  "fcd454f744f4f6f554f4547ff64f57f77777ff667ffffff4ff4454ff4c5ffffff4ffeg10/9f5f9f9ddfafa",
  "eef0f144f2fa66f0f8f4f4f744fffffff6f456f5f5fff5fd57f1f446fffffff0ff44f0f454g115/1ff7f10",
  "f14f0ff55f59f9cf88facfc4f95f96fe6ff0f8cf64f64ff0f2ff0efeffe4f4cf41f95ff1f44ffffffff0ff",
  "4f00f04ffffffff3ff4f8ffffffff15559f8cca9facc91f94487fe66fff8c4f5f744f3fff725fff465f44f",
  "43ffd719fcccfffffff5ff444g12/3ff4f85f5445ff55d19f8cca9facc9ffffff3fb66f1f8f465f6c4f1f2",
  "f505f5555ffffff1ff5511ff44fffffff1ff4411f4440fffffffff4ff2f144fff555fff9ddfbfbddf6ff44",
  "f2ff66f3f9d5feffccg13/6f54ffbf155f3ff4dfffffff2ff44g16/4g10/5551ffcccfffafc8fff66affa6",
  "6fff8cc4ff644fff2f70ff4d44ff44f6ff7551ffcec8fffffffff440fff440ffffff0ff4f40ff466fff777",
  "cffccc8ffccc8ff4fcfff66f4ffc4f4ff44f0fff546ff76efff4f47ff5551ff444ffffff1ff5f51ff555ff",
  "ffff8ffffa0f5f42ff9fdb8f8fca8fafeaffffffffaf6f2faf664f6f4f0fff524f4f464ffff61f1f535fdf",
  "f2ffffff0fff420f8f6affffff1ff5f13f7f73ff55f19ffdd99ffdd93f55f9bfffff1ffd555f755f9ffff9",
  "5f55555f55f59f5ff9ff5555ffffff1ff5511f5553g12/0f3c4fff1f5f8f8eef9fbddf0f1d4f2faf6f0f8c",
  "4f6f6e6f0f2f5f4f4d4f5f4cff9f1f5f3f6eg11/e6f0f0c4g10/4f11f1440ff3773ff8cc88fafc82f366aa",
  "feeff0f8c444f644f0fff504f45444f64f45ff5551f44f2ffffff4ff4400f0440fffffffff5f00f154fff9",
  "dd98f8dc8ffadc90f154f2ff76f0f8d466f6d4fff2f504fc5744f4ff41f155f3f55d1ffffff4ff5504f454",
  "cffffff0ff6f04f57c4ff175fcf8ec8ffffff1f17792fa66f0f8e44cfeecf0f2ff04f4744ffffff1f57511",
  "f5ff1ffffff1ff7510f8640ffffff1ff5f10f1440ff15518f8ecf8fecf88fd458ffffffaffeee6f666f0f2",
  "f524f45457f77f71f15595f5454ffffff0ff4c00f044fffffff5ff4ff6f767eff777fcfccccefeefecfdcd",
  "defeeef4fcfcc4f744f4f6f5c6f676e4fc4fc5f555d5f454cffffffcff44f4f44fcffffff2ff6f36f3663f",
  "f3773efeeefafaeefaf36fb2fa66f6fee676f666faf2f7f6f676f6f6eff3ff77f3f6663fffffffffe63fff",
  "fff"]

/-- Packed bitset 44 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask44 : Nat := sunMask% [
  "g26/effffffffefffffbffffffffaffeffffffffbg14/effffffffeg17/affbg24/affefebffffbfffefeb",
  "g11/effeffffffffefefff6feeg23/eff2ffef3ffffff7ffef7g24/7fff6f7ff77fffffff6ff67f7fff7fe",
  "feg27/6ff76f6ffff7ffffff6ffeg20/bffeff2fbeff3fffffbfafff6ffeg14/7g14/eg11/eff2g122/7f3",
  "bfb6f2ffffffbfbfffffffffeff7ffffffffafaffeefe6ffbfbfffefeffffffef6ffffffffeeg11/eg14/b",
  "ffffag14/bfffffffebbfbffe7fff7fffafefffffff7fff7fffffeg15/efeg43/bffeffbg11/3ff77fffff",
  "effffeff3fff7g31/3ff6ff3ff7f3fffffffff6fffff6g20/7ff66g13/effeg17/6g20/eff66g16/7g29/7",
  "fbfff7g29/7f7g21/7fffff7f3ffffffaffeffaffefeffffffeffefefffeefbfffffffff7fffffffeffe7f",
  "ffff7g22/eeg13/bffff7g11/afffff2g16/eag14/afeeffef7fffffffffefeffffffeg26/affbg11/bg23",
  "/bfffffbg16/7g18/7g22/7ffffff3g12/effeffffffffefafffbfffffffbfef7fffffafaeg16/efef7fee",
  "g10/eeg12/ef2faeg11/6fffff7g10/aeffffffeffff66fffffffffaeefffeeffffff7fffe7efffe6g10/e",
  "eg11/76fffe6g26/bfaffeffffefbfbfefffff7fffffef7fef7g10/7ff7feff6g18/7ff77fffe7ffffffff",
  "3ff7f3eff7f6ffffffefaefeffffff3fb77fbfffffafeeefefeeffffffffefe7eg31/3ffefbfffffffff7f",
  "3g14/bffffffffbfffffbg27/7fffff7f7g21/7ffffb7g119/7f7fff7f7g12/bfffffbfb7g14/7ff77fbff",
  "ffffff7g30/7fffffff"]

/-- Packed bitset 45 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask45 : Nat := sunMask% [
  "g26/effffffffeg50/eg17/eg38/bffffffbg11/effeg10/efff7feg24/eff2ffefbg114/7g23/bffeffff",
  "ffff3fffffbfafff6ffeg14/7g14/eg139/3fffef6ffffffbg23/afffffeffeffbfffffeffffffffef6fff",
  "ffffffeg11/eg14/bffffag14/bfffffffebffffff7fff7fffafefffffff7fff7g21/eg45/bffeffbg11/3",
  "fff7fffffefffffff7fff7g31/7ffeff3ffffbg15/eg38/effeg41/eg131/efeg36/effe7fffff7g22/eg1",
  "4/bffff7g11/afffff6g16/eeg14/afeeffeg11/efeffffffeg41/bg23/bg22/7g18/7g22/7ffffff3g15/",
  "effffffffefeg21/afeg17/efefffeeg10/eeg14/affeg28/aeffffffeg15/afefffeeg10/efefffeeg10/",
  "eeg12/efffeeg26/bfffffffffeg11/7fffffefffeg15/7feff6g18/7fff7g13/3ffff3fffff6fffffffff",
  "efeg12/bfffffafeeeffffeffffffffefefeg31/3ffefbg11/bg14/bffffffffbg41/7g26/bg219/"]

/-- Packed bitset 46 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask46 : Nat := sunMask% [
  "g137/efffffbg32/efffffeg32/bg45/7g22/eg30/7g41/eg16/bg36/eg143/6f6ffffffffbg23/affeg14",
  "/effffffefeffffffffeeg11/eg34/bfffffffebg10/7fffafeg11/7g21/eg48/eg17/77fffffeg54/bg15",
  "/7g59/7g155/efefffffffffefefffeeg11/7g17/7g60/6g16/eag14/afeeg14/efeffffffeg26/ag38/bg",
  "71/bg15/eg34/eg23/eeg10/eeg12/eg41/eg15/beeg17/efffeeg10/eeg12/eg130/7f6ffffffffeefeg2",
  "0/eeeg15/e7eg34/eg233/7f7g51/7g38/"]

/-- Packed bitset 47 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask47 : Nat := sunMask% [
  "g132/bffffebffffbffffffbg25/efff7feeg26/6ffeg68/efeg33/effff7g33/effffffff3fffffbfbg21",
  "/7g14/eg14/3g128/ef6ffffffbg23/affffeffffffbfffffeffffffffef6fffffffffeg11/eg34/bfffff",
  "ffebffffff7fff7fffafefffffff7fff7g21/eg45/bffeffbg11/3fffffffffefffffff3fff7g31/3fffff",
  "3ffffbg185/7g29/7g15/efeffffffeffefefffeeg29/7g37/bffff7g17/7g16/eag14/afeeg14/efeffff",
  "ffeg65/bg71/bg15/effffffffefefffbg17/afeg23/eeg10/eeg14/afeg29/bfffffffeg15/afeg17/eff",
  "feeg10/eeg12/efffeeg26/bfaffeffffeg11/7g25/7feff6g18/7fffffffeg20/6fffffffffefeg12/bff",
  "fffafeeeg15/efeg31/7ffeg326/"]

/-- Packed bitset 48 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask48 : Nat := sunMask% [
  "g35/eg17/eg50/bffbg24/bffffefffffbfffffebg25/efff7feg27/2ffffbg114/6ffeg20/bffeffeffef",
  "f3fffffbfag21/7g14/eg14/3g227/bffffag14/bffffffffbfffffe7fff7fffafefffffff7fff7g21/eg4",
  "8/effbg11/3ff77fffffefffffff7fff7g31/7ff6ff3ff7f3fffffffffefffffeg23/eg35/eg146/affeff",
  "fffefefffffffffefeg34/7g37/bffff7g11/afffff2g16/eeg14/afeeg14/efeffffffeg26/affbg11/bg",
  "23/bg41/7g29/3g15/eg10/ag23/bg17/efefffeeg10/eeg17/eg28/beg11/e6fffffffffbeeg15/efefff",
  "eeg10/eeg12/eg31/bfbg19/7g22/7ff7ffff7g18/7ff7fffff7ffffffff3ffff3fff7f6ffffffefaefeg1",
  "2/bfffffafeeeg13/efe7eg31/bffffbg246/bg29/bg47/"]

/-- Packed bitset 49 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask49 : Nat := sunMask% [
  "g134/bffefffffbfffffeffeg17/bff5ffffffffeg32/bg27/dg22/ddg17/df7ff6ffffff7g17/5fffffcf",
  "dg33/eg18/dg15/ddg10/ddfffffeg143/4f2ffffffffbffdfffffffff5fdffffffff9g11/3ff9ffefffff",
  "6ffeff95ffff66g11/dg34/afffffeffbfffffaffeg20/bffffffff7ffeffffffffeg37/7g28/7g35/773g",
  "38/54g11/ddffffdfffff5fffff67fffdddg27/dddffff6g11/5g34/efdfffefdafffffaffafffff9fddg1",
  "4/4f55ff6fffff7f5fffeg36/676fffffffffcfcfffcdffff4fcfff67g17/57fff77g10/dg17/5fffffdg1",
  "8/72ffffffffafdffffffaffffffffaf7g17/73ffff5ffffffeff7f53fffff2g17/bg14/7f7g10/ddffffd",
  "fffff5fdfffffffffdddg26/7ffdff77f7g32/7ddg10/effffffdffffdg10/ddg22/6fffffffdg39/1c56f",
  "ffffffffddfffefdefffeg10/bdg17/d55ff7ffefffd55ff7ff7g140/57f6fffffffffefcfffffffff7f9f",
  "fbfffff9ffdffffffff3ffdff57fdffffffff57g17/7ffffdefdg123/efefffffffffcdcfffefefffcffff",
  "feffffffddg23/efffdfdfffffeg15/cfdg14/befbfffffffffefffffefffff6fffffe7g15/bfffff777ff",
  "f7g33/"]

/-- Packed bitset 50 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask50 : Nat := sunMask% [
  "g137/efffffbfffffeffeg29/eg132/7g41/eg53/eg143/6f6ffffffffbg41/efffff7ffeffffffffeeg46",
  "/bffffffffbffffffffeg20/bg20/eg66/7g35/773g38/77g23/7fffff77g129/7fffff7fffff7g42/6f6f",
  "ffffffffefefffeg11/67g17/77ffff7g159/7g65/7g41/7g59/6g47/7g24/eg10/bg19/7fff7ffeffff7g",
  "147/77f6fffffffffefefffffffff7ffffbg17/bfffff77g10/77g23/eg257/7g29/77g37/"]

/-- Packed bitset 51 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask51 : Nat := sunMask% [
  "g134/bffffffffbfffffeffeg17/bffdffffffffeg60/dg41/dffffeg24/7fffffcfdg33/eg18/dg34/eg1",
  "54/bg12/5fdg20/bff9g14/b7g17/dg34/bffffffffbffffffffeg20/bffffffff7ffeffffffffeg66/7g8",
  "9/dfffffdfffff5fffff77fffdfdg29/dg16/5g42/deffffffffefffffdfdg15/dfffffefffffff5fffeg3",
  "6/777fffffffffdfffffddg10/77g23/7g28/5fffffdg18/76ffffffffbffffffffaffffffffbf7g18/bff",
  "ff5fffffffff7f57g38/7f7g10/dfffffdfffff5g11/ddg82/effffffdffffdg42/dg39/7efefffffffffd",
  "fffffffeg14/bdg17/dffff7ffeg152/77fefffffffffeg11/7fdffbfffffdffdg11/dff5g11/77g22/def",
  "dg135/cfffffeg11/effffffddg51/dfdg15/eg23/6fffffe7g23/7g37/"]

/-- Packed bitset 52 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask52 : Nat := sunMask% [
  "g134/bffffffffbffffffffeg29/eg107/effffff7g17/7g41/eg53/eg145/6ffffffffbg47/7ffeffb7ff",
  "ffeeg55/bffffffffeg20/bg20/eg66/7g76/77g29/77g96/effffffffeg23/7fffff6fffff7fffffeg36/",
  "777g27/77g17/77ffff7g28/7g24/76ffffffffbffffffffaffffffffbf7g17/73ffff7ffffffeffff77g3",
  "8/7f7g165/7g68/eg14/bg23/7ffeg152/77f6fffffffffeg16/bg23/7g11/77g23/eg288/7g37/"]

/-- Packed bitset 53 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask53 : Nat := sunMask% [
  "g134/bffffffffbfffffeffeg17/bg11/eg32/bg27/dg41/df7ff6g24/5fffffdfdg68/ddg161/7f3fffff",
  "fffbg12/7g22/7g11/7ffffff7g52/bffffffffbfffffeffeg20/bffffffff7ffeffffffffeg102/7f7g39",
  "/7g17/dfffff5fffff77g35/dg16/5g43/afffffaffafffffbffdg14/eff5ffeg11/eg48/dfffffddg10/7",
  "g19/7ffff7g28/5fffffdg124/7g26/dg11/dg88/dffffdg10/ddg30/dg39/5ff6fffffffffdfffffffeg1",
  "4/bdg17/df5ff7ffefffdf5g146/57feg21/7f9ffbfffff9ffdffffffff3ffdff5g11/57g17/7ffffdffdg",
  "255/7ffffff7g23/7g37/"]

/-- Packed bitset 54 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask54 : Nat := sunMask% [
  "g132/bfbefebffffbffffffbg23/7f67ff7f66g20/7ff7f3fffeg47/7g22/efffff6g24/7f7g39/effffff",
  "ffbfbfffbfbg36/effffffffbg134/6f6ffffffbfbffeg15/7ffbfaffeffffffbffffbfffffffffefeffff",
  "ffffeeg46/bffffffeebffffff7ff77fffaeefffffff7fff7bg20/eg12/7eeg20/7g27/3fffffffefeg13/",
  "7f7f7g25/7ffff3fffeg16/77g26/7ff7g88/effffffffefffffffff7ffffeg17/6fffff67feffffffffeg",
  "14/eg21/676fffffffffeeefffeeg10/77g17/77ffff6g49/bf7f77ffffffbfafeebfffeaffffffffbf7fb",
  "fafeeffffff3fff737f6f6f7ffffeg18/3ffff2g20/7f7g18/bg29/bg35/3g20/7eg12/efbg11/7g17/7g1",
  "1/7f7eg11/eg12/eg21/377fffffffffbfffffffeeg14/aeeg12/b7ff76fff66feg18/7ff7eefffeg124/7",
  "7f6ffffffffeeeeg14/bfffffeeeeffffffffbff7ff676g34/eg248/bg29/bfffffff777g30/3ffffff"]

/-- Packed bitset 55 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask55 : Nat := sunMask% [
  "g132/bffffebffffbffffffbg25/efff7feeg29/eg158/bfbg36/eg143/ef6ffffffbfbg21/bfbffefffff",
  "fbffffbfffffffffefefffffffffeg46/bfffffffebffffff7fff7fffafeg11/7g21/eg63/3fffffffffeg",
  "43/7g242/e76fffffffffefefffeeg11/7g17/77g58/77ffffffffbfffffffeag10/7fffafeeg14/efef7f",
  "fffeg18/7g46/bg87/eg14/bg11/7g29/7ffeg11/eg12/eg23/7fffffffffbfffffffeg15/afeg17/efffe",
  "eg24/effffeg127/6fffffffffefeg20/eeeg15/efeg34/eg248/bg29/bg47/"]

/-- Packed bitset 56 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask56 : Nat := sunMask% [
  "g132/bfbefffffffbffffffbg23/7ff7ffffeg21/7ff7fffffeg76/eg66/eg53/eg143/ef6ffffffbfbg21",
  "/bfbfffffffffbffffbg11/effffffffeeg53/efbg10/7g17/7bg20/eg12/7g50/3g79/77g29/7g88/efff",
  "fffffeg32/7fffff6g11/eg36/676fffffffffefffffeg11/77g17/77ffff7g53/77ffffffffbffffffffa",
  "ffffffffbf7g13/7fff737fff7f7ffffeg18/7g25/7f7g105/7eg26/7g17/7g11/7f7g68/eg14/bg15/7ff",
  "7g26/7ff7g143/eg16/bg23/77g35/eg248/bg29/bg47/"]

/-- Packed bitset 57 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask57 : Nat := sunMask% [
  "g137/ebffffbffffffbg25/efffffeeg29/eg160/bg36/eg143/efeffffffffbg21/bfbfffffffffbffffb",
  "g11/efffffffffeg53/efbg28/7bg20/eg63/3g23/7g34/bg237/e76fffffffffefefffeeg11/7g17/77g5",
  "8/77ffffffffbffffffffag10/7fffbfffffffff7fff737fffff7ffffeg18/7ffff2g41/bg65/bg21/eg14",
  "/bg11/7g29/7ffeg11/eg12/eg33/bffffffffeg14/bg23/eeg20/7ffffffffeg137/efeg75/eg248/bg29",
  "/bg40/bffffff"]

/-- Packed bitset 58 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask58 : Nat := sunMask% [
  "g137/efffffbg38/eg78/7g22/eg30/7g41/eg53/eg143/6f6ffffffffbg23/bg26/effffffffeeg46/bff",
  "ffffffbg10/7fffbg13/7bg20/eg144/7g29/7g107/7g77/676fffffffffefefffeeg10/77g17/77g58/77",
  "ffffffffaffeffffeag10/7g17/73g11/eg65/bg87/eg84/eg23/7g17/eg15/bg19/efffeg25/eg130/7f6",
  "fffffffffefeg39/7g35/eg287/7g38/"]

/-- Packed bitset 59 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask59 : Nat := sunMask% [
  "g137/afffffbff5ffeffeg17/ag11/eg11/effag17/bg134/bdg10/155fffa77fff8f7g15/c57fff7fffff",
  "f77fff677g10/5g125/7f7ff37f2ffffffffbffbfffffeffb7g22/efffffefffff6ff6ffffffff67g11/7f",
  "fffag14/cg14/bffbfffffbff9ffcffefffff9g14/bg11/effffffffeg36/7d5fffffffffdg17/77g17/55",
  "fffddg10/5d1g15/5fffffffbfffffffff7ffff97dfffffffffbfdfffffdffff7dffff77g28/7ffffbfdff",
  "ff7g11/7g125/df5fffffefffffffffdfcfffddefffffffff77ffffd7g11/55fff77efffffffff555g21/d",
  "dg118/df5ff7ff3fffffffffdd9fffffbff5df9g23/bff5df5fffffdff5ffbff7ff7g14/dfdbg33/ddfffd",
  "ddfffffffffddg10/eg11/efffffdfdfffeg18/dg11/df5ff5fd4ffffffffeddcfffffbffff7effffffff9",
  "f7g15/4d55ff7ff4fffd55ff6ff2fffffffffdg34/bdd9ffffffffbddffff77fffdd77ffffffffbfddffd5",
  "f5ff7ff5ff555fff77f7fffffffff5ffffddddg11/4ff57d4ffffffffafd8ffffffff177dffefffff9f7ff",
  "fffffffaffdff575fffffffff5751g15/7ffff8fd9g122/7g13/dg11/dfffefffffeg11/6f7fffef7fffef",
  "ffff5fffffef7g15/cg12/7f7ff77f7g20/37fffff77fffef77ffffffff3fffff677fffeffffff77fffeff",
  "bg18/"]

/-- Packed bitset 60 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask60 : Nat := sunMask% [
  "g143/bffdffeg32/eg32/bg146/dddfffff7fff8g18/dg29/dg235/eg23/bffbg11/bg26/effffffffeg66",
  "/77g17/5ffffddg28/5fffffffbg16/dg23/dg192/eg17/eg10/7g17/5g41/dg118/dfdg23/bfffff9g27/",
  "df5g35/bg38/dddfffffffffddg34/eg18/dg52/bg17/eg17/eg59/bddffff77g17/dffff5f5fffff7g21/",
  "dfffffdddg11/7fffff6g20/bg30/7g34/eg234/7f7g20/bffffff77fffeg17/e7ffffeg33/"]

/-- Packed bitset 61 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask61 : Nat := sunMask% [
  "g137/efffffbfffffeffeg17/bg11/eg32/bg147/ddg11/7g15/dd7fff7fffffff7g16/dg250/bffffffff",
  "bfffffcffefffff9g14/bg11/effffffffeg37/dg47/5dfffddg10/5f1g15/5g23/7g18/dffff7dffff77g",
  "35/dg16/7g133/efffffffffdfcfffddg10/77ffffdg12/5ffff77g34/dg151/dg29/5g69/ddffffddffff",
  "fffffddg30/dg39/5fd6g23/effffffffbf7g17/55ff7ffeffff55g146/5fd6g11/dfffffffff7fdffffff",
  "ff9f7fffffffffbffdff575fffffffff575g16/7ffffdffdg148/dg23/7g82/7fffff77fffff7g17/7g37/"]

/-- Packed bitset 62 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask62 : Nat := sunMask% [
  "g137/efffffbff7ffeg20/bg11/eg32/bg182/7g156/7f2ffffffffbg12/7g28/efffffeffeffffffffeg4",
  "7/bffffffffbfffffeffffffffbg14/bg20/eg66/77g76/7g23/7fffff77g52/7g133/eg11/eg15/77g17/",
  "77g185/bg71/bg74/eg47/7g20/bffff7effffffffbg23/7g156/7f6g11/efffffffff77g28/7g292/77g2",
  "8/77g38/"]

/-- Packed bitset 63 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask63 : Nat := sunMask% [
  "g143/bffdffeffeg17/bg11/eg32/bg146/dddfffffffffdf7g16/dg16/ef7g10/dg235/cg23/bff9ffdff",
  "eg32/effffffffeg66/77g17/5ffffdg11/5g17/5fffffffbg16/dg17/dfffffdfffff7g33/bg152/eg16/",
  "dg10/77fffff7g11/5ffff7feg155/dg23/bfffffdg29/5fffffdfffffbfffff7g16/dbg33/ddfffdddfff",
  "ffffffddg53/dg19/eg17/bfffffeffffffffbg35/effag137/efffffeg20/bfffffefffffbg32/bg20/af",
  "fbg122/7g25/dfffefffffeg11/7f7fffffffffefffff5fffffef7g15/dg12/7f7ff77f7g27/77fffeg23/",
  "effffff7ffffeg21/"]

/-- Packed bitset 64 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask64 : Nat := sunMask% [
  "g108/cca8cbccecfecefe8acea88fcea88efdf9dbfffffffeaaffecf8faffffffffbbbffffffffdfb9bcea",
  "9aaffffffdfb99fccf88accfcfag108/c02fc7c00026ca0f06e30006cf0006c0f8c6ffffffd0f42g13/d11",
  "91fffffffe15f06c24126e0444ef51117edf047c600f65f01f3dfc8bf7f0232df888a5f000f7f6ae2fffff",
  "fff333f5f0022ffffff5ff91bffffffffc88a7f2b265fc04afff99f5ff0025f00f2c440c3cf5823c65286c",
  "0400fd25006f26ae6ffffffd0602fc04022fffffff55dfffffffff15113f2cf22c4414adf75f7cff082c44",
  "0f2f263f3eefeeeffffff63326262a666626ae2ffffff73226g13/733b7bffffffe2e262e6236262626fff",
  "33776ef262ffffffc8f8cbf1f07246f65651f1d742f04640f8c2ffffff50f16f7ff173ffffff5dff5fffff",
  "ff60f04f42f16fc8f8ca7ff3574cf0434ff0f2f0facb622af3575f57f00a02fffffff04ac2ffffff500e2f",
  "eaaaaaffffffff1b3bffffff604e02531b7f444a4a555f57ffffff440af26faae34f08afcf0a024f0c024f",
  "0846ff48f3ffffffff193f4f0823ffffff5f191fffffff6f4c825f99336f6f6affffffcff88f4f08ff4a0b",
  "cbca0a224a0a02fb9b13ce4a16g12/5a0a2f4e0a22ffffff5f1b1bffffff6a4a026f0b22ffffffdf1f174e",
  "fa024e4eg110/5f02e34f022b4f02fb4f46c74f024f6f6fe3ffffff7f022f4f0a23ffffff5f1b1bffffff6",
  "ff203cf8bab4f525b5f17774ff703ff06f37f22ef5000225202025444465244065159d3ffffff54002fd98",
  "8bafffffff33b3bffffff704006dfcfaa50404b553117g12/c889ebffffffcafa8afffffffa888eeaeaeaf",
  "fffffd888bfdb99bbffffffdddddg13/dbf9bbccc8caddfd9fccf88acc8cfa4840eb48002fcafaaa4802a2",
  "4a0066f848efffffff5c00fffc4466ffffff5f193bffffffea62224a412248406a5d11374cf8f24c44f6g1",
  "14/40f5a24f860348060242844e4f4ccg13/c0242ffffffff11d1bffffff6054034e45f640444add9d9f4d",
  "f4024615f2c000c3c00122c20312d1f193c204f6cf48c2ffffffd10f2fc0f032ffffffd1191bffffffe0c0",
  "f2d301f6c04fcadd999fccf002c490f262a3e36a2322666776622322677766626be3ffffff7667efeaabaa",
  "ffffff773b3bffffff636322632332e273ff773337ffffff6623f2"]

/-- Packed bitset 65 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask65 : Nat := sunMask% [
  "g108/cca8cbccecfecefe8acea88fcea88efdf9dbfffffffeaaffecf8faffffffffbbbffffffffdfb9bcea",
  "9aaffffffdfb99fccf88accfcfag108/c02fc7c00026ca0f06e30006cf0006c0f8c6ffffffd0f42g13/d11",
  "91fffffffe15f06c24126e0444ef51117edf047c600f65f01f3dfc8bf7f0232df888a5f000f7f6ae2fffff",
  "fff333f5f0022ffffff5ff91bffffffffc88a7f2b265fc04afff99f5ff0025f00f2c440c3cf5823c65286c",
  "0400fd25006f26ae6ffffffd0602fc04022fffffff55dfffffffff15113f2cf22c4414adf75f7cff082c44",
  "0f2f263f3eefeeeffffff63326262a666626ae2ffffff73226g13/733b7bffffffe2e262e6236262626fff",
  "33776ef262ffffffc8f8cbf1f07246f65651f1d742f04640f8c2ffffff50f16f7ff173ffffff5dff5fffff",
  "ff60f04f42f16fc8f8ca7ff3574cf0434ff0f2f0facb622af3575f57f00a02fffffff04ac2ffffff500e2f",
  "eaaaaaffffffff1b3bffffff604e02531b7f444a4a555f57ffffff440af26faae34f08afcf0a024f0c024f",
  "0846ff48f3ffffffff193f4f0823ffffff5f191fffffff6f4c825f99336f6f6affffffcff88f4f08ff4a0b",
  "cb4a0a224a0a02fb9b13ce4a16g12/5a0a2f4e0a22ffffff5f1b1bffffff6a4a026f0b22ffffffdf1f174e",
  "fa024e4eg110/5f02e34f022b4f02fb4f46c74f024f6f6fe3ffffff7f022f4f0a23ffffff5f1b1bffffff6",
  "ff203cf8bab4f525b5f17774ff703ff06f37f22ef5000225202025444465244065159d3ffffff54002fd98",
  "8bafffffff33b3bffffff704006dfcfaa50404b553117g12/c889ebffffffcafa8afffffffa888eeaeaeaf",
  "fffffd888bfdb99bbffffffdddddg13/dbf9bbccc8caddfd9fccf88acc8cfa4840eb48002fcafaaa4802a2",
  "4a0066f848efffffff5c00fffc4466ffffff5f193bffffffea62224a412248406a5d11374cf8f24c44f6g1",
  "14/40f5a24f860348060242844e4f4ccg13/c0242ffffffff11d1bffffff6054034e45f640444add9d9f4d",
  "f4024615f2c000c3c00122c20312d1f193c204f6cf48c2ffffffd10f2fc0f032ffffffd1191bffffffe0c0",
  "f2d301f6c04fcadd999fccf002c490f262a3e36a2322666776622322677766626be3ffffff7667efeaabaa",
  "ffffff773b3bffffff636322632332e273ff773337ffffff6623f2"]

/-- Packed bitset 66 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask66 : Nat := sunMask% [
  "g109/eafffffeg12/d9ffffffffdfdfbfffffffeaffffeg30/bg12/ddffffffffcfdfag110/afdg14/bg11",
  "/cfdfffffffffeg35/adffff8cdfffddddffffdfffeg225/3fefffefffffff3fff3fffffffaeffag43/637",
  "fffa67fffff7fffef76afffffffafffbf3ff7afffffff3fff7fffffffbg11/eg35/2f7fffffffbfff7f7fe",
  "f7fffff7f2g19/dfff3fffffff56ff2g13/eag29/9fffff6ffaff5ff7fffffffcfffafffff3ffffbg10/d1",
  "7g57/dfffffffbfffffffffd9ffffdfffa0g20/7g19/e8fffffbg29/1g11/5ff7fffffffeg114/2fe3ff77",
  "3bg11/7ffffffff6fe3ffffffffafffffag36/7fbff77f7fff7f3fffff3fffffff77ffbfffffff5g11/17f",
  "fbfffffffceffffbbg34/26ffbf57g124/95ffbfb7g10/9ffb3g62/7g136/6fff6g10/77g26/eg34/ccffe",
  "ffdfdffffffff6fff6fc4dc7feefbbfffffff7fff3ffffffff6de3fffffffdcffffeg29/7f7ffff4ffbfdd",
  "ddffcf5f3f5f5fffbafebg13/3ff37fffffff37ff3fffffffeeg34/377g10/77f7fffffffef7f2"]

/-- Packed bitset 67 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask67 : Nat := sunMask% [
  "g110/bfffffeg22/dg11/eag48/ddffffffffcfdfag110/bfdg26/dg11/eg41/8cdfffdddfffffdfffeg22",
  "7/eg77/ae7fffff7g25/eg31/eg49/7f7fef7fffff7f2g31/5eff2g56/dff7g121/adg41/8g47/dff7ffff",
  "fffeg117/3ffffbg24/3g51/7fffff7f7fff7f7fffff3g31/dg11/deg40/beffffdg125/9g221/efffeg97",
  "/cfdcffeeg34/dcg41/cg10/df5fff5f5fffffffbg25/7fff3g59/7g11/b"]

/-- Packed bitset 68 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask68 : Nat := sunMask% [
  "g109/eag28/dg11/eeg49/dffffffffcfffbg139/dfdfffffffffeg35/efffffccdfffdddfffffdfffeg29",
  "9/637fffa67fffffffffef7fefffffffag41/eg35/2f7g11/7f7fef7fffff7f3g31/5g57/ag127/aag40/e",
  "ag35/3g11/7ff7fffffffeg437/d7ffbg80/7g214/dffffffdfdg15/4g41/cg36/7ffffcffbffdfdffff7f",
  "7fff7g33/7g47/37g22/efffb"]

/-- Packed bitset 69 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask69 : Nat := sunMask% [
  "g110/bg28/dg11/eeg49/dffffffffcfffbg110/ag28/cg11/eg41/ccdfffdddfffffdfffeg251/eg53/ae",
  "7fffffffffef76eg49/eg49/7f7fef7fffff7f3g31/5g57/affdff7g121/acg40/e8g47/dff7g125/3g28/",
  "eg52/7fffff7f7fff7f7fffff3g31/dg11/ceg40/aeg130/9g317/efffffceff7g37/dcg41/cffbfddfdff",
  "ef7f7fff7ffffaffbg25/7g71/efffb"]

/-- Packed bitset 70 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask70 : Nat := sunMask% [
  "g109/eg20/dffffffffdg11/ebg49/dffffffffcfffbg139/dg11/eg35/edffffcddfffdddfffffdfffeg2",
  "25/3g13/bfffbg61/af7fffffffffef76ag49/eg35/6g13/7f7fef7fffff7f3g19/dg11/5g71/dfffbffff",
  "f3g15/ddg58/dg17/d9ffffdfffag42/9g35/9g11/dff7fffffffeg441/bg13/bfffbg277/cg25/dcg29/e",
  "fffffffffdg36/7ffffdg12/5fffff5g21/bg11/7g47/3g15/7g11/b"]

/-- Packed bitset 71 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask71 : Nat := sunMask% [
  "g109/eag10/effbafeffffffbf9efdffdffffffffeeg17/bg10/dffdg26/efffbg121/e3fbfffff7fff8bd",
  "ffcfddffffffffeg29/5ff5ffffffffccdfffffffffdf1fff6f3g16/b7f6fff9feff89g16/bfffff01g11/",
  "9g11/dffff3ffffff1fefffffffff9fffffbg129/3fbffffbffffeg12/eg18/bfbg13/73bfbf26bg11/bff",
  "fffffffafbfffffffff6fff6f3f3fffffbfefeg11/efbg27/6f7fff3f3g17/7fffff3f3g19/4fb5fffffff",
  "ffdg17/bbg21/6ff5ffffffff4dg16/7fbffffag11/bbbafffffeff99dfffcdg10/bbffff89g10/99g16/9",
  "9bbg15/bfffffbfffffbg15/bfbfffffbg17/bfffffbg11/bfffffffffefff7g19/efbfffeg329/ccdffff",
  "fffffafbbbg11/efeeg10/eabffff99g11/dg15/bffbbfcebg19/bfc4dfffffffffafbbff8fbfaffabffff",
  "cdfffffffffeeg17/ddg16/d9fbfefbfafffffffefbg132/bffeff7ffffddfffcddg27/9g13/7ffffffffc",
  "fdfffffffffdfddfffffffff6g19/dfffdfffffeg11/eg32/7ffdfffffcg13/dffffff7g13/6f7f6g11/ef",
  "eg19/bg27/3f3bbf2f3g15/efbfb"]

/-- Packed bitset 72 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask72 : Nat := sunMask% [
  "g109/eg29/dffdffffffffeeg17/bg10/dffdg30/bg139/cfddffffffffeg29/dff5ffffffffccdg11/5ff",
  "f6f7g237/3g11/eg12/eg20/bg13/73ffff26g22/bg17/3f7fffffffffeg11/eg29/efffff3g19/7fffff7",
  "f3g19/5g30/bg34/4dg84/dg17/dg45/bg83/eg437/dg17/9fffbg38/dg175/7g11/dg27/dg13/7fffffff",
  "fdg44/dg21/eg32/7ffffffffcg13/dg86/3f7fff2g17/efffb"]

/-- Packed bitset 73 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask73 : Nat := sunMask% [
  "g109/eag13/baffffffffbffefdffdfffffffffeg28/dffdg30/bg122/bfbg14/cfddffffffffeg29/dffd",
  "ffffffffcfdg34/bffefffbffffeg17/bffffffbg11/bg23/bfefffffffffbfffffbg129/bfbffffbffffe",
  "g12/eg20/bg17/bfafbg11/bfffffffffbfbfffffffffefffefbfbfffffbfefeg11/efbg59/bg23/bg10/d",
  "g17/bbg33/eg19/bffffag11/bfbag14/cdg10/bbffff8g11/9bg17/9bbg15/bfffffbg21/bfbfffffbg23",
  "/bg21/eg23/efbg333/ccdfffffffffbfbbbg11/efeeg10/eabffff9dg27/bffbbfcfbg21/ccdfffffffff",
  "afbbff9fbffffabg15/eeg17/ddg17/9fbfefffafffffffefbg132/bg11/dfffcfdg27/9g22/dg11/dffdf",
  "ffffffffeg19/dfffdfffffeg11/eg55/dg20/efffeg11/eg21/bg30/bbfafbg17/bfb"]

/-- Packed bitset 74 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask74 : Nat := sunMask% [
  "g109/eag13/bafeg11/dffdffffffffeeg17/bg10/dffdg26/efffbg124/bg14/cfddffffffffeg29/dffd",
  "ffffffffccdg11/dfffeg18/bffefffffeffag17/bg35/bffffffffeg145/bffffffbffffeg12/eg20/bg1",
  "4/bffbfaeg22/bg11/efffefbg11/eg11/eg83/effdg27/bg25/dffffffffedg23/ag11/bfbag26/bfffff",
  "8g11/9g17/9fbbg43/bg77/efffffeg329/ccdfffffffffaffbbg11/efeg11/eefffff9dg27/bffbbfeeg2",
  "2/ddg13/bff9ffffffbg35/dg17/dffbg165/ddg27/dg22/dfdfffffffffdffdfffffffffeg19/dg21/eg3",
  "5/dfffffcg13/dg20/efffeg11/efeg47/bffbbfag17/efffb"]

/-- Packed bitset 75 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask75 : Nat := sunMask% [
  "g109/eg14/bafeg11/dffdffffffffeeg17/bg10/dffdg30/bg121/ebfbg11/dffcfddffffffffeg29/dff",
  "dffffffffcfdg11/dg22/bffffff9ffff89g16/bfffff99g11/9g11/dg11/9g11/9fffffbg129/bfbffffb",
  "ffffeg12/eg20/bg17/bfafbg11/bfffffffffafbfffffffffefffefbfbfffffffffeg11/efbg27/efffff",
  "bg25/bg21/efbg28/bbg33/eg19/bg16/bfbafffffeff99dfffeg11/bbffff89g10/99g17/9bbg43/bfbff",
  "fffbg17/bfffffbg21/eg25/bfffeg329/cfdg11/bbbg11/efeeg10/eabffff99g27/bffbbfcfbg19/bfcg",
  "14/bff9fffeffafffffcg10/eeg17/dg20/bfefffeg154/dfffcfdg27/dg22/cg11/dffdg29/dfffdfffff",
  "eg11/eg55/dg36/efeg19/bg27/bffbbfag19/bfb"]

/-- Packed bitset 76 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask76 : Nat := sunMask% [
  "g108/eeafffffffffceff9ag13/dffdbfffffffeeg17/bfbffffffffdffdg13/dfbf9fffffffccfffbg134",
  "/a7ffd4fddffffffff6f73g25/e5ff5fe6f7fffccdfff51d3fedf5ffd6f5g242/73b7f7fafffbffffff7f6",
  "f7g13/7fff7bffffffeafffbe637ff72677fffbfff6ef7f6ffffffebfdfbffffff66f7d6g12/72fdd7ffff",
  "ff76f77g13/7fff7fffffff62f75f62f5fffafddf7ff7576ef5d76ff5f3f2fffbffffff57ffd7g13/0ffd3",
  "g12/eabfbg19/e0ff53fffffff4ff5ag126/caaffbffffffeabfbaffffffffefb6g12/7e2f3fce3f3fffff",
  "ff7f3f3g11/53g12/df3f576effd64e6g111/5ffff3ffffff5ffffbffffff7fffff7ffff3g12/dg11/7fff",
  "7bg10/dbdfffff5fff5b5fff777fffb7fffff3ffefffffffffdedfdefffffffafffed9fddbfffffffeffbf",
  "d9ddg12/bbfffffffaffdfdfdg13/bg121/795ffbg10/bbffffff7bbff7g12/7fbg17/dg13/737fdfff595",
  "f7fff3f37ffffff5d5ff7g132/66fffe5fffdg15/6f7fffffffff5fffffffff7fff774e5fff555f5fdfdfd",
  "fffffff465ff7d447f7g19/7f7f7g13/76f7fc4g12/5f7fffffffe6f7f7d777ffffcfffdddfdfeef7d7cfd",
  "7ff6fa7f3ffffff6777f6ffffff6ff7f676fff7ffffff7677ffeeafbfffffffff3f3fffffffeffffb7777f",
  "ff777ffffbfbfffffff6627f3"]

/-- Packed bitset 77 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask77 : Nat := sunMask% [
  "g110/bg28/dg12/eg57/ecfffbg138/dcfdfffffffffeg34/eefffffccdfffdddfffffdfffeg251/eg10/7",
  "feg28/efffff63fff726fffffffff7eg52/76f7g27/ef77f7af7g11/777fef7ff7ff7f3g31/5g16/eebg34",
  "/4fffag127/aeg39/7fafffde3g26/7g14/7fd7ffffff5g113/5ffff3g24/7g34/bg24/7fff77g11/3g30/",
  "ddg11/effffd9dg14/bg12/dfdg135/795g59/dg17/dfff7f7g159/dg19/6g11/dg13/774edfffdddfffdf",
  "dfdfffffff465ff7f46g41/effff4g23/efffff7ffffffcffffddfdffeg12/affbg24/77g10/76g35/77g2",
  "1/eefffb"]

/-- Packed bitset 78 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask78 : Nat := sunMask% [
  "g109/eag14/ag13/dffdfffffffffeg17/bg10/dffdg26/efffbg134/a7fffcfddffffffffeg29/5ff5ff7",
  "f7fffccdg11/5fff6f7g244/bff7feg12/eg20/bg13/73ffff26g10/eg11/bg11/6fff6g13/efddfffffff",
  "feg35/bf5fffefdg11/5dffff7f3g34/dg14/ebg22/6ff5ffffffff4g173/efffffeg47/eg255/eg13/eff",
  "fffbg15/bfffffffeg143/d5g23/bg17/bg17/dg17/dffffbg159/effffdg27/dg13/7fff5ffffdg18/7ff",
  "fff67g40/eg36/7ffffcg13/dffff7g15/7f7f6fffffffff7f6feg47/7f7fff7f7g15/efffb"]

/-- Packed bitset 79 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask79 : Nat := sunMask% [
  "g110/bg28/dffdbffffffffeg17/bg10/dffdg30/bg139/dfddg38/dff5ff7f7fffdcdfffffffffdf5fff7",
  "f7g249/bfffbffffffff6g20/bg13/73ffffbeg22/bfdg12/dg14/bfddg44/bf5fffffddg10/5fffff5f3f",
  "3g11/7ffdg14/bffdg14/bbg22/dff5ffffffff5ffdg129/eg41/6fffff3f7fffffffff3g170/bg17/bg29",
  "/bg10/dg30/3g31/9fdg15/9ddg13/bg10/dfffdg136/95g59/dg17/dffff9ff7g14/d5ff7g142/dg27/5g",
  "13/77ff5ffff55f5g15/5ff7f56g41/eg17/7g16/77fffffcg17/dfffffeg10/7f7f7g25/777g16/7g16/7",
  "77g26/"]

/-- Packed bitset 80 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask80 : Nat := sunMask% [
  "g109/eag28/dg11/eeg17/bg10/dffdg26/efffbg139/cfdfffffffffeg29/dff5ff7f7fffccdg11/5fff6",
  "f7g249/eg12/eg34/737fff267fffffffffef7fefffffffbg29/eg11/eg29/ef77ff3f7g17/7fffff7f3g4",
  "9/ebg22/eff77fffffff4fffag131/bg37/efffffeg27/7g25/eg263/eg21/bg151/d5g59/dg215/dg13/7",
  "ffffffffdg18/7fffff6g41/eg32/7fff7ffffcg12/7f7fff7g81/7f7g21/efffb"]

/-- Packed bitset 81 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask81 : Nat := sunMask% [
  "g109/efffbg13/eefcffffffffdffdffffffffeag17/bg10/dffdfffffbbg10/dffffffffdfffbg130/7ff",
  "ffffffdfcdffffffffefeg16/9dfffffffffdff4ffffffff4f4fff55ffffff4fff6f5g12/bfffffffffafe",
  "g11/efffffffffbg19/bg11/efff3fbg24/7fffff3ffffbg34/cg17/dg11/d57g11/efff7f7fff48bfff4f",
  "7fffff3g13/337g22/bg20/bg19/af6fffffffffef6eafffffffafefffbfffbfffffff3f7g11/effffffff",
  "fag29/efefff3fffffffefbfff7f7fef6fffff6f3g19/4fefaffffffffcefffffffffeceg16/9g14/7ffff",
  "fff6fffeg13/5fff3fffffbffffbg10/e7efffffffffeg11/dg17/dg17/d7ffffffefffffffffd9ffffcff",
  "fafffbfbfffbfffffffbg23/bg29/efefffffffbg11/7fffff3fefeg435/cfffbfbffbffffffff9afeafff",
  "ffffdcg10/eeg17/dg20/bfefffag148/7fffffffffdfdg27/dg10/eff6ffffffffcffffffdfdffdffcg10",
  "/effffffbg10/7dbffffffffcfcfffffffffeg32/7fff7fffffffbffdfdffff6c3fff6g21/3f7g57/377bb",
  "fffffff777f7g11/b"]

/-- Packed bitset 82 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask82 : Nat := sunMask% [
  "g109/eg20/dg20/eg50/dffffffffdg155/eg41/cfdfffddffffffdg121/7g87/7f7fff7fffff7fffffff7",
  "g13/7f7g63/eg11/ef7eefffffffeg17/7f7g21/eg35/7g13/7f7fef7fffff7f7g19/7g110/7g22/dg35/d",
  "g17/ddffffdfffeg93/7fffffffeg674/7g62/cffffffdfdg34/7g59/7g17/7f7fff7g21/7f7g57/777g10",
  "/77f7g12/"]

/-- Packed bitset 83 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask83 : Nat := sunMask% [
  "g109/eg29/dffdffffffffeeg17/bg10/dffdg17/dg12/bg139/dfcdffffffffefeg27/dff5ffffffffcfc",
  "fff55ffffff4g52/bg35/3g26/7g127/bg45/bg19/afeg11/efefffffffag17/3f7g21/eg29/efffff3g13",
  "/7fffff7fffff7g21/7g12/eeg10/eeg31/7fffffffefffeg13/7fff3g33/eg29/dg17/dg17/dfffffffff",
  "ag17/bg53/efeg19/7fffff7fefeg435/cg17/9g11/dg11/eeg17/dg22/efffeg158/dg29/dg22/cffffff",
  "dfdffdffdg10/eg18/dfffffffffeg11/eg32/7g11/bfffffffffed7fffeg81/3f7fffffffff7fff7g11/b"]

/-- Packed bitset 84 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask84 : Nat := sunMask% [
  "g109/eg29/dffdffffffffeeg49/dg12/bg139/dfddffffffffeg41/cfdfffddffffffdg243/3f7g63/af7",
  "fffffffffef7fefffffffag17/3f7g21/eg29/efffff3g13/7fffff7fffff7f3g19/5g57/7g11/eg17/bg4",
  "5/dg35/dg17/dfffffffffag17/bg75/7fffffffeg437/dg17/9fffbg214/7g11/dg38/eff7ffffffffcff",
  "ffffdfdg36/bffffffffeg11/eg32/7g11/bg11/7g25/3g59/3f7g13/7g11/b"]

/-- Packed bitset 85 in the quad geo1r06pos x certificate. -/
noncomputable def certificateQuadGeo1R06PosXMask85 : Nat := sunMask% [
  "g109/eg17/eg23/eg50/dg164/eg41/cfdfffddg168/dg30/77g21/7fffff7f7g109/eg17/7f7g21/eg29/",
  "efffff7g13/7fffff7fffff7g21/6g57/7g25/7fff7g23/eg57/dg27/eg93/7fffff7feg437/eg21/eg61/",
  "efffeg202/7ffffffffcffffffdfdg90/7g49/7f7g57/7f7fffffffff7fff7g12/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R06PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R06PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R06PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R06PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R06PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R06PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R06PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R06PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R06PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R06PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R06PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R06PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R06PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R06PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R06PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R06PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R06PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R06PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R06PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R06PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R06PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R06PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R06PosXMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R06PosXMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R06PosXMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R06PosXMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R06PosXMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R06PosXMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R06PosXMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R06PosXMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R06PosXMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R06PosXMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R06PosXMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R06PosXMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R06PosXMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R06PosXMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R06PosXMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R06PosXMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R06PosXMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R06PosXMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R06PosXMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R06PosXMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R06PosXMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R06PosXMask43
private noncomputable def m44 : Nat := certificateQuadGeo1R06PosXMask44
private noncomputable def m45 : Nat := certificateQuadGeo1R06PosXMask45
private noncomputable def m46 : Nat := certificateQuadGeo1R06PosXMask46
private noncomputable def m47 : Nat := certificateQuadGeo1R06PosXMask47
private noncomputable def m48 : Nat := certificateQuadGeo1R06PosXMask48
private noncomputable def m49 : Nat := certificateQuadGeo1R06PosXMask49
private noncomputable def m50 : Nat := certificateQuadGeo1R06PosXMask50
private noncomputable def m51 : Nat := certificateQuadGeo1R06PosXMask51
private noncomputable def m52 : Nat := certificateQuadGeo1R06PosXMask52
private noncomputable def m53 : Nat := certificateQuadGeo1R06PosXMask53
private noncomputable def m54 : Nat := certificateQuadGeo1R06PosXMask54
private noncomputable def m55 : Nat := certificateQuadGeo1R06PosXMask55
private noncomputable def m56 : Nat := certificateQuadGeo1R06PosXMask56
private noncomputable def m57 : Nat := certificateQuadGeo1R06PosXMask57
private noncomputable def m58 : Nat := certificateQuadGeo1R06PosXMask58
private noncomputable def m59 : Nat := certificateQuadGeo1R06PosXMask59
private noncomputable def m60 : Nat := certificateQuadGeo1R06PosXMask60
private noncomputable def m61 : Nat := certificateQuadGeo1R06PosXMask61
private noncomputable def m62 : Nat := certificateQuadGeo1R06PosXMask62
private noncomputable def m63 : Nat := certificateQuadGeo1R06PosXMask63
private noncomputable def m64 : Nat := certificateQuadGeo1R06PosXMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo1R06PosXMask65
private noncomputable def m65 : Nat := certificateQuadGeo1R06PosXMask66
private noncomputable def m66 : Nat := certificateQuadGeo1R06PosXMask67
private noncomputable def m67 : Nat := certificateQuadGeo1R06PosXMask68
private noncomputable def m68 : Nat := certificateQuadGeo1R06PosXMask69
private noncomputable def m69 : Nat := certificateQuadGeo1R06PosXMask70
private noncomputable def m70 : Nat := certificateQuadGeo1R06PosXMask71
private noncomputable def m71 : Nat := certificateQuadGeo1R06PosXMask72
private noncomputable def m72 : Nat := certificateQuadGeo1R06PosXMask73
private noncomputable def m73 : Nat := certificateQuadGeo1R06PosXMask74
private noncomputable def m74 : Nat := certificateQuadGeo1R06PosXMask75
private noncomputable def m75 : Nat := certificateQuadGeo1R06PosXMask76
private noncomputable def m76 : Nat := certificateQuadGeo1R06PosXMask77
private noncomputable def m77 : Nat := certificateQuadGeo1R06PosXMask78
private noncomputable def m78 : Nat := certificateQuadGeo1R06PosXMask79
private noncomputable def m79 : Nat := certificateQuadGeo1R06PosXMask80
private noncomputable def m80 : Nat := certificateQuadGeo1R06PosXMask81
private noncomputable def m81 : Nat := certificateQuadGeo1R06PosXMask82
private noncomputable def m82 : Nat := certificateQuadGeo1R06PosXMask83
private noncomputable def m83 : Nat := certificateQuadGeo1R06PosXMask84
private noncomputable def m84 : Nat := certificateQuadGeo1R06PosXMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [19396, 18707, 60431, 19369, 5561, 33672, 13544, 17192, 18686, 5605, 5628, 55416, 50334, 13718,
    32598, 59593, 19577, 61105, 62848, 159350, 153185, 134839, 49278, 134289, 5926, 19596, 1595,
    76736, 55794, 14226, 81639, 47705, 5963, 76670, 111516, 1099, 155036, 110475, 92350, 108943,
    154951, 25863, 24277, 85824, 14037, 79210, 150201, 6656, 14437, 19823, 34431, 46407, 62806,
    131070, 125640, 34118, 51112, 72382, 187391, 113784, 78170, 61092, 149160, 124172, 68634,
    60498, 130898, 61127, 26010, 60467, 143616, 153218, 175511, 144193, 14210, 111496, 34186,
    80662, 25889, 62962, 166506, 81878, 19867, 149287, 130848, 167708, 17496, 136094, 90044,
    62876, 465, 136983, 39618, 34060, 79305, 98569, 59913, 17782, 61430, 40615, 103782, 30177,
    135827, 1506, 119643, 166724, 188912, 115589, 137158, 94837, 177255, 135764, 1420, 26165,
    59899, 32850, 72522, 57309, 135293, 131388, 7370, 125069, 32893, 26426, 167963, 15127, 49832,
    122226, 18069, 92593, 1356, 91657, 2352, 63174, 22059, 8979, 8318, 97733, 193269, 103796,
    98184, 63373, 148693, 186690, 85935, 20301, 105680, 59806, 1926, 183477, 184883, 85787,
    186677, 32248, 174922, 9470, 1322, 22682, 191927, 59680, 59712, 22511, 47808, 27011, 29986,
    59751, 169035, 148664, 72808, 122876, 15705, 159592, 122926, 140285, 111978, 131830, 70963,
    121865, 27402, 2591, 154700, 36078, 42139, 134454, 2186, 142018, 104825, 105934, 66494,
    105749, 71026, 119223, 3258, 25346, 101924, 55019, 105962, 14896, 8866, 66538, 70898, 154629,
    110786, 55050, 136195, 27530, 90827, 59951, 168540, 141973, 69133, 128123, 67463, 90160,
    66329, 68001, 2618, 155787, 1998, 41797, 158219, 87129, 47504, 42182, 18230, 127939, 41921,
    14474, 87618, 14849, 47969, 27262, 101911, 166159, 174892, 85196, 150697, 2899, 36235, 111879,
    181015, 162315, 112259, 155806, 41899, 102362, 114229, 166136, 31899, 157566, 134495, 50516,
    98945, 2243, 54150, 195845, 207125, 96422, 96432, 110702, 106138, 217068, 71634, 204855,
    212419, 186199, 170742, 182995, 3443, 128199, 210525, 69742, 206110, 71650, 27670, 195919,
    189836, 104078, 177429, 135975, 88050, 193495, 143865, 219118, 88143, 132195, 135620, 71193,
    184967, 183872, 136235, 221014, 88175, 3676, 116354, 210603, 151286, 88346, 125140, 48326,
    214481, 123271, 203128, 169464, 112483, 196027, 174504, 114380, 123320, 142390, 10575, 153435,
    187738, 93555, 155008, 157743, 166955, 91008, 10678, 156273, 36813, 209294, 168019, 177607,
    211648, 182152, 219321, 185176, 183360, 151644, 142517, 163668, 10900, 4380, 4575, 10989,
    213554, 104901, 109648, 11150, 190123, 197441, 91474, 220038, 169761, 192698, 58230, 94002,
    107162, 74687, 37065, 99983, 19270, 83706, 44126, 156504, 16465, 128982, 151940, 95081,
    217328, 221817, 21310, 138604, 37347, 91994, 163908, 123661, 83829, 130110, 94272, 37589,
    37614, 197512, 191078, 75192, 48741, 177802, 197523, 4963, 210383, 212731, 220022, 172720,
    129071, 133240, 58730, 215705, 135514, 124364, 92061, 217152, 33495, 165036, 129094, 184244,
    94425, 156789, 21413, 12093, 16604, 75463, 96523, 187060, 212530, 195480, 52271, 113165,
    123897, 173136, 29143, 124921, 216034, 144041, 136373, 113282, 85442, 45132, 216049, 16755,
    65001, 70194, 138941, 141439, 89647, 202211, 121608, 202231, 45355, 25067, 162403, 206016,
    179224, 221834, 29295, 178090, 124084, 215122, 30679, 110085, 45757, 139150, 214241, 210902,
    214853, 184391, 134094, 208692, 162852, 183396]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat := [25132]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 17083, 30713, 38709, 13611, 5548, 55388, 17149, 153156, 110609, 134171, 154596, 50357,
    49292, 33814, 130782, 59544, 118839, 126870, 33900, 24162, 33797, 33837, 50310, 33918, 71985,
    71924, 128, 19491, 71872, 17298, 134995, 77866, 30721, 33859, 81673, 197, 25511, 38913, 22634,
    200364, 81221, 194039, 19921, 32697, 76653, 62039, 39566, 130999, 34492, 39032, 19616, 90470,
    76584, 700, 18793, 71946, 130839, 61297, 80684, 25204, 46474, 54561, 25633, 54669, 162886,
    68609, 20063, 5988, 56089, 14652, 104784, 134158, 14127, 6741, 31684, 38893, 6087, 18000,
    6834, 183326, 158148, 32639, 72166, 124715, 97861, 7690, 121635, 35770, 51679, 150389, 35710,
    6078, 17543, 162173, 728, 762, 101472, 157445, 110628, 115619, 40112, 96630, 26218, 196648,
    125015, 166390, 111943, 15101, 181710, 119173, 27024, 159475, 77081, 35956, 27425, 20832,
    120906, 35585, 175611, 9288, 140422, 73472, 153345, 137413, 76853, 130824, 18025, 14511,
    144938, 20093, 92469, 175443, 112147, 122860, 71719, 14453, 1720, 121777, 150472, 35825,
    61444, 98669, 105366, 15084, 18150, 114749, 115675, 130600, 129599, 161858, 56864, 105697,
    42148, 149915, 79448, 42199, 144502, 69035, 40856, 68124, 134525, 189569, 41580, 183512,
    50630, 189772, 179407, 194190, 204243, 153979, 194366, 216244, 172130, 174981, 109464, 198907,
    220739, 70003, 103568, 116595, 140149, 123384, 146691, 200155, 125533, 86294, 126595, 123444,
    43813, 60301, 107370, 143954, 44303, 107459, 81001, 220650, 142966, 83969, 23845, 221850,
    190305, 161425, 75725, 89523, 124400, 30592, 115471, 65050, 84386, 70277, 76111, 61753]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [24156, 21955, 55406, 76417, 13574, 140030, 55689, 60442, 21529, 25471, 121217, 46266, 158022,
    17129, 97348, 141063, 25589, 70913, 141710, 193398, 76481, 54647, 17970, 29922, 47336, 102209,
    99089, 77118, 110492, 82495, 36590, 87053, 155867, 201575, 204394, 43899, 140915]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [21955, 158133, 17129, 21529, 104, 55689, 136485, 55406, 164, 135079, 121217, 25471, 13823,
    141687, 158022, 155359, 21539, 29922, 71390, 141063, 1231, 25588, 155391, 203365, 9119, 82495,
    76481, 55634, 56019, 70772, 19638, 120850, 128323, 105466, 179368, 69157, 159562, 110492,
    36590, 87053, 47142, 155959, 3540, 201575, 88641, 204394, 216210, 157034]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [158133, 104, 136485, 55406, 21563, 96716, 97348, 135079, 21539, 13823, 158022, 121217, 155359,
    17399, 71561, 71390, 119522, 33742, 141063, 25588, 155391, 85856, 15045, 179368, 66303, 9119,
    77118, 76481, 54206, 54647, 33293, 128323, 87383, 47336, 102209, 9193, 159562, 36590, 79580,
    87053, 155959, 3540, 221864, 201575, 204394, 192365, 85471, 157034]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [24156, 21955, 17117, 76417, 104, 55689, 21529, 13574, 164, 17939, 17129, 97348, 136064, 1231,
    25589, 141710, 203365, 69157, 82495, 155359, 21539, 21611, 56019, 29922, 162594, 18987,
    105466, 24486, 87053, 138460, 216210]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [5511, 136485, 158133, 17129, 50301, 17149, 13611, 55406, 21955, 33406, 65903, 164, 94633,
    23716, 128, 29722, 13823, 33797, 136955, 33900, 71985, 33935, 21539, 25509, 97635, 134158,
    59871, 34737, 6087, 80198, 101531, 62039, 80684, 1129, 29922, 194039, 1231, 17399, 134784,
    19638, 21659, 130130, 39416, 46519, 25204, 105219, 17607, 121733, 81673, 33293, 62898, 25633,
    32697, 150212, 19672, 145755, 7590, 33858, 130839, 118966, 81221, 68609, 130999, 155414,
    161512, 46449, 50370, 148996, 1200, 71390, 450, 46497, 31358, 85856, 14652, 40112, 14747,
    90074, 26635, 41063, 34678, 155391, 153752, 6280, 124715, 54824, 61408, 35103, 51569, 40149,
    215218, 47357, 7471, 111959, 77139, 142032, 27315, 71065, 70772, 125462, 150272, 157447,
    87365, 134420, 15660, 115675, 130600, 174654, 159562, 155641, 47114, 131596, 47142, 35694,
    55834, 120850, 187392, 128327, 125483, 47331, 114830, 15101, 122976, 87440, 77081, 3075,
    24481, 82529, 66375, 68944, 9288, 15840, 131514, 150844, 171197, 111592, 98872, 91704, 134525,
    189569, 104731, 168561, 169080, 50630, 189772, 155957, 27578, 166763, 202500, 60787, 3540,
    93374, 106363, 126401, 172326, 135896, 135434, 106846, 168402, 90299, 93752, 116956, 123497,
    146903, 210436, 129011, 44303, 37454, 175249, 12210, 58877, 170261, 37935, 85745, 140933,
    216074, 214109, 170394, 216532, 201272, 70277, 199552, 124644, 21515, 209473, 104540, 13502]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [39, 17168, 30713, 17083, 50357, 55388, 141063, 59544, 134995, 130782, 49292, 54206, 18793,
    80627, 24162, 121217, 33837, 33918, 110609, 19616, 23760, 139287, 56019, 39032, 90470, 22907,
    118839, 197, 20063, 14127, 6078, 5988, 23583, 60656, 728, 101512, 14453, 35839, 153345,
    174911, 183512, 106047, 22047, 39073, 6834, 108857, 60607, 122860, 26593, 125015, 127777,
    69115, 69157, 175611, 73472, 68124, 36590, 70003, 103568, 140149, 132686, 126595, 89523,
    115471, 217276, 123957, 65050, 61753]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39, 31244, 17172, 17083, 153142, 49288, 286, 24162, 5709, 14275, 54206, 197, 135015, 19538,
    6822, 164673, 162597, 20063, 21977, 47682, 49667, 23583, 90470, 24293, 6461, 157495, 17453,
    62984, 14372, 92454, 210963, 69115, 9095, 22307, 29826, 23543, 22047, 39073, 90121, 26133,
    90497, 153274, 18987, 119592, 105367, 131697, 73698, 90663, 26842, 106047, 192291, 216468,
    186470, 57813, 151377, 190063, 85354, 11372, 220096, 181178, 192876, 171854]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39, 17168, 55388, 50357, 153142, 141063, 134995, 130782, 80627, 49292, 18793, 118839, 24162,
    121217, 33837, 286, 134196, 5709, 6822, 149425, 110609, 33918, 17453, 164677, 33724, 19538,
    23583, 19616, 22907, 14127, 14453, 150480, 35839, 69280, 174911, 183512, 106047, 5689, 5988,
    5836, 39032, 32639, 728, 101512, 134355, 90497, 104813, 127777, 69115, 9217, 41264, 8730,
    164797, 68124, 36590, 79584, 86272, 57815, 140149, 136465, 11372, 163932, 89523, 115471,
    217276, 123957, 76153, 61753]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [30713, 17083, 153142, 118839, 55689, 59544, 49288, 25471, 17298, 29772, 33837, 5709, 13654,
    30721, 14127, 71970, 23760, 158017, 197, 56019, 817, 22047, 19616, 23812, 111475, 90911,
    22906, 17453, 61297, 6877, 122781, 39735, 14453, 153274, 35839, 29786, 29826, 20063, 5988,
    150066, 90470, 165799, 111413, 46546, 8276, 18987, 87684, 90697, 153345, 139287, 34445, 66087,
    39073, 130927, 32639, 130985, 60607, 122860, 115619, 7305, 92454, 26593, 125023, 66256, 72600,
    125321, 69157, 164893, 73033, 149592, 41975, 200823, 93148, 68124, 77489, 86272, 209515,
    192291, 103568, 151377, 174194, 140149, 11134, 102860, 11206, 11372, 48901, 23260, 16735,
    123957, 181178, 113692]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 158133, 5548, 136485, 55388, 55406, 21955, 17168, 94633, 81769, 49292, 134995, 155359,
    154596, 59544, 50357, 54206, 130782, 18793, 5709, 110609, 24162, 136955, 33797, 33918, 25574,
    286, 81673, 111238, 33724, 29722, 76481, 141063, 19538, 134196, 25509, 121217, 118839, 33837,
    71561, 139287, 19921, 194039, 6087, 81221, 39656, 158022, 25204, 19638, 130824, 22634, 32697,
    54525, 134158, 80277, 164673, 19616, 39566, 155391, 450, 200364, 17298, 150055, 39032, 25633,
    153752, 91582, 700, 197, 62039, 17399, 38893, 148996, 23583, 61352, 120850, 54647, 33293,
    6078, 5988, 59871, 130999, 728, 101472, 124715, 40420, 1401, 67733, 85856, 22907, 35839,
    15101, 102199, 87440, 149915, 33858, 76653, 14127, 46449, 46474, 5828, 25990, 157445, 97861,
    122860, 128327, 101512, 14453, 115619, 90074, 35172, 181710, 119173, 179368, 66062, 69115,
    82154, 9119, 36541, 27226, 155815, 159562, 8730, 153345, 174911, 27315, 15491, 183512, 106047,
    32639, 135043, 92469, 144991, 71719, 111714, 144447, 96630, 35770, 166390, 27024, 127777,
    115675, 213384, 130600, 77081, 97014, 119860, 54270, 41264, 131514, 121361, 69280, 36590,
    79580, 93013, 189569, 41580, 210237, 155959, 151020, 216240, 145182, 191390, 210533, 168601,
    193540, 109464, 198907, 220739, 103568, 140149, 109569, 123384, 200153, 134930, 184547,
    156561, 107370, 143954, 189537, 113014, 195305, 209580, 215082, 204043, 115471, 85471, 208971,
    217276, 123957, 157034, 218969, 59274, 100818, 193122, 61753]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [23500, 33900, 33814, 126870, 23523, 97348, 71985, 62898, 62998, 72166, 73263, 128, 134404,
    1129, 18150, 168561, 130839, 76853, 119522, 7690, 26218, 104784, 1557, 146084, 68056, 53357,
    105697, 64018, 92905, 77118, 68124, 137413, 87053, 79585, 184926, 119262, 189895, 104091,
    3540, 126458, 75725, 124400, 136395]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [13611, 23500, 164, 23716, 33931, 38803, 33900, 316, 62898, 128, 964, 183471, 67970, 1235,
    39116, 21977, 6822, 5911, 1129, 40050, 215218, 104784, 145810, 7044, 125990, 68124, 22067,
    168561, 79584, 3540, 169268, 3659, 83117, 5417, 216074, 216356]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [23500, 38803, 106, 126870, 23523, 5911, 964, 17472, 70772, 19491, 65905, 62998, 183471, 67970,
    176847, 82415, 76853, 61313, 6822, 114016, 26133, 215218, 26218, 72787, 53357, 105697, 64018,
    102260, 135169, 92905, 77118, 68124, 79585, 86274, 82747, 174946, 189895, 219206, 207448,
    3659, 83102, 83117, 136395, 5417, 75772, 216074, 133869, 65401, 65461]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [13611, 30713, 17083, 17149, 17129, 77866, 164, 33814, 33931, 104, 13823, 19491, 33900, 71985,
    90470, 21539, 1231, 128, 97635, 76864, 54669, 215218, 7690, 26218, 125015, 15084, 146084,
    105697, 82415, 9288, 68124, 47142, 3540, 221864, 43813, 75725, 216074, 65050]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 17117, 17083, 30713, 158133, 13611, 21529, 21955, 17129, 17149, 55689, 155359, 164, 50357,
    154596, 33680, 59544, 13823, 21539, 104, 33837, 71872, 33918, 30721, 77866, 33900, 136955,
    17278, 128, 197, 71985, 18000, 139287, 29786, 153743, 19491, 130130, 62039, 18025, 136004,
    46243, 14511, 56065, 1231, 29922, 20063, 61297, 19616, 125749, 6111, 141687, 157445, 177266,
    56019, 22047, 54561, 155391, 162173, 6834, 23760, 32639, 87188, 69157, 55634, 25511, 130839,
    6078, 70772, 76864, 39073, 103650, 158148, 6946, 39592, 40149, 125023, 178161, 105466, 115675,
    168388, 98292, 77139, 82495, 82127, 14127, 55861, 1664, 14453, 203365, 18961, 196648, 26225,
    35839, 181710, 27026, 114749, 109244, 3045, 124268, 175611, 9288, 153345, 15466, 35710, 81891,
    111645, 7182, 30142, 122860, 128323, 119605, 115619, 7305, 8276, 148683, 111943, 114830,
    215541, 166535, 18987, 76816, 51353, 77073, 118888, 121335, 85142, 99080, 119993, 69048,
    68124, 71065, 77533, 189772, 3540, 158106, 109464, 126401, 103568, 99690, 53083, 143873,
    140149, 200153, 126595, 52143, 11134, 93943, 60301, 216210, 221884, 112913, 44564, 142966,
    212714, 190309, 113197, 23260, 16735, 80151, 217195, 65050, 214109, 12822, 201996, 65414,
    206957]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [55388, 5548, 13570, 136485, 54022, 110158, 17298, 130782, 33814, 136064, 81221, 38717, 81673,
    29824, 34492, 39566, 183421, 71970, 25589, 6741, 39032, 130999, 18793, 183761, 81813, 80676,
    25204, 150066, 76584, 141710, 6087, 119717, 14652, 129599, 105697, 137413, 77491, 116595,
    123444, 84232, 115471, 217276, 70277]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [5511, 136485, 52464, 54022, 17298, 38717, 50301, 33858, 65903, 34695, 81221, 194039, 23812,
    33406, 33935, 81673, 97635, 150066, 71390, 71970, 81813, 19638, 204222, 153274, 142032,
    183761, 19672, 130999, 7590, 14652, 22906, 26635, 111959, 24481, 129834, 164893, 159562,
    73033, 155957, 192291, 44303, 48901, 115471, 76033, 181178, 70277, 209473]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [5511, 55388, 136485, 5548, 17298, 130782, 50301, 38709, 33935, 39032, 81221, 194039, 121733,
    55406, 18793, 71970, 81673, 80684, 6741, 97635, 6087, 215218, 25204, 19638, 71390, 76584,
    130999, 7590, 111959, 33858, 25633, 40420, 111714, 14652, 134420, 7471, 159562, 73472, 155959,
    70003, 116595, 123444, 44303, 115471, 217276, 76033, 70277]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [5511, 52464, 54022, 38717, 50301, 134171, 136064, 76509, 29824, 19824, 65901, 34695, 67919,
    25589, 6741, 97635, 23812, 33406, 183761, 150066, 22724, 46129, 141056, 71970, 81813, 76584,
    26032, 150133, 72190, 46385, 81718, 19672, 183421, 155471, 22906, 193398, 78356, 148374,
    153274, 176114, 85127, 115983, 77489, 192291, 82930, 159923, 129105, 76033, 181178, 70273]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [134831, 17172, 13553, 17129, 153142, 13611, 24162, 81774, 110609, 106, 29722, 59593, 17702,
    17349, 13718, 134219, 13844, 38839, 55669, 49288, 134835, 21942, 23738, 52493, 124659, 46390,
    19538, 25511, 134995, 84990, 50833, 94633, 31565, 38849, 21611, 82, 34431, 47705, 34389,
    111474, 55995, 55838, 95281, 39429, 141689, 46584, 187391, 153754, 144927, 120923, 39408,
    97645, 13976, 66031, 145772, 131035, 110764, 14275, 39068, 34737, 127885, 39674, 18059, 6822,
    80648, 14402, 97620, 33528, 1033, 34678, 130927, 25825, 87107, 90121, 193423, 90911, 130977,
    981, 50380, 94673, 17399, 76736, 33293, 14953, 120850, 162597, 24442, 77012, 98128, 15109,
    150372, 7104, 15154, 79227, 90652, 147876, 140737, 1720, 62121, 129553, 98012, 54852, 163048,
    7681, 90497, 47331, 32893, 119647, 174814, 96816, 15629, 166534, 51329, 154256, 15101, 171141,
    105466, 179368, 24314, 143728, 141969, 159556, 99097, 30051, 51467, 8730, 3262, 126120, 64203,
    41546, 153615, 96103, 61539, 22682, 49524, 162777, 59713, 91657, 114075, 87365, 154676, 92454,
    86048, 162490, 30165, 26340, 1521, 164847, 102150, 150524, 114136, 32062, 81938, 17665,
    122904, 63227, 141538, 7865, 125976, 176104, 15221, 7934, 213382, 120957, 130600, 206267,
    112207, 63411, 8420, 56774, 109259, 159610, 128468, 163034, 47508, 9321, 124790, 2870, 126170,
    97036, 121361, 165451, 118116, 8742, 85892, 87684, 18263, 47106, 137373, 55019, 174888, 73897,
    128185, 111869, 63767, 92224, 101679, 39905, 91685, 135250, 66007, 127805, 76800, 80764,
    82047, 7059, 111959, 92675, 69133, 150549, 119425, 131697, 112011, 139378, 129823, 127012,
    9120, 67078, 53486, 9192, 25342, 140117, 98261, 53502, 61532, 184883, 149914, 51223, 51788,
    122964, 124764, 36573, 27226, 106015, 95328, 15840, 69022, 69035, 171164, 53313, 101565,
    110783, 137606, 49604, 24481, 141872, 15274, 81324, 96566, 135734, 35520, 128492, 87739,
    64344, 216429, 9685, 49990, 203877, 87885, 69474, 142111, 216698, 137657, 189615, 203004,
    206221, 188218, 216468, 220749, 93374, 210603, 48216, 194444, 99482, 207199, 130636, 156119,
    191149, 132376, 115256, 199243, 186578, 146519, 16223, 165522, 151399, 201050, 135434, 10575,
    153433, 112605, 10637, 151452, 96010, 58007, 190063, 154440, 146636, 168019, 182154, 79635,
    168402, 126574, 174675, 55327, 4242, 216507, 157831, 127361, 33079, 216514, 88692, 179480,
    132840, 199826, 195272, 211283, 161716, 4521, 93943, 128873, 104913, 169736, 112782, 148195,
    167206, 210009, 99902, 210026, 156561, 160483, 209576, 163908, 58475, 120423, 167357, 188684,
    11690, 159168, 160532, 133112, 92002, 107432, 162110, 37614, 48741, 177086, 147022, 174042,
    83974, 220380, 81390, 100291, 84094, 94425, 138753, 162627, 220096, 12051, 160737, 133448,
    148891, 171393, 79762, 165192, 172997, 152338, 195480, 94524, 164273, 50199, 60349, 198427,
    84381, 140000, 216532, 152512, 114597, 152537, 190418, 122128, 198442, 157012, 108182, 67149,
    65287, 200621, 202920, 206016, 135583, 100860, 65460, 70437, 38543, 78247, 65550, 208304,
    78742, 31227, 198500, 13039, 200650, 195111, 195578, 117796, 152848, 143577, 215410, 66968,
    110085, 221895, 16935, 49062, 148321, 108644]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (2, -1, -1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [39, 21955, 55406, 5509, 49173, 50301, 13544, 5561, 33672, 60417, 38763, 22291, 5709, 17939,
    33935, 153185, 29826, 33406, 135015, 164, 21573, 17453, 68634, 92218, 25633, 72073, 34186,
    1235, 450, 24268, 24293, 150212, 34250, 495, 31290, 23543, 49667, 51151, 81673, 39116, 21977,
    49278, 51010, 95486, 66087, 61141, 81718, 30895, 130902, 7577, 46443, 70772, 30812, 34773,
    1200, 81221, 150272, 167922, 61408, 18965, 131226, 18987, 31764, 67930, 32960, 71767, 109324,
    22871, 144512, 98315, 56019, 134856, 31684, 54356, 79175, 18069, 40445, 137158, 1401, 177240,
    8979, 51294, 33453, 35103, 153788, 40112, 51569, 26559, 90074, 7471, 179533, 71595, 66311,
    2591, 98799, 59680, 177255, 161512, 14747, 90958, 78310, 114830, 166724, 19100, 124513,
    119592, 167961, 105367, 72654, 41063, 66203, 59969, 147965, 57084, 22990, 51362, 66375, 23027,
    35484, 85140, 158219, 18230, 150844, 195845, 116019, 155957, 3540, 136061, 67496, 172213,
    21136, 126389, 215313, 172326, 114976, 146569, 186807, 172398, 129972, 178745, 83329, 200886,
    10954, 156389, 11558, 190983, 107340, 142893, 210436, 91994, 215784, 189234, 16587, 216635,
    38236, 12586, 183052, 202695, 84446, 201349, 12709, 220967, 70482, 205464, 206452, 16871,
    199538]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [22417, 17083, 158133, 33750, 29700, 33774, 55408, 65903, 114672, 21539, 65879, 32513, 19867,
    32491, 90574, 80662, 5628, 72104, 80198, 76670, 46449, 62984, 142018, 34720, 5963, 6461,
    140335, 17782, 174654, 18247, 101531, 97561, 111516, 2371, 63154, 20181, 175461, 20651,
    161848, 80013, 87129, 207652, 205281, 190123, 217328, 5240, 45255]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8, 52464, 22417, 31496, 136485, 110453, 94615, 33680, 136064, 25859, 113742, 5628, 62984,
    137006, 267, 34720, 72231, 90574, 34290, 90531, 97969, 96617, 130929, 34572, 72104, 50429,
    149429, 2343, 7317, 103958, 94793, 61487, 5689, 101531, 76666, 31907, 5813, 97561, 150060,
    17548, 964, 6461, 85767, 164821, 103525, 60910, 40487, 207590, 46907, 24400, 72468, 40723,
    82064, 24609, 162278, 77118, 69514, 156243, 151653, 5240]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [22417, 158133, 136485, 17506, 14057, 110453, 141063, 39454, 65903, 46449, 125308, 90574, 34290,
    90531, 77897, 96617, 19575, 80198, 76670, 25863, 25656, 39811, 94793, 51853, 5628, 25471,
    39130, 964, 62984, 125640, 39466, 2343, 97969, 210963, 207590, 103958, 24609, 5689, 101531,
    20062, 81638, 1134, 149429, 148472, 103525, 119657, 35876, 161848, 80013, 174654, 1910,
    174879, 8546, 41264, 77118, 73437, 115888, 141270, 205281, 151718, 16368, 5240, 117638, 62349,
    18639]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [52468, 17083, 54022, 158133, 135031, 29708, 31496, 33688, 33774, 114672, 32513, 110453, 76417,
    78266, 113742, 19867, 32598, 72104, 6877, 5624, 136064, 130714, 90574, 80662, 25471, 14128,
    34720, 148996, 81660, 2343, 199066, 174654, 18247, 20063, 31905, 29932, 14210, 63154, 79269,
    20181, 77240, 26451, 111786, 80013, 82064, 69506, 142517, 151718, 155296, 170791, 192940]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8, 32473, 49173, 22431, 60417, 18712, 52468, 136485, 5511, 31496, 38763, 110453, 76461, 33688,
    13544, 21910, 46157, 33935, 267, 5628, 55688, 136064, 19483, 31590, 29851, 25633, 144835,
    96617, 149429, 103692, 76547, 25859, 207636, 34572, 165804, 22010, 31548, 19575, 150060, 1134,
    14311, 81221, 90057, 51010, 61322, 50429, 150212, 50542, 128367, 56019, 817, 49667, 30812,
    6644, 171046, 150201, 55958, 97969, 103958, 90074, 33839, 31907, 14233, 5813, 134856, 21977,
    17548, 103744, 46646, 85767, 90531, 14147, 18827, 964, 24520, 189684, 135956, 97463, 80517,
    63317, 22500, 60910, 40487, 33453, 35103, 161512, 26559, 207590, 24400, 94793, 61487, 161193,
    76666, 901, 46302, 81638, 130929, 62944, 94741, 54825, 137158, 101685, 115557, 103525, 1785,
    40967, 34872, 101749, 96647, 20651, 20664, 114866, 174879, 3130, 47462, 35484, 162278, 102278,
    32786, 71752, 73437, 115888, 98780, 144512, 73022, 102340, 15886, 114254, 41490, 87835,
    113923, 155959, 69514, 67496, 166829, 167736, 146471, 146486, 184488, 106501, 205725, 145537,
    62236, 213024, 156243, 206741, 93694, 198296, 209968, 21320, 197523, 92026, 121934, 105051,
    221674, 161427, 75463]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [39, 54022, 111228, 5709, 5689, 55634, 113742, 33850, 81673, 78266, 17453, 135031, 34250, 97561,
    34290, 31974, 294, 101531, 1235, 22439, 34720, 54364, 56189, 164821, 18069, 40445, 1401,
    96691, 90958, 40711, 67930, 59969, 24609, 78586, 32344]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [25160, 54022, 111228, 55634, 113742, 49724, 33850, 72011, 78266, 90624, 13762, 67915, 97561,
    52891, 127396, 34290, 46674, 31851, 86182, 85872, 46223, 17280, 294, 55787, 940, 39116, 22439,
    54681, 13952, 29932, 5963, 53012, 154483, 31974, 164821, 153788, 51299, 96691, 35800, 131663,
    59969, 27472, 69233, 2854, 8142, 153309, 101895, 93255, 94964, 169692, 201243, 191206]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [55406, 5709, 111228, 5689, 49724, 71898, 166022, 54681, 52891, 46223, 17280, 90624, 167922,
    153788, 153185, 72011, 294, 316, 101531, 1235, 39116, 62984, 54364, 56189, 5963, 127763,
    110314, 34290, 46674, 164821, 1401, 86182, 51294, 40711, 67930, 159495, 24609, 36160, 2854,
    148070, 101895, 157566, 26928, 181757, 93255, 179341, 168114, 107340, 32344, 75436]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [25160, 54022, 5709, 55634, 113742, 49724, 33850, 55442, 80188, 78266, 135031, 17453, 97561,
    154483, 35800, 13762, 153185, 130766, 67915, 940, 22439, 13952, 29932, 62984, 164821, 40445,
    96691, 90958, 131663, 155534, 59969, 63672, 98315, 87030, 153309, 151782, 32345, 191206,
    185605]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [39, 55406, 5509, 22417, 49173, 60417, 13544, 136485, 5709, 38763, 22291, 5689, 111228, 59545,
    17506, 33688, 5628, 25471, 5666, 316, 55688, 17453, 76547, 294, 21573, 72073, 153185, 14057,
    62808, 144835, 1235, 149429, 148472, 180217, 5813, 25859, 25633, 81673, 20062, 24293, 31290,
    150212, 51010, 14147, 49667, 81223, 39454, 34250, 19575, 49264, 130929, 39116, 137006, 90531,
    96617, 81638, 17548, 39466, 46646, 34290, 49450, 97969, 101531, 46443, 76666, 901, 46302,
    18827, 34572, 964, 62936, 54364, 39811, 167922, 18965, 92569, 207590, 103958, 94793, 67930,
    131662, 61487, 51853, 2842, 22871, 72086, 39130, 30812, 1134, 79032, 62984, 55983, 24512,
    5963, 2343, 40487, 90958, 26451, 105367, 200142, 40711, 161848, 24609, 174879, 35484, 41264,
    126065, 102291, 71767, 33839, 134856, 21977, 56189, 1401, 103525, 56561, 60910, 35103, 153788,
    114091, 150480, 119761, 72574, 119592, 15660, 137137, 29912, 66197, 159495, 147965, 71595,
    147975, 2591, 141861, 192101, 47462, 9217, 32786, 71752, 18230, 77118, 41910, 73437, 115888,
    141270, 92739, 22894, 126106, 57465, 155959, 19195, 67496, 183876, 21136, 62236, 106775,
    151653, 198296, 86525, 180174, 28422, 206780, 194614, 156389, 4491, 107340, 142889, 138634,
    210436, 117261, 75436, 5240, 184837, 198079, 133741, 117638, 59158, 45299, 201349, 179157,
    12709, 201252, 138990, 221905, 100841, 45510, 205464, 18639, 108447, 199538, 139121, 220342]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [21955, 5561, 17939, 29826, 110453, 72011, 19483, 52496, 71898, 80198, 141063, 135015, 95486,
    68634, 33935, 450, 144190, 130902, 49426, 33406, 54206, 5926, 34773, 62952, 150173, 18069,
    51569, 7471, 174654, 109324, 78104, 46449, 5911, 61141, 119554, 19991, 40445, 137158, 26165,
    7661, 210963, 90078, 72654, 35876, 80013, 1926, 32960, 215317, 178749, 127528, 33483, 38236,
    209631, 206452]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8, 18712, 31496, 110455, 78104, 54681, 46157, 141063, 96933, 31548, 33931, 267, 14311, 144190,
    80517, 21910, 136064, 71898, 72011, 19483, 61322, 150060, 166022, 46674, 18069, 31907, 14233,
    5911, 50429, 61143, 85767, 55958, 61268, 51294, 33453, 26165, 90074, 59967, 41713, 102278,
    181757, 93255, 69514, 57958, 185157, 179341, 21320, 121934, 84060]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [110455, 33724, 78104, 118839, 52496, 71898, 72011, 267, 119494, 150008, 33853, 31548, 96933,
    108906, 157445, 33931, 141063, 144168, 5828, 95486, 144190, 49426, 21910, 33406, 996, 23596,
    49361, 62952, 61141, 85767, 46674, 80517, 145436, 2558, 163142, 197940, 54206, 31907, 34452,
    34507, 145331, 5911, 55958, 61268, 14622, 26165, 7661, 119749, 90078, 40225, 72728, 55572,
    131535, 181757, 69514, 57958, 185157, 33483, 214003, 58730, 194827, 170101, 209435, 65606]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8, 5561, 31496, 110453, 55634, 46157, 31548, 141063, 450, 267, 95486, 80517, 94615, 33935,
    19483, 61322, 31684, 22439, 150060, 14311, 85767, 18069, 24400, 21910, 31907, 14233, 56019,
    50429, 49361, 61141, 51151, 40445, 51294, 33453, 7661, 90074, 59969, 162278, 102278, 69514,
    160172, 21320, 121934, 16587]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8, 54022, 52468, 31496, 5509, 76461, 110453, 25178, 33688, 46157, 55634, 32513, 5709, 25521,
    130766, 33935, 135031, 19577, 267, 31590, 150024, 17453, 5624, 113742, 136064, 90057, 207636,
    450, 80188, 31654, 78266, 103682, 14210, 6971, 96617, 33850, 25859, 22010, 150201, 153185,
    51151, 79149, 130929, 30895, 81221, 90574, 19483, 49667, 30125, 97463, 31905, 940, 22439,
    150060, 134784, 50429, 81718, 79175, 46205, 67915, 97561, 61322, 21977, 23543, 72104, 59675,
    29932, 24520, 62944, 17607, 46646, 26559, 131226, 159405, 77240, 87030, 112092, 901, 46302,
    34720, 964, 54825, 137158, 56563, 7335, 171956, 96691, 72409, 40208, 90958, 90074, 137599,
    18162, 114870, 3053, 94868, 2891, 102333, 98338, 93148, 87075, 76666, 56019, 14147, 55442,
    54356, 114016, 39900, 40445, 54705, 197131, 177240, 128438, 60910, 167922, 61408, 40487,
    161512, 51569, 26566, 143702, 79269, 35751, 61438, 193398, 7029, 24400, 20246, 41063, 111786,
    20651, 59969, 82087, 36018, 69214, 99043, 131443, 102278, 64085, 150844, 66494, 80830, 98292,
    98799, 64145, 98315, 73022, 114254, 59831, 134488, 97811, 98424, 56946, 150961, 87890, 69514,
    21136, 215313, 210984, 211865, 146471, 146486, 184488, 125121, 205725, 43594, 88594, 143901,
    136295, 28370, 96656, 184534, 83464, 163771, 163776, 163820, 220048, 80966, 21320, 58539,
    197523, 217894, 111013, 32345, 208157, 5241, 180707, 188560, 216627, 147342, 109878, 18512,
    109907, 205411, 170252, 187084, 18599, 29132]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [60417, 158133, 33672, 94615, 49173, 50301, 164, 46222, 34250, 81673, 19867, 60702, 19491,
    159272, 33406, 25633, 49407, 90046, 33837, 1235, 26314, 20004, 55562, 114830, 179533, 49278,
    55794, 134858, 155036, 6877, 79157, 92797, 57000, 145296, 177282, 110648, 51362, 82281, 98284,
    157566, 91704, 166829, 207458, 43011, 199202, 204837, 106501, 206741, 200886, 218533, 189537,
    169957, 142966, 28835, 175263, 44837, 177914]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [25160, 18712, 60417, 136485, 13544, 71946, 25633, 60702, 49173, 171046, 25144, 33406, 76547,
    14233, 39103, 150212, 13762, 33839, 51010, 14311, 80517, 2343, 54703, 103958, 155534, 134856,
    148997, 111413, 79157, 90531, 115557, 141828, 177282, 40967, 34872, 101749, 94793, 82281,
    47462, 119905, 110675, 103328, 73851, 19195, 206741, 218533, 86745, 37699, 191206, 185605,
    175263, 44837, 177914]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [39, 18712, 136485, 60417, 22417, 13544, 38763, 49173, 50301, 25633, 81673, 34250, 76547, 14233,
    81638, 33839, 1235, 51010, 14311, 149429, 150212, 80517, 103958, 49278, 134856, 34572, 90531,
    2343, 18069, 1401, 103525, 177282, 34872, 94793, 61487, 98766, 206741, 151653, 210436, 169957,
    221674]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25160, 18712, 33672, 71946, 25144, 60702, 62898, 50301, 33406, 39103, 136004, 150212, 147792,
    121839, 18284, 33837, 19491, 14307, 2447, 55562, 56671, 164756, 155534, 55794, 817, 155036,
    111413, 79157, 119476, 92797, 34856, 176667, 177282, 35133, 40990, 179533, 41106, 35982,
    82281, 41225, 165434, 8077, 51442, 98284, 141947, 3233, 73851, 166829, 43011, 199202, 48264,
    60957, 218533, 86745, 83809, 221674, 185605, 44837, 50747]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [39, 17168, 136485, 13544, 55406, 21955, 55669, 82, 24162, 29722, 50342, 155345, 5709, 286,
    33406, 94633, 38803, 76538, 5628, 110609, 33931, 54206, 33858, 5689, 46059, 141063, 134995,
    153199, 19538, 159350, 316, 13844, 52496, 76547, 21573, 106, 76670, 964, 34676, 62821, 149425,
    200364, 85645, 130902, 39811, 31290, 21659, 25863, 145762, 167700, 81223, 49264, 5911, 61141,
    153752, 34250, 61352, 101531, 56189, 1200, 72073, 49426, 60467, 17399, 26010, 6496, 51125,
    39116, 47707, 79032, 150212, 62962, 127915, 130999, 51104, 120850, 19685, 134856, 46449,
    157445, 6822, 70772, 21977, 54364, 130927, 125650, 147876, 26165, 72522, 2404, 125481, 168513,
    119592, 92469, 94741, 149504, 114016, 124715, 1401, 2352, 128327, 97702, 56561, 22907, 61408,
    18965, 7661, 56434, 87365, 102082, 129553, 72627, 17832, 98128, 122976, 171141, 122904, 35876,
    7865, 69115, 92675, 41065, 15229, 139378, 145407, 197940, 47504, 8172, 27315, 35650, 73663,
    2318, 35694, 39874, 59680, 39905, 54142, 26133, 49774, 101512, 105427, 97916, 144447, 153788,
    1720, 32746, 61993, 210963, 98012, 215218, 136016, 110648, 166724, 175461, 77841, 169035,
    35840, 179368, 23667, 141973, 35917, 131662, 174654, 128117, 87440, 78424, 115685, 111818,
    36423, 67970, 9095, 73294, 112035, 1941, 32786, 99089, 85068, 111267, 71767, 41899, 67327,
    101847, 87673, 150844, 69280, 181727, 142032, 110794, 36284, 79584, 51524, 183512, 27507,
    47669, 106047, 96130, 59899, 40967, 35133, 30165, 150480, 7402, 90078, 149889, 26673, 63373,
    72852, 47423, 80013, 51686, 145028, 63481, 41758, 1910, 150750, 82529, 1926, 154700, 57151,
    20861, 155806, 141892, 122957, 134450, 41264, 126065, 35541, 165435, 109119, 90663, 18230,
    51467, 31108, 32960, 214709, 8730, 105749, 92739, 97848, 198021, 1506, 72480, 161848, 105680,
    68944, 114004, 144738, 73752, 54270, 55572, 30046, 22894, 20470, 109405, 216686, 195845,
    159082, 97077, 207915, 145696, 155957, 207652, 218275, 151020, 221925, 190938, 175766, 132065,
    186199, 170742, 60787, 191390, 189826, 126310, 116230, 174619, 207448, 178604, 19195, 64746,
    189952, 3676, 88183, 220749, 221940, 218499, 221952, 215317, 180441, 48328, 138197, 114970,
    182072, 172326, 16223, 138261, 106763, 10561, 57942, 155008, 16273, 144765, 166955, 36754,
    142438, 157767, 170609, 116688, 88514, 148516, 4008, 178749, 28175, 166985, 212960, 182175,
    193696, 148814, 85308, 205281, 176247, 74261, 128840, 216727, 213060, 104876, 28422, 206780,
    194614, 194644, 16368, 85354, 160401, 99994, 11372, 44126, 100095, 89013, 199344, 217328,
    129011, 207267, 188684, 152252, 190309, 215784, 77710, 12071, 5240, 81068, 204043, 194904,
    188545, 200793, 158495, 75463, 125554, 113165, 185682, 5351, 161452, 152428, 140933, 104419,
    200378, 80137, 216049, 216074, 217276, 12426, 111040, 84363, 154861, 38236, 89647, 143277,
    196305, 170924, 108122, 45255, 21459, 45299, 84587, 121303, 138990, 89659, 103130, 167763,
    67386, 162647, 29295, 168234, 76117, 76153, 117737, 78247, 16842, 45510, 208318, 70482,
    205464, 66950, 16871, 108457, 199538, 139121, 166345, 79948, 221807, 157371, 49118, 104540,
    180982, 122040, 70647]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (2, 1, -1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [23500, 18686, 19396, 55388, 60417, 18793, 121217, 30770, 33724, 97305, 97327, 33797, 59593,
    62848, 49471, 134839, 17967, 33837, 23523, 130782, 17721, 81673, 49292, 34118, 154596, 76653,
    39566, 17472, 68634, 17496, 17298, 101498, 25990, 34186, 78104, 180210, 120834, 144923, 19880,
    25509, 194039, 34204, 901, 6087, 187377, 120870, 144083, 71561, 5963, 183471, 80277, 61313,
    1023, 38893, 56041, 148996, 1595, 19638, 77932, 62035, 33293, 111516, 150055, 5836, 23588,
    134289, 147814, 23583, 19596, 155391, 67015, 101705, 67733, 15127, 7490, 36590, 169080, 72086,
    130929, 34389, 14372, 20510, 39965, 168833, 66007, 15030, 96818, 114830, 104813, 27024,
    171974, 87523, 9119, 77081, 20832, 155815, 3187, 112105, 2243, 32248, 90827, 14226, 34427,
    46474, 34507, 14953, 191927, 96888, 128269, 54852, 72440, 101758, 119657, 27011, 19100, 1557,
    72726, 167961, 7471, 53338, 15101, 150350, 66062, 122876, 127777, 72847, 115675, 130600,
    131830, 125990, 73244, 140758, 166751, 148693, 68903, 2618, 176847, 31099, 42139, 135169,
    148759, 159562, 77118, 142026, 80342, 14474, 41420, 120154, 22067, 86274, 30441, 27340,
    184643, 210237, 82747, 203005, 66635, 135379, 60635, 210525, 157659, 142228, 208320, 181420,
    180382, 151286, 83102, 83117, 3855, 203128, 205672, 196027, 186027, 174504, 210436, 209580,
    163932, 156789, 215082, 212099, 212120, 110277, 5417, 75772, 85471, 79799, 208971, 202629,
    210386, 157034, 218969, 221834, 52751, 126765, 25377, 173498, 60404, 183396]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [134140, 17084, 158133, 86530, 5548, 111238, 49370, 5561, 13718, 54647, 19616, 90121, 72173,
    7223, 153345, 19577, 33918, 195211, 71719, 47255, 39968, 181710, 85078, 19823, 76853, 67768,
    465, 49329, 101472, 92224, 144991, 40422, 47808, 119173, 66179, 82154, 159592, 112213, 135859,
    73299, 119860, 53357, 149915, 92905, 87129, 157546, 61587, 55153, 91810, 178613, 214481,
    192547, 123897, 216034, 115471, 45132, 45181, 220673, 199897]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [134831, 17084, 13553, 5509, 49173, 17129, 22291, 22417, 5561, 24293, 17453, 131035, 21611,
    20062, 56024, 19575, 46443, 39130, 195215, 39425, 68676, 90121, 14622, 97635, 50380, 14248,
    119554, 61404, 144991, 207590, 1825, 40225, 15629, 49855, 51853, 126110, 91810, 116321, 21136,
    45281, 108280]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [134140, 17084, 5509, 13553, 17129, 86530, 24293, 111238, 22417, 23979, 5548, 13718, 21611,
    54647, 56024, 90121, 97338, 19575, 39130, 195215, 68676, 14622, 207590, 124215, 85078, 50380,
    134785, 465, 49329, 119554, 71568, 61404, 144991, 101679, 128433, 119761, 119860, 2635,
    146085, 15835, 51853, 109165, 61587, 119275, 55153, 27767, 57815, 214481, 166903, 160483,
    45181, 220673, 45281]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [5509, 33672, 158133, 18815, 22417, 5561, 128, 80627, 131035, 17453, 80662, 111238, 33918, 700,
    13718, 24293, 136983, 19670, 19577, 46443, 187392, 137158, 71719, 102199, 87129, 19823, 97635,
    50370, 67768, 49329, 32697, 144991, 91657, 169020, 47808, 7044, 159592, 119860, 126015, 50630,
    98540, 128199, 110910, 116321, 172213, 57815, 214481, 166903, 37935, 123897, 216034, 85745,
    115471, 12353, 220673, 45281, 149223]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [134831, 153142, 60417, 49173, 22417, 5509, 17129, 13553, 59593, 22291, 38763, 52493, 150008,
    55688, 71898, 33724, 49292, 118839, 46243, 50833, 59545, 81673, 21611, 72011, 38849, 127885,
    25509, 144168, 110187, 110204, 46443, 62796, 39429, 33853, 34452, 144923, 24293, 17453, 81638,
    111474, 25633, 90121, 39130, 34507, 5963, 187391, 81830, 131035, 33839, 901, 97645, 33528,
    95455, 119554, 78104, 20062, 62936, 39466, 144930, 34290, 67015, 145436, 1235, 14275, 72086,
    130929, 34427, 14248, 145331, 14945, 17548, 34389, 55995, 2343, 14622, 135316, 51329, 7471,
    94793, 40711, 67930, 51853, 124790, 22871, 126110, 46302, 51010, 5828, 49667, 1033, 30812,
    1134, 62984, 55983, 15030, 111714, 35103, 207590, 53338, 200142, 112207, 8546, 9217, 51788,
    36573, 102291, 128492, 2842, 115888, 19575, 33293, 50380, 39068, 61251, 115557, 127805,
    162597, 86182, 87349, 98629, 57309, 96816, 40225, 15629, 72726, 105367, 17665, 111959, 20246,
    81742, 61483, 137606, 71614, 112011, 186688, 24609, 66311, 95748, 139407, 51377, 2635, 35484,
    163020, 163034, 131508, 109331, 73456, 131535, 42296, 145666, 203004, 82753, 190956, 67496,
    183876, 219019, 21136, 146519, 153433, 79063, 114414, 115351, 151452, 96010, 209294, 79635,
    203728, 138357, 127528, 83329, 126574, 167061, 86525, 93856, 33483, 160483, 107340, 142889,
    210436, 119133, 133450, 38211, 133750, 50199, 60349, 156920, 198431, 108280, 110569, 100841,
    52415, 78765]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [23500, 50301, 55388, 121217, 97327, 97305, 55656, 46390, 68634, 23523, 5926, 68676, 18815,
    134839, 144083, 1177, 61313, 1023, 150055, 195215, 76714, 128269, 1825, 5598, 80283, 14226,
    56024, 13976, 56041, 62901, 194039, 66007, 19100, 154256, 7814, 20601, 36123, 148759, 41420,
    116019, 177411, 181420, 215082, 121517]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [33688, 121231, 96617, 25471, 31565, 17506, 294, 23523, 144190, 111228, 180217, 55656, 996,
    72114, 94673, 134835, 14057, 46390, 5926, 24512, 119494, 39674, 5598, 13718, 96933, 13976,
    23596, 62901, 62952, 68676, 119546, 76714, 97969, 143728, 135711, 8023, 21942, 80283, 5813,
    14147, 18827, 66031, 51006, 61268, 103525, 66007, 60908, 119749, 103958, 77012, 154256,
    159495, 35520, 131937, 102539, 198195, 146327, 114391, 74227, 117321, 215074, 117638, 202904,
    52798]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [23500, 17084, 55388, 121231, 96617, 17741, 97305, 46390, 996, 55656, 23523, 134835, 195215,
    119494, 68676, 5598, 154596, 17506, 294, 144083, 61313, 150055, 6414, 119546, 1825, 80283,
    56024, 13978, 56041, 66031, 51006, 76714, 66007, 119749, 77012, 7814, 20601, 148759, 17918,
    22517, 177411, 137912, 181420, 117321, 215082, 221983, 202904, 202009, 52798]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [13611, 50301, 17291, 65903, 121217, 294, 144083, 31565, 17506, 135015, 80198, 46390, 5926, 450,
    134839, 55838, 68634, 119494, 39674, 13718, 21942, 164673, 23596, 95486, 126880, 167922, 1825,
    122876, 78392, 8742, 96617, 981, 13976, 66031, 90531, 66007, 62121, 17782, 135130, 114830,
    19100, 77012, 154256, 63227, 69133, 25342, 15840, 114976, 140855, 195272, 209580, 117638,
    152537, 179157]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [23500, 144125, 22417, 49175, 5509, 17084, 19392, 13553, 60431, 55388, 22291, 121217, 18793,
    33724, 17129, 5598, 97305, 134839, 23523, 49292, 59545, 154596, 144083, 130782, 76515, 110187,
    24293, 78104, 39425, 101496, 21611, 144923, 17472, 14248, 120834, 95240, 55656, 33839, 61313,
    55983, 187377, 195215, 76653, 39130, 150055, 56041, 105191, 90121, 6806, 14226, 76853, 62984,
    5963, 51006, 6992, 19880, 23979, 14622, 66007, 145436, 19575, 80283, 56024, 33293, 34452,
    50380, 62936, 119554, 97533, 76714, 67015, 34507, 145331, 5836, 34389, 68676, 78085, 143616,
    183471, 2343, 128269, 131153, 34917, 72726, 167961, 105367, 53338, 20601, 15127, 77412, 51853,
    126110, 20062, 901, 72086, 130929, 34427, 23588, 61404, 101679, 145789, 128433, 163048,
    145832, 119761, 40225, 114830, 104813, 15261, 125990, 72888, 186688, 24609, 9119, 2635, 8546,
    24642, 9217, 36123, 163020, 148759, 163034, 124783, 80342, 70997, 77481, 188170, 2271, 22067,
    8198, 22395, 188958, 142111, 60635, 177411, 177431, 91810, 178579, 181420, 107340, 215082,
    133450, 123897, 124921, 85745, 5417, 75772, 85471, 79799, 45281, 140646, 110569, 77762,
    220556, 221988, 78765, 38612]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [134140, 18686, 59593, 97327, 34118, 30792, 180210, 46474, 17496, 17298, 17967, 81673, 111508,
    161115, 47276, 97338, 25509, 49471, 62035, 1023, 38893, 134289, 30812, 62692, 20510, 15030,
    150472, 19100, 82172, 131830, 124791, 85078, 41420, 36590, 79580, 210525, 55153, 27767,
    199662]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [153142, 59593, 150008, 52493, 30792, 17506, 6414, 67635, 17741, 80626, 17940, 141652, 7471,
    17665, 72011, 294, 50833, 25509, 46443, 14275, 33528, 39068, 49667, 14945, 30812, 39466,
    119546, 150139, 111250, 150472, 15629, 72574, 7814, 41694, 59991, 148740, 2842, 22871, 115888,
    131535, 150719, 73620, 50630, 42296, 210524, 67496, 117321, 221983, 202009, 13427]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [134140, 18686, 150008, 97327, 34118, 30792, 180210, 294, 17298, 141652, 97338, 62035, 111508,
    67635, 46560, 94646, 39466, 119546, 72574, 47380, 80626, 17940, 72011, 61155, 1023, 33528,
    38893, 49667, 134289, 62692, 17741, 195803, 161115, 19801, 20510, 47276, 150472, 17665, 99022,
    15717, 41694, 24598, 68564, 124791, 41420, 79580, 150719, 27767, 197456, 221983, 45885,
    122618]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [134831, 18686, 150008, 59593, 52493, 97327, 34118, 180210, 17453, 17298, 17967, 81673, 131035,
    111508, 195803, 39466, 72011, 46443, 14275, 1023, 39068, 14945, 14372, 20510, 15030, 150472,
    1825, 15629, 19100, 2842, 22871, 115888, 41420, 142146, 210524]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [134831, 13611, 153142, 60417, 22417, 5561, 17129, 50301, 158133, 5509, 38763, 22291, 59593,
    17291, 134839, 65903, 25509, 13718, 80198, 128, 38849, 81673, 450, 77906, 127885, 24293,
    14210, 46443, 25633, 125640, 68634, 90121, 131035, 46407, 111474, 23583, 5963, 194039, 17453,
    33293, 33528, 97635, 39130, 59871, 13976, 5926, 1595, 6087, 55838, 30925, 1235, 164673, 34737,
    76736, 62984, 187377, 61092, 85856, 8979, 51329, 7471, 15101, 7490, 67930, 69133, 112207,
    78392, 131830, 15261, 22871, 14226, 1177, 50380, 14953, 19638, 66007, 167922, 1825, 119657,
    15629, 114830, 19100, 18987, 105367, 103796, 17665, 7814, 20601, 15127, 122876, 68903, 66311,
    2591, 87129, 109331, 40445, 162777, 137158, 47712, 63255, 2371, 15030, 162597, 35103, 161512,
    17782, 26340, 35142, 167961, 111959, 130600, 68001, 27151, 126015, 154571, 144815, 183477,
    9217, 85787, 159562, 131514, 73456, 41420, 9693, 174138, 116019, 66635, 67496, 183872, 204315,
    88175, 93410, 21136, 114976, 201050, 135434, 153433, 96010, 199967, 138357, 83329, 151718,
    195272, 4575, 10989, 213554, 95081, 107340, 221817, 210436, 189537, 209580, 114465, 138753,
    16587, 133448, 156920, 121481, 152541, 12709, 149223, 120690, 65550, 206452, 170472, 173391,
    194287]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [19396, 18707, 18686, 33672, 17967, 55416, 55388, 33724, 33750, 23716, 33797, 121217, 50357,
    17298, 34118, 80662, 50334, 19596, 32697, 49292, 154596, 22634, 19867, 120870, 118839, 25204,
    134784, 14372, 149160, 207590, 122226, 85935, 8742, 80277, 81639, 134289, 34186, 206241,
    67733, 111714, 114122, 127777, 15840, 142018, 164797, 169268, 204454, 136465, 215082, 216356,
    220967]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [49173, 33672, 13553, 71898, 144168, 121217, 46390, 81830, 29826, 981, 25656, 120870, 39466,
    119554, 51085, 78104, 33839, 135015, 34431, 55995, 144927, 125308, 94793, 51853, 49292,
    118839, 51010, 30812, 34389, 24268, 34290, 2343, 14622, 207590, 63227, 145436, 115888, 52493,
    20062, 81638, 14275, 55983, 62796, 39429, 177240, 62121, 40225, 20246, 71614, 186688, 24609,
    53486, 174879, 8546, 36573, 128492, 15840, 8742, 203004, 79063, 74096, 33483, 84381, 206016,
    220967]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [23500, 19396, 49173, 55388, 13553, 121217, 18815, 33716, 154596, 144923, 34118, 49292, 30812,
    95455, 23523, 14372, 39466, 119554, 120870, 185990, 145436, 78104, 901, 14248, 56041, 19596,
    39429, 14622, 207590, 73153, 51853, 126110, 52493, 80283, 14275, 34427, 61313, 34452, 111508,
    62936, 34389, 26025, 76714, 2343, 14566, 158496, 128269, 150472, 40225, 72726, 53338, 20246,
    36123, 115888, 54987, 164797, 203004, 215082, 108280, 77762]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [49173, 18707, 33672, 55408, 33774, 33750, 29700, 29826, 23716, 32491, 33797, 13823, 80662,
    21539, 19867, 120870, 49288, 19596, 135015, 34431, 981, 30812, 111786, 49667, 14372, 26025,
    174759, 72654, 85935, 8742, 14275, 97553, 111516, 59713, 206241, 14747, 114122, 179533,
    128492, 15840, 80342, 203004, 216468, 190063, 220096, 181178, 206016]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [52464, 5511, 17083, 17149, 50301, 158133, 17129, 54022, 31244, 30721, 49288, 29708, 32598,
    33406, 50334, 33837, 5709, 29772, 25521, 84990, 25509, 33935, 97635, 72104, 29932, 95486,
    81718, 70772, 20063, 19823, 56019, 49667, 34676, 34431, 97561, 54051, 67768, 33238, 96051,
    54561, 23812, 144927, 50391, 6111, 158017, 76593, 19044, 50962, 19880, 76670, 55794, 113742,
    518, 495, 110206, 24268, 130985, 155414, 450, 113784, 78170, 55834, 39199, 81223, 81660,
    124172, 60498, 150272, 135956, 72259, 14402, 18059, 25951, 55861, 61881, 19867, 14210, 34186,
    46528, 158148, 31814, 62574, 6946, 193423, 80662, 80188, 125462, 39416, 19672, 72248, 49407,
    111413, 81891, 6280, 104567, 60607, 162777, 128323, 181349, 21723, 110783, 47357, 101789,
    72654, 180253, 115675, 29949, 40402, 135218, 2352, 121260, 161514, 26559, 76908, 199066,
    104772, 35142, 131400, 114830, 26225, 66256, 32072, 77012, 7059, 15660, 153946, 15154, 66157,
    55537, 192180, 40112, 166524, 80764, 131360, 1825, 32893, 110648, 1864, 153274, 121854, 18987,
    27078, 49604, 25342, 137494, 85140, 155806, 158219, 99080, 73439, 98292, 73033, 18247, 93122,
    93148, 63750, 92797, 197131, 56394, 150422, 51569, 51593, 40149, 92454, 134420, 215218,
    193398, 53147, 26340, 175460, 34926, 77298, 111786, 15741, 111978, 131697, 140758, 95763,
    150591, 145403, 95732, 119851, 66311, 9192, 8563, 131443, 27230, 144502, 98284, 150875, 92937,
    71026, 98315, 41441, 47114, 155058, 64315, 8866, 87075, 77139, 55050, 27507, 176871, 77489,
    2992, 82127, 3015, 111959, 77959, 179533, 141969, 82379, 82087, 115925, 168544, 63450, 181361,
    57084, 145448, 95779, 36018, 54774, 173576, 85779, 47508, 2818, 86776, 32960, 127839, 85898,
    8779, 102362, 15871, 26906, 87823, 131647, 104725, 47142, 110520, 47665, 24055, 77533, 63411,
    1979, 184883, 114229, 98338, 98945, 68140, 36235, 103907, 115840, 30446, 50630, 109405,
    177312, 209515, 150961, 142111, 163177, 208296, 146129, 192291, 204176, 27590, 82804, 214283,
    60635, 132069, 57639, 220985, 202500, 60787, 121436, 175806, 64570, 116158, 216887, 174953,
    132135, 99233, 132184, 146327, 191992, 188998, 151138, 33549, 52032, 134884, 216468, 3540,
    31168, 27854, 136061, 187622, 93410, 221952, 185032, 21883, 126401, 159945, 194444, 166829,
    185060, 215254, 167736, 43011, 130636, 183962, 48264, 55194, 53809, 156164, 64926, 132447,
    138197, 28055, 119358, 154764, 127558, 78547, 166211, 90299, 205281, 142569, 33079, 28370,
    88717, 198319, 138482, 88800, 93943, 163734, 178885, 148390, 177176, 48560, 220048, 4656,
    211306, 77634, 160401, 185423, 156504, 95070, 158885, 117180, 161363, 37291, 219262, 190983,
    142893, 207267, 167357, 118495, 122106, 37503, 146971, 142966, 141131, 177086, 147018, 157931,
    205855, 174040, 92024, 184566, 30991, 173695, 216270, 89170, 32345, 11935, 149779, 190239,
    190925, 16502, 100283, 197550, 143109, 177853, 215718, 138753, 160683, 174257, 147214, 165085,
    133512, 111030, 130119, 147342, 208855, 147349, 44837, 173003, 109907, 177899, 170204, 170252,
    84198, 29132, 12586, 183052, 202695, 181178, 38321, 67526, 196996, 180873, 193925, 59158,
    192876, 85492, 185759, 84587, 121301, 211853, 21473, 196360, 216356, 38405, 157088, 84673,
    220709, 118705, 196750, 208318, 205466, 171458, 25079, 195578, 161067, 117796, 29505, 134014,
    84766, 208669, 117883, 13278, 49062, 214853, 222000, 198687, 196437, 52446, 17013, 153026,
    199698, 38666, 188094]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat := [13502]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [134831, 21529, 18707, 38717, 33672, 21955, 17117, 13611, 13544, 19369, 59544, 17351, 128,
    76417, 136064, 33716, 55689, 65879, 32491, 92, 19577, 81620, 19491, 5605, 31522, 71985, 22307,
    17254, 164, 46129, 33900, 39073, 60863, 71970, 72190, 33918, 54586, 67919, 19616, 72205, 5666,
    150066, 145749, 130839, 134303, 81813, 81639, 136004, 154951, 85647, 20481, 94673, 177219,
    14226, 47682, 34084, 24277, 17607, 118985, 103706, 39735, 6544, 168388, 97327, 153199, 1231,
    62630, 76736, 38964, 18000, 103642, 166506, 161788, 130848, 30142, 178432, 102082, 61430,
    148664, 148693, 69157, 25346, 90215, 70898, 34695, 144193, 94837, 122860, 204222, 7305, 2447,
    171962, 137284, 136161, 22356, 51333, 51353, 73187, 77073, 131736, 69048, 41975, 18284, 61814,
    39618, 67814, 137158, 155471, 119601, 8979, 22906, 8276, 114102, 17801, 196648, 125023,
    119643, 215541, 72763, 114749, 76816, 109244, 87540, 3045, 20796, 158742, 183479, 186677,
    9288, 149592, 111592, 150697, 64348, 163280, 128199, 64610, 99417, 106477, 134578, 126438,
    138382, 199752, 36974, 146771, 107056, 116930, 123497, 95081, 196978, 182332, 83829, 134669,
    172900, 29074, 12294, 156891, 59063, 89647, 59107, 200900, 188044, 66932, 212872, 222026,
    182873, 101036]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [60431, 19396, 18686, 30713, 5561, 50867, 154596, 86121, 65901, 22724, 29824, 22020, 49278,
    62039, 31336, 14127, 85824, 13718, 229, 14511, 19824, 197, 29786, 46385, 61297, 111468,
    127761, 6628, 141056, 153743, 1595, 90044, 101241, 70853, 191927, 135246, 22059, 111943,
    166535, 85127, 115983, 53587, 14896, 181669, 176204, 190123, 204412, 177738, 109806, 96523]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [60431, 31496, 13553, 25144, 78266, 31590, 5561, 30705, 134839, 80540, 187377, 51151, 14385,
    153142, 76461, 29786, 17453, 22020, 49278, 81192, 30895, 22682, 14128, 79175, 111468, 62678,
    90911, 26635, 18230, 23738, 24293, 167922, 40976, 72600, 26451, 15705, 41063, 35380, 186478,
    199202, 176204, 132840, 204412, 21362, 133450, 89422, 59008]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [60431, 13553, 19396, 18686, 78266, 30713, 5561, 23738, 29826, 14127, 187377, 51151, 85824,
    13718, 134839, 17453, 49278, 14511, 62678, 29786, 61297, 79175, 22059, 35839, 87684, 229,
    90044, 90911, 7590, 166535, 26635, 72600, 148018, 125321, 41063, 20301, 68944, 18230, 186478,
    99444, 199202, 176204, 190123, 204412, 102860, 133448, 96523]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [31496, 25144, 46042, 13553, 18686, 130726, 78266, 31590, 19614, 154596, 187377, 30713, 65901,
    17453, 53096, 31654, 101241, 29786, 22020, 31336, 80540, 90911, 76461, 229, 61297, 81184,
    14128, 14511, 111468, 171078, 30895, 32756, 72600, 140357, 47911, 47560, 14898, 210252,
    199202, 176204, 132840, 89422, 59008]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [134831, 33672, 25144, 13553, 31496, 153142, 13611, 17172, 13844, 50349, 5624, 19538, 17351,
    136064, 55689, 76417, 21942, 31590, 76461, 59593, 55669, 29722, 22307, 32513, 19491, 31742,
    17702, 17453, 60702, 24162, 33688, 78896, 134995, 46390, 17360, 153185, 110453, 25471, 19577,
    30125, 60863, 97589, 51151, 30895, 187377, 14446, 140060, 14128, 79175, 46741, 6877, 130714,
    155433, 13654, 31905, 34773, 136004, 31654, 17607, 46584, 68634, 78266, 61322, 80540, 145772,
    24293, 113763, 159272, 46129, 67919, 940, 6822, 23543, 134784, 130927, 110764, 39103, 62630,
    76832, 21977, 66087, 119476, 90911, 19708, 204222, 61408, 26314, 40976, 47331, 15629, 77240,
    166534, 31764, 165434, 118116, 23738, 90057, 34695, 981, 55442, 24512, 94673, 6971, 66007,
    77189, 87365, 26566, 2447, 34856, 26593, 196648, 119647, 150524, 22356, 72763, 137599, 41063,
    139378, 114866, 93084, 134450, 30051, 51442, 56503, 18284, 64203, 166670, 128185, 63767,
    39735, 39522, 14974, 7543, 56991, 171956, 79269, 61438, 177282, 90497, 55562, 81938, 26451,
    66203, 8420, 115685, 3053, 143755, 82281, 96566, 36573, 101849, 150844, 188305, 87030, 153309,
    8805, 166593, 188218, 69506, 178604, 178651, 158810, 18407, 172213, 198925, 215313, 199202,
    146471, 88594, 127154, 143901, 222042, 192330, 132840, 184534, 139540, 130653, 83795, 182332,
    188674, 107432, 183025, 222063, 83974, 120520, 214337, 118528, 133450, 188560, 172900, 12450,
    147548, 200900, 212847, 66932, 208213]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [21955, 38717, 18707, 19369, 13544, 31522, 128, 19614, 134835, 92, 65879, 33918, 71985, 33900,
    31358, 32491, 130839, 164, 49278, 38964, 161561, 149515, 22682, 70930, 30134, 40088, 51353,
    119904, 140357, 115879, 149592, 27262, 210636, 186578, 116930, 95081, 216945, 215916]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 134219, 82, 121758, 267, 66031, 34389, 207636, 76736, 33918, 22149, 97463, 96711, 69214,
    115879, 126170, 17399, 817, 150060, 22682, 70930, 150434, 54852, 1521, 20246, 140357, 162611,
    41225, 64085, 71408, 8077, 149592, 97811, 111869, 184488, 138115, 205725, 186578, 182192,
    193245, 74260, 168691, 133235, 143050, 220380, 187022, 180707, 109878, 18512]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [21955, 8, 128, 114672, 134835, 134219, 71985, 50833, 49370, 164, 34389, 97463, 126170, 46443,
    33293, 17399, 33528, 66031, 55976, 22682, 49780, 59738, 145296, 145658, 73022, 149592, 114254,
    131596, 111869, 205725, 186578, 142517, 155296, 95081, 168691, 18512]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8, 71985, 19614, 121758, 267, 25449, 33900, 49370, 147803, 96711, 40807, 164, 55976, 1049,
    147991, 131596, 1231, 817, 19962, 149515, 70930, 54705, 49780, 20246, 119904, 140357, 162611,
    27189, 41225, 8077, 47560, 103548, 149592, 111868, 210636, 198260, 138115, 95081, 149990,
    190863, 143050, 120534, 117474]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [60431, 13553, 33672, 13544, 5561, 19369, 21955, 153142, 13611, 13718, 29826, 128, 13844,
    114672, 164, 24162, 65879, 22307, 32513, 71985, 33900, 134839, 32491, 153185, 49278, 13654,
    66087, 1200, 30895, 135015, 67919, 81192, 14275, 134303, 55976, 51151, 130839, 6822, 148996,
    79175, 54586, 167708, 120923, 150255, 14128, 155391, 19771, 14385, 17453, 21977, 49370, 6877,
    24293, 56067, 90121, 90044, 26635, 23738, 1231, 187377, 76885, 68654, 72382, 90911, 167961,
    981, 134858, 134784, 34737, 148341, 90470, 62678, 68634, 2371, 66007, 7590, 72600, 31764,
    103796, 159562, 47707, 145772, 34060, 17607, 22682, 79305, 167922, 47331, 104812, 105367,
    15101, 148664, 122876, 18230, 87684, 25346, 64203, 111592, 76736, 61092, 136094, 94687, 57309,
    61438, 179368, 15705, 41063, 150844, 8742, 27262, 153615, 112120, 110786, 168561, 130898,
    130927, 124715, 137158, 140737, 61408, 20004, 119647, 150374, 51353, 130600, 80013, 66203,
    3053, 73698, 24481, 68944, 140117, 144815, 118116, 137328, 8805, 47971, 157566, 112092,
    131596, 48076, 169100, 98540, 71065, 169283, 186478, 93374, 21136, 207458, 115256, 106501,
    186578, 57813, 207994, 205612, 218520, 62284, 176200, 182123, 116688, 107056, 102860, 169736,
    74687, 4701, 213360, 44163, 95081, 129011, 44307, 83829, 121090, 179795, 37589, 37614, 134669,
    133448, 75992, 21459, 162403, 29305, 65550, 108389, 70482, 191670, 206957, 45855]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [38717, 18707, 55406, 25471, 59544, 55689, 5628, 118839, 78266, 61105, 19577, 59593, 134158,
    5605, 34695, 29786, 34084, 14437, 46129, 14226, 76853, 47682, 136004, 85824, 31291, 130999,
    166535, 81673, 81813, 32697, 32639, 108857, 22059, 204222, 22356, 65903, 71970, 81639, 76832,
    14511, 95247, 465, 31358, 140714, 8979, 76816, 18284, 142032, 168996, 60863, 134281, 59871,
    18000, 51112, 120850, 39735, 97861, 30142, 135764, 14652, 40615, 196648, 72763, 169035,
    114749, 125321, 20301, 168388, 164893, 149592, 14896, 97809, 68124, 15466, 9615, 32248, 99444,
    106477, 134578, 139540, 190123, 58376, 129094, 96523, 172900, 59107, 171445, 66932, 157183,
    66968, 209473, 62491]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [134831, 17172, 31496, 76417, 55406, 46390, 19538, 31590, 46222, 5624, 76461, 110453, 25471,
    29722, 17702, 19577, 17360, 59593, 17399, 39429, 55669, 19491, 81673, 34773, 33688, 134995,
    23543, 136004, 166534, 34695, 127805, 204222, 22356, 8420, 56503, 128185, 63767, 52493, 76832,
    24520, 80540, 39735, 19708, 92469, 54825, 79269, 150524, 113966, 82064, 139378, 35484, 36573,
    30051, 87030, 149592, 97809, 111869, 210984, 211794, 199202, 88692, 132840, 139540, 130653,
    175263, 192940, 66932, 66968]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [134831, 17192, 17172, 18707, 55406, 5628, 17702, 29722, 59593, 101531, 21942, 46129, 134995,
    80198, 17399, 34773, 119592, 81639, 33293, 23543, 22047, 5963, 25633, 31358, 26025, 70799,
    81673, 34720, 30812, 169035, 63227, 159610, 30051, 136955, 65903, 47682, 23583, 18000, 150212,
    92469, 22059, 8979, 162597, 35103, 1521, 70946, 3075, 106015, 105749, 63767, 207652, 185176,
    190123, 191174, 217328, 44295, 96523, 175249, 45255, 171445, 215410, 66968]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [134831, 17172, 38717, 18707, 76417, 31496, 46390, 55689, 19538, 31590, 5628, 21942, 76461,
    46222, 29722, 110453, 19577, 19491, 55669, 136004, 34084, 60863, 14226, 80540, 31358, 166534,
    25471, 46129, 34695, 81639, 62630, 76832, 23543, 188756, 19708, 204222, 150524, 22356, 56503,
    18284, 128185, 63767, 47682, 18000, 103706, 122781, 97861, 30134, 79269, 40615, 196648, 73187,
    35380, 168388, 30051, 87030, 149592, 211794, 199202, 132840, 116930, 139540, 130653, 21362,
    172900, 156891, 120675, 66932]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [134831, 18707, 38717, 30705, 21955, 25144, 31496, 19369, 19520, 55669, 50867, 136064, 76417,
    5624, 19614, 31590, 55689, 25471, 121758, 71985, 29722, 19577, 32513, 55774, 19491, 33900,
    84960, 164, 33918, 81620, 78266, 19538, 31522, 5605, 23739, 17453, 46129, 153199, 17989,
    187377, 130714, 46584, 51151, 97589, 6877, 90057, 67919, 31654, 90911, 53096, 80540, 136004,
    111468, 31358, 159272, 76461, 86530, 1231, 81813, 81192, 14128, 55442, 76885, 135070, 24277,
    24293, 161561, 81639, 76832, 34612, 49780, 72600, 13654, 22020, 34695, 1177, 940, 39073,
    30895, 39270, 103706, 147803, 130848, 39735, 149515, 56991, 46811, 26593, 47331, 32190,
    192417, 61814, 62630, 62943, 118985, 94673, 119476, 594, 19708, 14974, 70930, 7543, 155471,
    30134, 122860, 61408, 2447, 34856, 171956, 97001, 72763, 103796, 51353, 73187, 161175, 35380,
    127728, 3053, 52565, 2674, 94868, 99061, 154411, 47560, 18284, 817, 72205, 150066, 46741,
    49442, 26245, 164821, 8249, 204208, 9481, 40088, 35102, 7305, 147991, 61438, 56450, 76937,
    90497, 196648, 55562, 20206, 22356, 7865, 85914, 122926, 51686, 105881, 96356, 140357, 63536,
    63621, 165434, 47911, 150844, 47551, 149592, 137328, 8805, 157566, 128185, 166593, 188956,
    64348, 194366, 82861, 128199, 218818, 191381, 159905, 211026, 186478, 178651, 158810, 210636,
    211794, 199202, 130452, 198260, 176204, 176994, 116930, 132906, 130653, 115119, 155137, 83795,
    182332, 188674, 21362, 206807, 183029, 190847, 204011, 179827, 107459, 134669, 172900, 89422,
    59008, 156891, 123943, 216945, 147548, 84491, 200902, 59241, 66932, 182873]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [54008, 13611, 21529, 50357, 92, 59544, 17117, 46046, 128, 17291, 13544, 25449, 154596, 130839,
    31336, 171078, 136161, 168388, 90215, 32491, 17351, 76547, 14226, 134303, 8979, 102082,
    119599, 68951, 103548, 12445, 222026]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [33672, 92, 13553, 153142, 61030, 63005, 25449, 39327, 65879, 32491, 14446, 110453, 17351, 6822,
    30125, 62678, 19962, 13695, 46390, 31337, 17607, 87365, 76724, 31764, 20246, 114866, 92914,
    78896, 21942, 39103, 21977, 124716, 95685, 119643, 17823, 41063, 154701, 103548, 87030,
    153309, 87993, 146471, 88594, 95081, 133450, 59042, 215916, 178287]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [13611, 33672, 13544, 17117, 92, 59544, 13553, 153142, 128, 39327, 110453, 118839, 65879, 85647,
    14446, 32491, 17351, 134303, 62678, 46390, 130839, 31337, 17607, 136161, 114866, 90215, 97327,
    78896, 14226, 76736, 79175, 130927, 87365, 102082, 119643, 41063, 110840, 168388, 103548,
    87030, 27262, 88594, 95081, 133450, 59042, 178287, 52757, 222026]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [54008, 13611, 153142, 50357, 46046, 51, 59544, 38738, 17117, 118839, 110453, 370, 14446, 13544,
    25449, 46390, 31337, 32805, 171078, 191927, 78896, 14938, 39103, 134303, 124716, 95685, 20246,
    15221, 110840, 103548, 87030, 90215, 137379, 16091, 59042, 201779, 178287]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,7,7) (0,1,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,5,5) (0,1,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,7,5) (0,1,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,5,7) (0,1,1) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,3,3) (0,1,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,3,3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,1,1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,3,1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,1,3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,1,1) (0,1,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,7,3) (0,1,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,5,1) (0,1,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,7,1) (0,1,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,5,3) (0,1,1) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,3,1) (0,1,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,3,7) (0,1,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,1,5) (0,1,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,3,5) (0,1,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,1,7) (0,1,1) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,1,3) (0,1,1) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (3,0,1) (2,1,1) (0,1,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-1,-1) (0,1,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-3,-3) (0,1,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-1,-3) (0,1,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-3,-1) (0,1,1) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,-1,-1) (0,1,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-5,-5) (0,1,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-7,-7) (0,1,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-5,-7) (0,1,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-7,-5) (0,1,1) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,-3,-3) (0,1,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-1,-5) (0,1,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-3,-7) (0,1,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-1,-7) (0,1,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-3,-5) (0,1,1) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,-1,-3) (0,1,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-5,-1) (0,1,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-7,-3) (0,1,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-5,-3) (0,1,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-7,-1) (0,1,1) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,-3,-1) (0,1,1) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (3,0,1) (2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,7,-1) (0,1,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,5,-3) (0,1,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,7,-3) (0,1,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,5,-1) (0,1,1) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,3,-1) (0,1,1) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,3,-5) (0,1,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,1,-7) (0,1,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,3,-7) (0,1,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,1,-5) (0,1,1) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,1,-3) (0,1,1) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,7,-5) (0,1,1) R06.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,5,-7) (0,1,1) R06.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,7,-7) (0,1,1) R06.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,5,-5) (0,1,1) R06.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,3,-3) (0,1,1) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,3,-1) (0,1,1) R06.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,1,-3) (0,1,1) R06.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,3,-3) (0,1,1) R06.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,1,-1) (0,1,1) R06.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,1,-1) (0,1,1) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (3,0,1) (2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-1,7) (0,1,1) R06.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-3,5) (0,1,1) R06.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-1,5) (0,1,1) R06.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-3,7) (0,1,1) R06.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,-1,3) (0,1,1) R06.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-5,3) (0,1,1) R06.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-7,1) (0,1,1) R06.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-5,1) (0,1,1) R06.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-7,3) (0,1,1) R06.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,-3,1) (0,1,1) R06.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-1,3) (0,1,1) R06.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-3,1) (0,1,1) R06.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-1,1) (0,1,1) R06.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-3,3) (0,1,1) R06.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,-1,1) (0,1,1) R06.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-5,7) (0,1,1) R06.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-7,5) (0,1,1) R06.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-5,5) (0,1,1) R06.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (3,0,1) (8,-7,7) (0,1,1) R06.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (3,0,1) (4,-3,3) (0,1,1) R06.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (3,0,1) (2,-1,1) (0,1,1) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (3,0,1) (1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo1.R06.PosX
