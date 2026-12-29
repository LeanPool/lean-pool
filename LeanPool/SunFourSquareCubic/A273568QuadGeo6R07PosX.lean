/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R07Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R07.PosX
/-- Packed bitset 0 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask0 : Nat := sunMask% [
  "a08f4f25c44fa08f4f208f5f64f5ef30fc4ffffffff28f4ff3975f33955f31fd5f33bffffff77ff19f5faa",
  "9ecf66f67f208c4fffffff2ff44faf8fcg121/0c04ff0c242f84052f040cff5535bf340c2ffffffff42f2f",
  "f63f2f9d9dbf9cfcaff51d3g15/1d3f0cf62f14042g13/af8caf0006ff44464fffffff11571fffffff1007",
  "fffffffff00f0ffa9e8f75575f10ff0f119f1ff6667fffffff0a1e0f0ff60f00060g13/8f8fff0c048f27f",
  "6af8c8ccf0404df4424ff16058ffffffff62fbff6948f95159f14ff8f151d9ff667fff7f59f1f9d9f26ffa",
  "f04048fffffffaea6af8f8c8ff80e0ffc060ff8260ff8061ff826aff8f6fffffffff91f0fff160fff571ff",
  "9ff1ff99f1ffe666ffff75ffa1eaffcfe0ffa4f0ffffffffefe2fff9f8ff2262ff627fff3373ff2263ff62",
  "6aff336bffffffffaafaff2372ff3373ff2fe2g14/7777fff3f3ff6f6aff6666g10/76fffaeaffffffffeb",
  "effa3f6ff2226ff6676ff3226fffffffffaaffff236ff777fff32feff333ffff666fff337ff3b3ffff6f6f",
  "f2366ffffffff6ee6ffbfaeff22262ff7260fa2240f66645f622fff322c2ffffffff2ff0fffffff3b353f3",
  "2fcff3f3d1ff6f66ffbbd9fbfbc8fffffff22640fffffff2aa5ffafacffffffff840e4f880c4f003d5f622",
  "eef1f1d5fffffffff0f4ff21c4f511ddf98fccf111d5ff6fe6ff11d5f0a1c4f8cfecg13/288ccfafaeeff8",
  "fc8f8cccaf89cc8f99fdffe8edaffaeeaffffffff9dfbffadcfff9dd9f98fd8f99dd9ffffffffddddf8adf",
  "8fccff8f88cc8fffffffa8ce8fafcc8f11151f04f40fa3362f04141fe034ag14/45f4ff2340f311f9g14/6",
  "7e6ff5371f8a1c8f15f73f00140fffffff6cd44fffffff08f60f0cff0fcdf44f1cf43fc8fcaf98f40fffff",
  "fff8ff0fffffff19f59f5cfc4f19ff1ffef66ff9f51ffafe0f1cff0fccfccfffffff28f40fcffccf041f0f",
  "041f0fa23f2f053f1fffffff101f0ffffffff89f8ff21f0ff19f1f11ff2f159f5g13/0a3f0f0fff0f001f4",
  "fffffff289f0f8f9f8ff8060f1c060f98f62f1c063f5a2ebf58060ffffffffa0f0ffa560f191f1f18fe2f7",
  "d1f1ffeee6fffffff1b1f1f1cf60f5a060fffffff38862fdfcfcf80f40ff4f40fc0f40f00f41fffffff52f",
  "50ffffffff1ff0ff6f40f11f51f10fc0f11fd1ffff67ff1f51f0bfc1f06ff8g13/28f40f8ffc8f0804ff8c",
  "05ff8804ff0804ff6f34ff3a2efffffffffc0fffffffff191fff18fcff19fdfffe66fffb37fffa1cff0cf6",
  "ff080fffffffff2f84ff8fccffdffdffbfbfff9f9fbf999d9fd9bfbf99bf9ffffffffddfdffb9f9f999d9f",
  "dbff9f9d9d9ffffffff99d9f9f9d9f9dff9f999d9ffffffffdddffdfdddfc4c64f44e44fc4c54f45f45fff",
  "ffffd4c44ffffffffccf5ff6df6fffffff54fc5f77ff7ff6e66ff5d5ff5fdd5f44f64f66e6ffffffff6fc4",
  "ffcfcccf8a9c8fffffffaeaeaf889c9fcfacaf9c9cfffffffff88f9ffa9fcf999f9f98fc8ffddfdffffeef",
  "f99d9f8a9c9f9cfe8fca8f8fffffffa89c8f8f8c8f0005ff04048fa2348f11159f4024af30048ffffffff0",
  "0f9fffffff111f9f10fc8ffffffff666efffffff0a1c8f44f68f4444ffffffff6dc4cf8f8c8f10044f0405",
  "4f80044f0004df4064g15/20f4ff214ff11555fffffff11fd5ff6666ff3355fffffff15f75f00044ffffff",
  "ff995df8faccf00040f04040f91151f10061ff024ef104f0ffffffff00f0ffa158ff1151f10fc0ff3ff3ff",
  "6666ff11f1ffffffff6f70f311d5g13/8ffcfff0fc0f44ff4f80fcff91fd1fc6fcef76feeffffffff0ff2f",
  "f2fc0f11fd1f14fc0f11fd1ff6fe6ff1ff1f1bfdff84ff0f80fc0fffffffa8fc8f8ffc8fffffff26362f80",
  "940f02161ff475af11153ffffffff45f4ff2f41f55555f10ffff511dfffffffff1159ffa1e2f04f62ff034",
  "0fffffff2c9c4fdf9f8ff006fffc060ff0040ff0141ff026aff8040ffffffff00f0ffa150ff5555ff2fc0f",
  "f33f3ff6f66ffd15fffe5c4ff4f60fff042ffffffffaf62fff8cff37af2f66262fffffff2a273f6f66eff2",
  "273ffffffff62f2ff2f62f3337bfbafeaf373f3ff6666ff73fff2a3e2f66f6af333fffffffff2aa62fafae",
  "ff44f54ff4ff0f99551f004f1f4464eg15/4f0fff548f1f557ff0fc0f777f7fff666ff3551f0a5c0f04f6f",
  "f00440fffffff28cf1f8fcc8f04240f04042faf0f0f00f61f6626af10041ffffffff00f0fff362f33373f1",
  "0ff0ffffffff6666ff3373fff1c8f05f60g13/28849ffffc8ff0052ffeaeefff040ff0061ff024fff89c8g",
  "14/2142ffffffff0ff0ffffd1ff6666ff11f1fff5f5ff5f71ff0040ffffffff8840fff8c8f"]

/-- Packed bitset 1 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask1 : Nat := sunMask% [
  "208f4f24844fa08f4f208f5f60f4ef30f44ffffffff08f4ff3955f31955f31fd5f33bf7ffff77ff19f5faa",
  "9ccf26f67f20844fffffff2ff44faf8fcg121/0404ff04042f84042f0404ff5535bf14042ffffffff40f2f",
  "f63f2f9d9dbf9cfcaff51d3g15/1d3f04f62f04042g13/8f8caf0006ff44464fffffff11171fffffff1006",
  "fffffffff00f0ffa9e8f55575f10ff0f111f1ff6667fffffff0a1e0f0ff60f00060g13/8f8fff04048f26f",
  "6af8c8c8f04049f4424ff14048ffffffff62fbff6148f15159f14ff8f151d9ff667fff5f59f1f1d9f26ffa",
  "f04048fffffff2ea6af8f8c8ff8060ffc060ff8060ff8061ff826aff8f6fffffffff80f0fff160fff171ff",
  "9ff1ff91f1ffe666ffdf75ffa1e0ffcf60ff80f0ffffffffaf62fff8f8ff2262ff626fff3373ff2263ff22",
  "6aff2263ffffffff22f2ff2362ff3373ff2fe2g14/7777fff3f3ff6f62ff6666fffffffffe76fffaeaffff",
  "ffffeaeffa2f6ff2226ff6666ff3226fffffffffaaffff236ff777fff32feff333ffff666fff337ff3b3ff",
  "ff6f6ff2226ffffffff6ee6ffafaeff22262ff6240fa2240f66645f622fff32240ffffffff2ff0fffffff3",
  "3351f32fcff3f3d1ff6f66ffbbd9fafbc8fffffff22240fffffff2aa5ffafacffffffff040c4f800c4f000",
  "c5f622eef1f1d5fffffffff0f4ff21c4f111d5f98fccf111d5ff6fe6ff11d5f0a1c4f8cfecg13/288c4faf",
  "aeeff8fc8f8ccc8f88cc8f99ddffc8ecaffaeeaffffffff9df9ffadcfff9dd9f98fd8f99dd9ffffffffddd",
  "df8adf8f8cff8f88cc8fffffffa8cc8f8fcc8f11151f04f40fa2362f00141f4034ag14/45f4ff2140f111f",
  "1g14/6766ff1151f0a1c0f15f71f00140fffffff6cd44fffffff08f40f0cff0fccf44f08f41fc8fcaf18f4",
  "0ffffffff8ff0fffffff19f51f5cfc4f19fd1ffef66ff9f51ffafc0f0cff0fccfccfffffff28f40fcffccf",
  "001f0f041f0fa23f2f001f1fffffff101f0ffffffff89f8ff21f0ff11f1f10ff0f111f1g13/0a1f0f0fff0",
  "f001f0fffffff289f0f8f9f8ff8060f1c060f98f60f18061f5826bf18060ffffffff80f0ffa160f191f1f1",
  "8fe0f191f1ffe666fffffff1b1f1f1cf60f18060fffffff38860fdfcfcf00f40ff4f40f80f40f00f41ffff",
  "fff10f40ffffffff0ff0ff2f40f11f51f10fc0f11fd1ffff67ff1f51f0afc1f04ff0g13/28f40f8ffc8f08",
  "04ff0c04ff8804ff0804ff4f24ff3a26fffffffff80fffffffff191fff18fcff19fdfffe66fffb37fffa1c",
  "ff0cf6ff080fffffffff2f84ff8f8cffdffdffbfbfff9f9d9f999d9fd9bdbf999d9ffffffffddfdffb9f9f",
  "999d9f99ff9f999d9ffffffff99d9f9b9d9f9dff9f999d9ffffffffdddffdfdddf44c44f44c44fc4c44f44",
  "f45fffffff54c44ffffffff4cf5ff6df4fffffff54fc5f77ff7ff6e66ff5d5ff5fdd5f44f64f66e6ffffff",
  "ff6fc4ffcfcccf888c8fffffffaaaeaf888c9fcfacaf988cfffffffff88f9ffa9f8f999d9f98fc8ffddfdf",
  "fffeeff99d9f8a9c9f8cfe8f888f8fffffffa88c8f8f8c8f0004ff04048f80048f11159f4024af10048fff",
  "fffff00f9fffffff111f9f10fc8ffffffff666efffffff0a1c8f04f68f4444ffffffff6cc4cf8f8c8f0004",
  "4f04044f80044f00045f4024g15/00f4ff214ff11155fffffff11fd5ff6666ff1155fffffff15f75f00044",
  "ffffffff9955f8f8ccf00040f04040f91151f00041ff024af100f0ffffffff00f0ff2150ff1151f10fc0ff",
  "3ff3ff6666ff11f1ffffffff4f70f11151g13/8ffcfff0fc0f44ff4f80fcff11fd1f44fcef76fe6fffffff",
  "f0ff0ff2fc0f11fd1f10fc0f11fd1ff6fe6ff1ff1f1bfdff04ff0f00fc0fffffffa8fc8f8ffc8fffffff26",
  "362f80140f00141ff034af11151ffffffff45f4ff2f41f55555f10ffff111dfffffffff1151ffa1c0f04f6",
  "0ff0140fffffff28940f8f9f8ff004fff4040ff0040ff0041ff024aff0040ffffffff00f0ff2150ff5555f",
  "f0fc0ff33f3ff6f66ff115fffe5c4ff4f60fff040ffffffffaf62fff8cff222f2f26262fffffff22263f6f",
  "66eff2263ffffffff22f2ff2f62f33373fbafeaf333f3ff6666ff33f3f2a3e2f26f62f333fffffffff2aa6",
  "2fafaeff44f44ff4ff0f91551f004f1f4464eg15/4f0fff540f1f551ff0fc0f777f7fff666ff1551f0a5c0",
  "f04f6ff00440fffffff28cf1f8fcc8f00040f04040f8f0f0f00f41f6226af10041ffffffff00f0fff362f3",
  "3373f10ff0ffffffff6666ff3373fff1c0f04f60g13/28841ffffc8ff0040ffeaeafff040ff0041ff024ff",
  "f88c8g14/2140ffffffff0ff0ffffd1ff6666ff11f1fff5d5ff5f71ff0040ffffffff8840fff8c8f"]

/-- Packed bitset 2 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask2 : Nat := sunMask% [
  "ffffffffdddfffffffffdg13/dg29/7fffbfffffff7ffdff7fff9g10/d9dg11/ddfffffdg122/d3dffffaf",
  "efffffffffefffff3fbffd2fag15/3f3g15/bdbg20/cfe6ffefcag15/edafbdbfffffeg22/d8g27/7fffff",
  "bd9fffffeg39/bf8fffdf1fffafffafffffffcfcfffffffff3f0g17/beafffffffbfffaf9d9d9g10/dbfff",
  "ffff6fffef8f8cg16/8d8g11/9g17/bffdg20/1g11/3g63/ag11/effffeafffff3fbg15/3f2g11/3g21/3f",
  "ffffffeffeefeg15/afafffffffffbg11/affffeffffbf3g17/3effffffff3fffffffbfffffefffffffffb",
  "f7g22/eefffffag23/efffffag36/effffbffffffeefffbfffffbefffffffffeeeeffffffffeafffffbg12",
  "/eeg49/bffeefbffddfffffefffffff7effffffffcg13/beffcfbfffeg10/dg14/efefefffeg35/dddg10/",
  "dffefffffeeg16/afcedffffdef5d7d5g13/dffffffeg24/7f6g23/6ffd7f7fffffff5dff7fdcfdeffffff",
  "ffcfdcfffffff1dffffffff8g13/eeffff9dff8g29/6fbfffbfffff7ffdff7ffeg23/cfd8ffffdcf9dffdf",
  "8fdf8fffffffefbfffffffff9d9f8g15/9fffffffffbfffff9dbfdg13/bfbfffdfffefcedfffffffffeedf",
  "cfafbfag125/7g13/eg11/7fffag16/effffffff3fff6fbg15/3f2ffeg20/afffafefffag21/bfffff3fff",
  "3g29/bffeg10/eeffff3fffff3fff6g19/aeffbg127/df5ffffddfffffffeg13/dfcg15/dg12/e7g19/7fd",
  "dfffffecfefeeg17/ddfdf9dg14/cfffffffefef9dbg17/9g28/dfdffff9fffffffdfdf9fbfffffffac9e8",
  "fffbfbfffffffffdcffffffffdf9ffffefffffdg43/eg11/effdcfeffdedcg10/dcg128/7f3f7f9fbd9g19",
  "/1fff9g15/5fdfffffff3g15/7ffddg13/5fbd9dg23/dffffffdg19/7g36/dffdg13/7ffdffdffffffdfdg",
  "12/dg25/effffffeg25/c9fffffffbg18/dddbffebeffeefeeffcbdffffffffecdecfffbfafff9fffffffc",
  "fffffffff9ffffebfafff9g17/bfag11/2g11/6g17/5fffbfaffffffffeffafffffff3fbf7feffeeg40/e3",
  "fffffffbfffag10/e6fffbfff2ebeffeefeeg13/eebeafefffff7g24/eeg24/eg11/eg16/7fffbeg10/bfe",
  "g11/efffffefff3f3f7f8ffcefffffffcfffff6e6feg21/3e6fffffff3g14/e6fff7f7fff9g21/be8cdfff",
  "ffeffd7dg16/effffe6g24/ceg11/effffddfffeeg10/7ffffdffdffeeeeffffffffceccfffffff"]

/-- Packed bitset 3 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask3 : Nat := sunMask% [
  "g64/7fffbfffffff7fffff7g29/dfffffdg123/3fffffafeg15/3fbfffefeg33/bfbg23/6fffffeg15/eff",
  "fbg59/7fffffbfbg45/bfbfffff3fffafffag49/bfffafbfbf9g11/bg11/ef8fbg19/8g11/9g17/bg99/ag",
  "17/ag37/3g21/3fffffffefffffeg15/afag61/3g23/bg61/ag41/bg11/bfffffbg23/afffffbg147/efef",
  "ffffeg37/dg13/eg33/eg121/3fffffffff8g13/efffffffffcg29/7fbfffbfffff7g35/8fffffffbfffff",
  "bfff8g23/cg31/bfbfdg13/bfbfffffffeg17/cfbfbfag125/7g29/eg25/3fffffbg15/3f3g23/afffffef",
  "ffag27/3g33/bg19/3g29/afffbg135/dg23/cg49/7fffffffffcfeg21/dg361/7f3fff9fff9g19/dfffdg",
  "25/bg15/7g17/5fbfbg91/dg41/dg67/bg21/bg25/efffefffffafffbfffffffcg15/bfag35/ag29/dfffb",
  "fag11/afffffff3fbf7g55/bfffag11/6fffbfff3fbfffffffeg15/bfbg33/eg53/7fffbg25/eg15/8fffe",
  "g13/ef6feg31/3g19/7f7fffbg21/bfbg11/7g23/6g37/efffffdfffeg19/dg15/efcfffffff"]

/-- Packed bitset 4 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask4 : Nat := sunMask% [
  "g64/7g14/dff7fffbg31/dg123/bfffffag23/2g35/bg22/cg24/eg35/bg33/bdbg45/bfbfffff3fffffff",
  "ag19/bf2g27/bfffaf9fff9g11/bg11/eg21/af9g11/9g17/bg219/bg21/bf3g27/bfffffffbfffffeffff",
  "fffffbg31/ag29/bg41/bg11/bfffffbg29/bg13/eg83/eg95/dg13/eg37/7f7g74/d7f7ffffffffdff7g3",
  "5/eg19/9fff8g29/6fbfffbffffffffdff7ffeg40/8fff8g19/9fff8g31/ddffdg13/bfbfffffffeg19/af",
  "bfbg125/7g29/ag25/bfff6g17/3fbg29/efffbg27/3fffbg29/bg19/3g33/bg607/3fff9fff9g19/9fff9",
  "g25/bg18/dg14/5g92/dffdg109/bg18/dffbffeg32/bfffbfffffffcg15/bfffffbg31/eg29/dg25/bfbf",
  "7g55/bfffbg15/bfffbebffffeg144/efffbf3f7f8fffeg15/7g33/bg19/7f7fffbg59/7g43/dg49/"]

/-- Packed bitset 5 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask5 : Nat := sunMask% [
  "ff9fdfffcfcfff9f5g27/8f4fff9f5fffbfffffff5fffbg11/bf7g29/efffafeg121/3f1fff1f2f6fff0f2",
  "fffffff5f3fbfbf8fafffffffff2f6fffff3fffbg11/5f3g19/3fff6fffffag13/afafbf1f5fff4f5f4g19",
  "/9f9g17/9f9fff7fff1fff1f1f9f1fffff7g13/afffcg19/8fbfff1f5fffafffafffcfcfffffff4f6fffbf",
  "efag15/df9fff7fff9fff8f3f5f9fffeg15/2fffff8g11/efefefffff8fffffdfffff0fffff8g11/ag17/4",
  "g17/1fffff5fffffeg17/4fffffeg21/7fffff2fffff3f3fffffffffafffffbfbfffffffffafefffff3fff",
  "7fffffff2g23/bfffffeg17/efffafafffffffffbg35/bfffff3fffff7fff3fffffbf3g11/3fffbg11/3g1",
  "7/bfbfffbfffffffff4fffff6fffffff6g35/7fffff3fff5fffff6fffffffbfffcfffffff7fffdfffffffa",
  "fffffeg65/bfffff7g17/bfffffbg35/efffffffdg17/eg11/dg21/bfdg15/eg11/ag17/afefffffffff4f",
  "ff0fff3fbfffffffef3g17/dfcfff3f1fff3g19/7fff7f3fcfffef7fff7f4fff8fffffffefffefffffff1f",
  "ffdfffff0fffff4fffffffcfffff9fff8g11/5g13/5fff5f1fff1fffff7fffff7fffff8f3fff4g17/eg133",
  "/5f5f1fffff3fffffff5f3fbfffbfbfffffffff3f5fffdfffff3fff5fff7f7fff1fffff7g31/bf9fffdfff",
  "df9fffffffff5fffffcg17/eg11/5fffff5fffffff1fffff1fffdg11/7f9fffdf2g17/afffefefffcf3fff",
  "ffff6g15/6f3fffbfag11/2g15/bfffff3g13/3fffffffff2g19/afffafefffdg13/9fbfffffffffbfffbf",
  "bfbfffffffffdfdfff9f9fffffffdfff9f9fbf9fffffffff9fbf9fff9fbfffdfbfffbg13/dfffdfdfffdf6",
  "fefcfffffcg13/dfcfcfffffffffcfdfffdg25/efffdfffdfffdfffffcf6g17/dfffdfff9g11/afaffffff",
  "fdfefef9f9g11/8fdfffdfdfffbfffffff8g19/9fff9fbfffcfdfffdg13/9fff9fdfbfff9fafffffbfffff",
  "ffffdfefefbfbf9fffffffffafdfffffffffbfffffff9fffffffffefefffffffbfffdfffffefdg13/efef9",
  "fbf8fff5fdfffffffff4fdfffffffff6g17/5f4fff5g19/dfffef6fffff7g11/7fffffcfffffffffdg15/8",
  "fef8fff9f9fffffffffefefdfcfefffffffffafcfff9f9fffbfffbfffffffffbfffefefff9fbg11/cfbfff",
  "dg13/efffffffffdg19/dg21/7fffff1fffffff1fff1f3fff1g11/3fffffffbfff5f9fff9fffffffbfffbf",
  "bfffbfffffffafff2fffff2g11/afbg15/6fffff3fffffffbg21/bfffffafafffffffffafffffffafffeff",
  "fffafff9fffffff4fff8f0fffffffffafafffafcfffffffffef4fff9f9g11/0fffff3fffffffff9fffffff",
  "efffff4fffffag11/afffafff3fbfff6f7g23/bfbfffffffff3fffffff3fff3fffbfffafbfbf3fffff6fff",
  "bfffefffefefffef3g13/bfbfag19/7g11/eg17/6g11/7g11/7fffffefffff7g29/efffffffff1f3fff8f0",
  "f6fffff4fffffffef6feg23/7fffbfff1fff4fffffffffefffff3f7fffffcf2fff6g27/5fffffefeg23/dg",
  "15/5g13/cfffffdfffefefff5fffffffdfffffdg15/cfefffefcf"]

/-- Packed bitset 6 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask6 : Nat := sunMask% [
  "ffffffffcfcg33/bf7g17/7fffbg13/7g29/efffffeg121/3f3fff9fafeg13/7fffbfbfafafffffffff3f6",
  "g21/7f3g19/3fff6fffffeg13/afefbf3g31/9g27/3fffff3f9g45/bfbfff3f7fffafffag13/6f6g33/bff",
  "faf3f5f9g19/2fffff8g21/8g11/8fffff9g11/ag17/7g17/3g35/eg27/ag17/afffffbg11/bfeg17/3g29",
  "/eg21/afag61/3g23/bg11/bg39/eg59/6g177/dg53/dg171/3fffffffff8fffffcfffffffefffffbfff8g",
  "11/7g13/7fff7f3fff3fffff7fffff7fffffffbfff6g17/eg307/3fffffbg15/7fbg23/bg37/3fffbg13/3",
  "g15/bg19/3fffffffff6g19/afffbg19/dfbfffffffffbfffbfbfbg31/9fbfbfffffffffdfffffffffbfff",
  "dg19/dg15/dfffffcg13/dfdfcg45/dg13/cfeg17/dfffdfffbg13/afffffffffefef9fbg51/bfffffbfff",
  "dfdfffdg17/bg407/7g23/dg23/5fffffdg35/eg29/6g13/bg21/bfffffffafffffffffefffffffefffeff",
  "fffafffbfffffffcfffff8fffffffffafafffag13/eg17/ag15/9g13/dfffffag11/afffffff3fbfffeg37",
  "/3g15/bfffafffff7fffff6fffbfffefffffefffeg15/bfbfag49/7g35/7g39/3f3fff8fffeg13/ef6feg3",
  "1/3g19/7f7g71/dg29/efffffdfffefffff7g13/dg15/efefffffff"]

/-- Packed bitset 7 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask7 : Nat := sunMask% [
  "ffffffffefdg35/5g69/eg123/7g23/5fffffffeg13/7g21/5f7g19/7fff7g19/efefff7g59/5fffff5fff",
  "5fffff7g13/efffdg19/cg11/efffffffdfdfffffff4f7g29/7fffffffff7f5fdg19/6fffffcg11/efffff",
  "ffffdg11/5fffffdg29/5g17/5g29/5g27/7fffff6g17/eg29/7fffffff7g51/eg63/7fffffff7g61/5g13",
  "/6g35/7fffffffffdfffff7g23/dg379/7fffffffff7g35/7g17/7fffff7g19/7fff7g151/5f5f7g13/5f7",
  "g17/7f5fffffffff7fff5fff7f7fff5g39/dfffdfffdg11/7fffffdg43/7g57/df7g23/6g19/6g35/7ffff",
  "fffff6g19/eg135/7fffdg19/dfffdg45/dg13/dfeg17/dfffdg15/efffffffffdfefffdg65/dfffdg13/d",
  "g11/dg37/eg51/dg13/eg273/dg21/7g13/5fff5f7fff5g23/5fdfffdg25/efff7g35/7g43/eg17/eg21/d",
  "fffdfdfffffffffeg17/efdg33/dg13/dg189/7g11/7g63/7fffffcfcf7g13/efeg33/5fff5g25/6g37/eg",
  "25/dg29/dfffffdfffffffff5g13/dg15/cfffffffff"]

/-- Packed bitset 8 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask8 : Nat := sunMask% [
  "ffffdfffefdg35/5fffff5g29/7g157/7f5g11/efffffffff5f7fffffeg11/6f7fffff7g15/7f7g19/7fff",
  "7g19/efefff5fffffcfffdg19/dg21/dfffffff7fffff7fff5fffff7g17/dg19/cg11/eg17/6f7g23/dfdg",
  "13/7f5fdg19/6fffffcg21/dfffffdfffffdfffffdg29/dg17/7g63/eg17/eg17/efffffff7g11/7g51/eg",
  "63/7g69/dg59/5fffff7g23/dg379/7fffffffffdfffffdfffffffefffffffffdg11/5g13/7fff7f7fff5f",
  "ffff7fffff7fffffff7fff7g191/dg23/dg47/dg53/7fffffff7g21/7g37/7g23/6f7g17/7g21/7g13/7ff",
  "fffffff6g23/efffffdg13/dg35/dfdg13/dfffdfffffffffdg13/dg25/dfffffffffdg19/dfcfdfffffff",
  "ffcfdg33/dg13/dfeg17/dfffdfffdg11/efffffffffdfefffdg13/efdg47/dfdfffdg13/dfffdfffffffd",
  "feg87/dg13/efffdfffffffffdg41/dg23/dfffff7fffff7g11/7fffffdg143/dg19/dg21/7fffff5fffff",
  "ff7fff7g29/5g71/7g43/eg17/eg13/dfffffffdfffffdfffffffffeg17/ef5g17/7fffff7fffffffffdg1",
  "3/5g159/7g29/7g81/cfffffffffdfffffffef6g33/7g19/7f7g39/5g31/dg35/dfffeg19/dg15/cfffffe",
  "fff"]

/-- Packed bitset 9 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask9 : Nat := sunMask% [
  "ffbg13/dg29/6g17/5fffbg11/bf7g33/afeg121/bfffff9fffffffdfffffffff7fffbfbf8fag11/6g21/5",
  "f3g19/3fff6fffffeg13/efefff3g31/bg27/3fffff3fbf5fffff7g17/cg19/bfbfff3fffffag17/6f6fff",
  "bfeg27/bfffff3f5g21/2fffff8g33/cfffff9g11/ag17/6g17/5fffff5g177/bg35/bg15/3fffffff3g11",
  "/3fffbg11/bg19/bg79/7g177/dg53/dg45/bg31/7g19/eg29/7fff7f7fcfffff7fff7fcfffcg19/3fffff",
  "ffffag19/bfffag11/7g17/7fbfff7fffff7fffff7fffffff3fffeg17/eg293/7g13/3fffffbfffdg13/bg",
  "23/bfffffffffdfffffffffeg15/6fffffbg13/3g35/3fffffffff6g19/afffbg131/efffcg19/dfdfcg45",
  "/dg13/cfeg17/dfffdg367/9fffdfffdfdg13/dfdg11/bg15/bg19/9g13/dfbfffdg65/7g13/5fff5f7fff",
  "5g23/5fffffdg49/bg15/6g13/bg21/bfffffffag17/afffefffffafffbfffffffcfffff9fffffffffefef",
  "ffafcg11/eg17/8g29/dfffffag11/ag171/7g23/7g11/7g39/3fbfff8fbg15/efffeg31/1g19/bf7fffff",
  "ff3g63/dg29/cfffffdfffefefff5g13/dg15/efefffffff"]

/-- Packed bitset 10 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask10 : Nat := sunMask% [
  "g25/7g17/7bf7g17/5fffbg10/5ff5g11/7g17/dfffbg125/bfffcdafeg13/7fffbf7f0f2fffffffff3f6g",
  "20/d1f3g20/cff2g19/efefff37fffffcg22/771g27/3fffff359g17/dg27/bfbfff3f3fffafffag13/6f2",
  "fff3f0fcg25/9fff8f1f1f9g11/9g11/ag21/ag10/cff8g14/effaffcg14/eg17/9g29/ag153/bg21/b62g",
  "11/bg15/3ffffff73fffffeffff73fffbffffff7g16/eeefffffag11/bg16/63ffff77f7g11/7g21/bffff",
  "7ffffffbfffffbg22/eg17/effeg13/e6ffef7fff7g11/7g17/effffffff7fffff7ff7feefffffeg34/eg1",
  "7/efefefffeg35/dfdg11/dfafffffffffeg19/afefff7f7f7g20/effag15/7f6g32/d7f5fdffffffdff7g",
  "13/eeffefffffff3fff7ffcffcg13/eeffff9cff0g11/6g13/dfff4f3fff3ffffffffdff1ffeffffffffag",
  "17/8fffffff3fff7f8cdf8g19/1fff9fffffffffbfeg13/5fffff5ddf5g13/9fffffffff0g13/eeffcf8fb",
  "g127/7g25/5fff7g11/7g13/1fff7f9fffdg11/5f9g23/bfffffdfffdfffffffff8g17/3fff3g13/3g15/3",
  "g19/3g29/8fffbg13/bg17/bfff9dbf9g25/dfffdf9d9fbffffffffddfdg11/9g14/dffffdg11/cdg23/ed",
  "fcg25/dfffdg14/ddfffdfdffffcffcg19/dfffdg361/773fff9ddf9g14/77fff175f1ffffffff73f7g13/",
  "3g12/7fffffd9g13/1g55/7fffeg11/7g13/dfffcf75ff5g38/cffcfdfffdg26/6g17/7ff6g13/bfffff77",
  "g11/7ffbffeg22/afffefffffbfffbfffff9fcg14/effeffe9fcg11/eg17/8g15/9g10/eff9g14/effafff",
  "ffff37bf7feeeg15/6f7ffff66f7ffffffff7g16/bfffaf77ff7ff7effff7bfffaebffffeffag15/afafaf",
  "ffff77g22/676g17/7g22/77fffffefffff7g10/7g18/efffbfefff373f7f8cbg15/667feg31/1g12/7fff",
  "ff77f7fffbffff5g16/bd9fdffffffff7g23/66ffffdg32/cfffffdff7effff57fdffffffff5ffdg14/def",
  "cfffffff"]

/-- Packed bitset 11 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask11 : Nat := sunMask% [
  "g64/5g14/dff7g29/dg129/bfffffag23/2g34/d7g22/cg24/eg35/bg27/7fffff7dg46/bfbfff3f3fffaf",
  "ffag13/7f7fff3f2fdg25/bfffaf1f3f9g11/bg11/ag21/ag13/dg17/bffdg32/bg183/bg21/be3g27/bff",
  "fffff3g15/bg23/eeefffffag29/bg41/bg11/bfffffbg22/eg20/eg19/7g60/eg98/dg13/bg35/7f7f7g7",
  "4/d7f7ffffffffdff7g29/7fffffcg13/eeffff9cff8g25/dfff4f3fff3ffffffffdff3ffeg26/8g13/8ff",
  "f8g19/9fff9g32/dg16/bfffffffffag13/eeffefafbg127/7g25/7g29/3fff7g17/7fbg23/bg19/eg17/3",
  "fff3g29/bg19/3g29/afffbg605/7f3fff9fff9g19/1fff9g25/3g18/dg14/5g55/7g29/dfffdfffffdg41",
  "/dg67/bg21/bffeg22/efffefffffbfffbfffffffcg14/effeffebfcg29/cg15/bg13/9g17/bfffffffffb",
  "fffeg53/bfffbg15/bfffaebffffeg18/bfbfefffff7g23/ef6g41/7g41/efffffefff3f3f7f8g17/7e7fe",
  "g31/9g19/7f7fffbffffdg16/bdbfdg33/7g37/dfffffdfffffffff7g13/dg17/dfffffff"]

/-- Packed bitset 12 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask12 : Nat := sunMask% [
  "g64/5fffbg13/7g33/bg125/bfffcfffeg13/7fffbfff8fag33/5f3g23/2g19/efeg35/bg27/3fffff3g47",
  "/bfbfff3f7fffag17/6f6fffbfeg27/bfffff3f7g47/eg13/cg17/ag35/dg183/bg51/bfffffff3g11/3ff",
  "fbg23/efffffffbg311/dfdg11/dg31/bfffff7f7f7g75/7f5fdfffffffff7g29/7g19/efffff9fff8g25/",
  "dfff5f3fff7g11/5g29/eg13/8fdf8g19/9fff9g31/7fdf5g13/9fffffffff0g13/efffefafbg127/7g55/",
  "3fffffbfffdg11/dfbg23/bfffffffffdfffffffffeg21/bg29/bg19/3g29/afffbg611/9fff9g19/9fdf9",
  "g25/bg19/9g13/5g85/dfffcf7fff5g41/eg67/bg21/bg25/afffefffffffffbfffffffcg17/efff9fcg29",
  "/9g15/9g13/9g17/ag151/6f6g41/7g11/7g29/efffffffff7f3fffcfbg15/7f7feg31/dg19/7f7fffbg23",
  "/9g73/dfffffdfffffffff7fdg11/dg25/"]

/-- Packed bitset 13 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask13 : Nat := sunMask% [
  "g64/5fffbg13/7g159/bfffffafeg17/bfffafag33/3f3g23/6g21/efff3g31/9g27/3fffff3f9g45/bfbf",
  "ff3f7fffafffag13/6f6g33/9fff8f3f5f9g11/bg47/dg17/ag35/9g205/bg29/3g23/bg239/eg67/eg35/",
  "dfdg13/efffffffffeg105/7f7g11/7g25/3fff7fffffcg13/efffff9fff8g25/dfff4f3fff3g11/7g11/e",
  "g17/cfffffffbfffff8fdf8g19/9fff9g25/dfffffdfdfdg13/bfffffffffeg13/efffefafbg127/7g55/3",
  "fffffbg15/7fbg23/bg37/3fffbg29/bg19/3g29/afffbg605/7f3fff9fff9g19/9fff9g25/bg19/9g13/5",
  "g85/dfffdfffffdg41/dg67/bg21/bg25/efffefffffbfffbfffffffcg17/efff9g31/8g15/9g13/dg17/a",
  "fffffff3fbf7feg53/bfffag15/bfffafbfffffffeg15/bfbfeg29/efeg41/7g11/7g29/efffffffff3f3f",
  "ff8g17/6f7feg31/1g19/7f7fffbg21/bf9fdg71/cfffffdfffefffff7g13/dg15/efcfffffff"]

/-- Packed bitset 14 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask14 : Nat := sunMask% [
  "g25/7g38/5g14/7ff7g224/d7g22/cg24/eg33/7g35/7dg46/bfbfff3f7fffbg17/7f7fff3g29/bfffff3f",
  "7g47/eg10/dffdg17/bffdg239/6g35/77g39/eeefffffeg130/eg22/7fff7g44/7ff7ffffffffeg110/dg",
  "37/7f7f7g74/d7fdffffffffdff7g29/7ffcg16/eeffff9fff0g25/dfff5f3fff7ffffffffdff1g29/8g13",
  "/9fff8g19/9fff9g32/dg16/bfffffffffag13/efffef8fbg153/7g29/3fff7g17/dfbg23/bfffffffffdf",
  "ffffffffeg17/3fff3g29/3g19/3g29/afffbg611/9fff9g14/77fff17ff1g25/3g18/dbg13/5g55/7g29/",
  "dfffcf77ff7g38/effcfdfffdg61/bg21/bffeg22/afffefffffffffbfffffbfcg17/effeffcg29/dg15/b",
  "g10/eff9g14/effag127/77g22/677g40/77g41/eg11/3f7ffcg17/e7feg51/7f7fffbffffdg17/dbfdfff",
  "fffff7g62/dg14/77fdg29/dfffffff"]

/-- Packed bitset 15 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask15 : Nat := sunMask% [
  "4f44cfcfcccfffffff6f666g13/5ff75f5fd55f5f555f6f66g10/cecfcfcccfcf646fffffff6f444fcfdcc",
  "fcfcccfffffff4f444ffffcfffffdfffffcfffffefffffdg17/cfffffefffffcfffffefffffcfffffdffff",
  "fdfffffeg11/cfffffefffffefffffcff4f44cfffffff5fc44f6f666f5f55dfdfcfcffff75fff444f6ffc5",
  "fcfccff4f4fffefcccf4f444ffff6fffff77f6f444fcffecfcfcccf4f464f6f444f4fffcf4fff4f5fff4f7",
  "fff7fffffffdfffdf5fff5fffffffdfffcf4fffff5fffffcfffdf4fff5fffffff7fffffefffcfdfffcfcff",
  "fcf4fff4fcfffcfffffffcf564f5fd44f6f766f6f77ffcfdfcf5ff7df5f54ff6f76efcf54ff4fdfffcfdef",
  "f4f545fcfd46f6ff66f6f546fcfdccfcfdcef6f766f4f564f4f46cf4f464f5f4e5fff666f6f676fcfcfcf5",
  "fff5f5f575fffffff4ff6ff4f4effcfcecfffffffcf466fffffff6fe6cfcfdeffcfcecfffffff4f464fff4",
  "6dfff46ffff565fff6e7fff47ffffcfdfffffdfff465fff465fff66ffff5fffffcedfffffffff4e7ffff67",
  "fffcedfffffffffdfdfff575fff667fffffffff45cf7f444f6f66ef5f454fcfffcf5ff75f5f4f4f4f44ff4",
  "f5fff4f4cffcfcfcf4f644fcf446f6ff66f6f6f4fcfdecfcfccff4f644f4f44cf4ff5cf4ff54f5ff54f6ff",
  "f6f4ff54fffffcffff75f5ff5fffff5cf6ff7ff4ffdffdffdcf6ff55feff76f6ff76f6ff54fcffdcfcffdc",
  "fffffff4ff54fffffffffddffdffdffffffffdfddffffffffdfffffdfddffdfddffdfdfffdfddffffddffd",
  "fdfffdfddg20/dfddffdfddffdfddffcfcccfcfcccfdfcccfffffffffdddfcfcfcfdfffdfffdddfcfccdfc",
  "fccffdfdfffefcccfcfccffcfecefffffffefcccfcfdccfcfcfffcfccdfcfcccfffffff4f444f5f555f6f6",
  "66f4f454fcfcfcf7ff7ff5f444f4f445f4f46ffffffffcfcccf4fcc4fcf446ffff66f7f555fcfdcdfcfccd",
  "f4ff44ffff55f4f56cf4f4e4f5f464f6f666fcfcfcfcfcfcfdfffdf5fc64f4f4e4f4f4fff4f4effcffecff",
  "f464fcf476f7ff66f6fc66fcfdecfcfcecg133/4f46cf4f464f5ff74f6f666f5f575fcfcfcfdff75f5f464",
  "f4f4e6f6f46ff6f4effcfcfcfcfcfcfcf466fffffff6f464fcffedfcfcecfcf464f4f674fff64cf4f464f5",
  "f57df6f666f4f454fefefef7ff77fffffff6f444fcf4fff4f4cffffffff4f444fcf456f7ff77f6f444ffff",
  "fffcfccff5f555f6f666f6f76ff6ff6ffffffff6f76ff6f7fffefffff7ff7ffff76ff6f7eff7f76ff6ffef",
  "feffeff6f76ffef76ff6ff6ff6f76ffffffffeffeffef7eff6f76ff4f44df4f445f5fc47f7f677f4f455ff",
  "fefff7fffff5f44ff4f445fffffff5f5dffcfcddfcfcddfcf4c7f6ff67f6f4f5fcfdcdfcfccdf4f465ffff",
  "fff4f4fdfcf4e4f5f4eff6f7e6f5f5f5fcfcfcf5fff5f5f4e4fffffffff4effff6fffcfcecf4f4effcf4ee",
  "f6ffeffff4e4fcfdecfcfcecf4fcf4f4f4e4fffdfcfffffffffeeefffefefdfcdcfdfcfdfdfffdfdfcccfd",
  "fdccfdfccffdfccffffefefffffffdfcfeffffeefffdfdfdfdfdfdfcccfdfcccfdfcdcfff6ccf4f6c4ffff",
  "fff7f7f7fffffffcfefcf7fff7f5f6c5f4ffc4f6f6fff5f7dffefeccfffffffcf6cff6ffe6f6f6c4fcffcc",
  "fdffddf4f6c4f5f7dff4f4ccf4f444f5f444fff777f6f454fcfffcf5ff75f5f544fef4ccf4f44ff5f5dffc",
  "fcccf6f766fef666f6ff66f7fc54fcffccfcfcccfdf555f7f7g125/75dfffffff5f755f7f7f7f5fd55fdff",
  "fdfdfffdf5ff55f5f5d5f5f55ff5f5dffdfddff7f7f7fdf557fffffffff5f5fdfdddfdfddff7f555f7f575",
  "fcfcccfcf444fdf4f4fef766fff454fcfcfffffffffdf456fcf44dfcf44ffcfcfffcfcecfcf464fcf45ffe",
  "ff6efef667fdfdccfcfcccfcf446fef676fffcfffffc44fffc45ffff66fffc74fffffdffff7ffffe44fffd",
  "55fffc4ffffccffffcccfffc44fffc46ffff66fffc45fffdccfffcccfffe6fffff44f4f44ff4f44ff5f44f",
  "f6f67ff4f45ffdfdfff5ff7ff5f4fff4f44ff4f44ffcfccffcfeeffcfccffcfc4ff7ff6ffefccffcfdcffc",
  "fccff4f4cff4f66ffff4fefff544fff44ffff666fff454fffcfcffff7ffff6e6fffdddfff44ffff5cffffc",
  "ceffff44fffecffffff6fff444fffdeffffcccfffffffff44ffffffff4f444f5f444f6f676fcf456fefffc",
  "fffffff5f444f5f44cf6f66ff4f6cfffffccfffffffcf446feff6ef6f44cfcfdccg13/4f444fff44cfff44",
  "4fff557fff676fff555fffffdffff75fff4f4ffff44fffffffff4cffffcccfff454fff546fffff6fff444f",
  "ffffffffceefff444fff44ff"]

/-- Packed bitset 16 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask16 : Nat := sunMask% [
  "4f44cfcfcccfffffff6f666g13/5ff75f5f555f5f555f6f66g10/cecfcfcccfcf646fffffff6f444fcfdcc",
  "fcfcccfffffff4f444ffffcfffffdfffffcfffffefffffdg17/cfffffefffffcfffffefffffcfffffdffff",
  "fdfffffeg11/cfffffefffffefffffcff4f44cfffffff5f444f6f666f5f555fdfcfcffff75fff444f4ff45",
  "fcfccff4f4fffcfcccf4f444ffff6fffff77f6f444fcffecfcfcccf4f464f6f444f4fffcf4fff4f5fff4f7",
  "fff7fffffffdfffdf5fff5fffffffdfffcf4fffff5fffffcfffdf4fff5fffffff7fffffefffcfdfffcfcff",
  "fcf4fff4f4fff4fffffff4f564f5f544f6f766f6f77ffcfdfcf5ff75f5f54ff6f766f4f54ff4f5fffcfdef",
  "f4f545fcf546f6ff66f6f546fcfdccfcfdcef6f766f4f564f4f46cf4f464f5f465fff666f6f676fcfcfcf5",
  "fff5f5f575fffffff4ff6ff4f4effcfcecfffffffcf466fffffff6f664fcfdeffcfcecfffffff4f464fff4",
  "6dfff46ffff565fff667fff47ffffcfdfffffdfff465fff465fff66ffff5fffffcedfffffffff467ffff67",
  "fffcedfffffffffdfdfff575fff667fffffffff454f5f444f6f666f5f454fcfffcf5ff75f5f4f4f4f44ff4",
  "f5fff4f4cffcfcfcf4f644fcf446f6ff66f6f6f4fcfdecfcfccff4f644f4f444f4ff5cf4ff54f5ff54f6ff",
  "76f4ff54fffffcffff75f5ff5fffff54f6ff7ff4ffdffdffdcf6ff55feff76f6ff76f6ff54fcffdcfcffdc",
  "fffffff4ff54fffffffffddffdffdffffffffdfddffffffffdfffffdfddffdfddffdfdfffdfddffdfddffd",
  "fdfffdfddg20/dfddffdfddffdfddffcfcccfcfcccfdfcccfffffffdfdddfcfcfcfdfffdfffdddfcfccdfc",
  "fccffdfdfffcfcccfcfccffcfecefffffffefcccfcfdccfcfcfffcfccdfcfcccfffffff4f444f5f555f6f6",
  "66f4f454fcfcfcf7ff77f5f444f4f445f4f46ffffffffcfcccf4f444fcf446ffff66f7f555fcfdcdfcfccd",
  "f4ff44ffff55f4f56cf4f464f5f464f6f666fcfcfcfcfcfcfdfffdf5f464f4f464f4f4fff4f4effcffecff",
  "f464fcf476f7ff66f6f466fcfdecfcfcecg133/4f46cf4f464f5ff74f6f666f5f575fcfcfcf5ff75f5f464",
  "f4f466f4f46ff4f4effcfcfcfcfcfcfcf466fffffff6f464fcffedfcfcecf4f464f4f674fff64cf4f464f5",
  "f575f6f666f4f454fefefef7ff77fffffff4f444f4f4fff4f4cffffffff4f444fcf456f7ff77f6f444ffff",
  "fffcfccff5f555f6f666f6f76ff6ff6ffffffff6f76ff6f77ffefffff7ff7ff7f76ff6f76ff7f76ff6f7ef",
  "feffeff6f76ffef76ff6ff6ff6f76ffffffffeffeff6f76ff6f76ff4f44df4f445f5f447f7f677f4f455ff",
  "fefff7ff7ff5f44ff4f445fffffff5f5dffcfcddfcfcddfcf447f6ff67f6f4f5fcfdcdfcfccdf4f465ffff",
  "fff4f4fdf4f4e4f5f4eff6f7e6f5f5f5fcfcfcf5fff5f5f4e4fffffffff4effff6fffcfcecf4f4effcf4e6",
  "f6ffeff7f4e4fcfdecfcfcecf4f4f4f4f4e4fffdfcfffffffffeeefffefefdfcdcfdfcfdfdfffdfdfcccfd",
  "fdccfdfccffdfccffffefefffffffdfcfeffffeefffdfdfdfdfdfdfcccfdfcccfdfcdcfff6ccf4f6c4ffff",
  "fff7f7f7fffffffcfefcf7fff7f5f6c5f4ffc4f6f6fff5f7dffefeccfffffffcf6cff6ffe6f6f6c4fcffcc",
  "fdffddf4f6c4f5f7dff4f44cf4f444f5f444f7f777f4f454fcfffcf5ff75f5f544f4f444f4f44ff5f5dffc",
  "fcccf6f766fef666f6ff66f7f454fcffccfcfcccf5f555f7f7f7g123/75dfffffff5f755f7f7f7f5f555fd",
  "fffdfdfffdf5ff55f5f555f5f55ff5f5dffdfddff7f7f7fdf557fffffff7f5f5fdfdddfdfddff7f555f7f5",
  "75fcfcccfcf444fdf4f4fef766fff454fcfcfffffffffdf456fcf445fcf44ffcf4fffcfcecfcf464fcf45f",
  "feff66fef667fdfdccfcfcccfcf446fef676fffcfffffc44fffc45ffff66fffc74fffffdffff7ffffe44ff",
  "fd55fffc4ffffccffffcccfffc44fffc46ffff66fffc45fffdccfffcccfffe6fffff44f4f44ff4f44ff5f4",
  "4ff6f67ff4f45ffdfdfff5ff7ff5f4fff4f44ff4f44ffcfccffcfeeffcfccffcf44ff7ff6ffefccffcfdcf",
  "fcfccff4f44ff4f66ffff4fefff544fff44ffff666fff454fffcfcffff7ffff666fffdddfff44ffff5cfff",
  "fcceffff44fffecffffff6fff444fffdeffffcccfffffffff44ffffffff4f444f5f444f6f676f4f456fcff",
  "fcfffffff5f444f5f444f6f66ff4f6cfffffccfffffffcf446f6ff66f6f444fcfdccg13/4f444fff44cfff",
  "444fff557fff676fff555fffffdffff75fff4f4ffff44fffffffff4cffffcccfff454fff546fffff6fff44",
  "4fffffffffceefff444fff44ff"]

/-- Packed bitset 17 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask17 : Nat := sunMask% [
  "ffab66f00b04fffffff20794f2f326fffffffff344faf34ffffffff02304fd0b05f02304f0030fff1315f8",
  "f304f5130ffff3f4f3f3f4fffffff82f44ffffff001f04ffffffa017142233264413052ffb4400134cffff",
  "ff447765f41b242f334f2013061f1317ffffffadff8caff30501f3f6889b8c283b442efbe60cfb04ffffff",
  "2c17143ff3371c830f0ff3448c2344fffffffc232c4e4f44fc430ffc030f1fb315ffffff2d13049ff3041d",
  "f3f68e8b8c2c2b4c373b77153775ffffff35b3553733773733f79ffbfd1533ffffffff55775517fb5515b3",
  "553f335fffffff1d3755353355bff35555b7f59dbbdd1d3bdd2e6b6606430fffffff2f43142e632f064304",
  "0ff34g13/44630cffffff044304a64706ff5315ffffff2773268ff3f425cff48ccb8c0f6bc4fffffff4cf4",
  "4fffffff08394f2e326f08324fff7f4f8f344fffffff2a326f48b44f08b04f08306fffffff88304ff9304f",
  "ff324f183f4fcab8ff8af642a2b66g12/6d4754aaabfe0807040ff344191f55ffffff4f23058e0b04fffff",
  "f2f03065f5f5f0887842d13048ff30c0f93f4888f8c2e2b66222b66020346ffffffae8b9effffff02031e0",
  "ff3f64a8f46ffffffc2630e061b0ef31317faf3061f13171b030f2793068ff3060383f6cecfce0f2b46227",
  "b76001354ffffff2013542233f60f13450ff744081345ffffff407344263bf68f9bcc223376ffffff8993f",
  "4a73366aff3f401d3f4g18/2a2b26ffffffb33bb7a22b26222f662ffb66622b76ffffff626b27262b26666",
  "f662f2b367f7f77aa2b26273bf6affb2f2faff6afabae2a6be6ffffff44ffccffffffb81b9d333fbf223ba",
  "e0ffbcc019bddfffffff23bacffffff001b8c201b8e5f5fdd0a1b8cf73baeaffbae019ffcffffff287bff6",
  "a2b6e492b06ffffffe80b166e6ff64e0b06effbcfc88bceffffff482b9f4c0f06480b06680b065f1f1f4c4",
  "f476d5f66effb06c98bfecccfcef8fb66223f6f0003f4fffffff11315beabfe0f030f0ff344008344fffff",
  "f402304951f151003042803161fff5d1803042513048ff30409c3f4888bcc092bc4ffffff004306ffffff6",
  "4c777622f261333170ff346020b47fffffffcefce0f0b0645c7466003069f13ff08f306255b06aff3f62f8",
  "bf6a98b8e082fcfaf2fe60f0344ffffff6f47542f23272f2f360ff7441f2354ffffff4f67441fff350f030",
  "caf8b8e1f3315g18/2ff3f48f8bfc8f2b443f3b77ff1b75ffffffbf9bdd3f3f777f3bf53ffbf53f1b55fff",
  "fffff7b553f1bf5bfdbdfbf9fdfbf9bdd3f1b553f3b7ffffb55ffffffbfdbdd3f7f552afb7ffa2304fffff",
  "faaab9f2b27262a230f8ffbcc0a2344ffffffcaaf8c0e2b040a23042a23261f3717ffffff3f3315ffffff0",
  "be3f48aab8c0a6b44g120/effffeccefccffffffeccfdceeefeeccdfccffffffcccfdcffffffccefccdddf",
  "ddeeefeeeccfcfdfdfddeeefeeeddfccefffcdcdcffdffffffcdefcd223be6002b84ffffff222b94666fe6",
  "0f0b846ffbe6000bc4ffffffc02b8c6e2bae888b8c600b86g12/251bf59ffb951f8bf4ffffff1f3bd5aaab",
  "ffaabbfeffffffeeeffeeeeffeaaabffeffffefaabfeffffffeaabffffbbfeffffffaaabfefffffffeeffe",
  "effffeaffbffababfeafabfeaaebfeg126/888f8cffffff2f0f1d22272f104f04ffffffd9bfddffffff406",
  "70c2e2f264007052007261f1715f807842597448fff0421cff4888f8cffffff262b66f62f44ffffffbf335",
  "5263367066744fff34f06f344ffffff46ff45062f44173755aeefdeffffff1f33553f73558ff3c417a3ff8",
  "ebbcc8e2b4f223b6632d724ffffff22133ff27327209324affbef201364ffffff603b2fa41f24f01324e01",
  "b263f1b352f33266f13a4bff3fd6fd7f5a89bac283b6ffaabfef88f8cg14/efeef88bcdfffbccf88bcdfff",
  "ffffaab8cfc8fbcfccfccf99b9ffffb9dfaabacfd9b8efffb8ffbfbfef8cb8cfdbbfdg120/2a3be6g12/20",
  "03942323a620039f0fffc40223c5ffffff40239f4f1b84a223e62083c65f5fd5ffffff2533858ff3cc5fc7",
  "f488cbcc082bc46fbb7e408f3cffffff61c31c66a32effffff4ff36cc88bcfffffffc8ab8e448f0cf1939d",
  "60830e5f931d48830c65930dcff30c5f83fcc88f8c6aab6ef6fb6ef4034cfffffff557fdfffffff5135dff",
  "f34cf6236efffffffcabfcf60b4cf4234cfc034eff13ddfe03cef5134cfff34ef5f3fdfd9fddff3b5d"]

/-- Packed bitset 18 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask18 : Nat := sunMask% [
  "ff2b66f00304fffffff00314f2f326fffffffff344f0f34ffffffff02304f40b04f00304f0030fff1315f8",
  "f304f5130ffff3f4f1f3f4fffffff82f44ffffff001f04ffffff2013142233260013040ff344001344ffff",
  "ff447744f41b040f130f2013061f1315ffffffadff8c8ff30501f3f4889b8c083b442efb660cf304ffffff",
  "2c03143ff3370c030f0ff3440c0344fffffffc23044c4f44fc030ffc030f1f1315ffffff2d13048ff3040d",
  "f3f48c8b8c0c2b44373b77153355ffffff3533553733773733f79ffbfd1533ffffffff55775515fb551533",
  "553f335fffffff1d33553533559ff35515b3f59dbbdd1d3b55266b6604430fffffff2f431426632f044304",
  "0ff34g13/446304ffffff044304244306ff5315ffffff2773268ff3f405cff48ccb8c0f6b44fffffff4cf4",
  "4fffffff08314f2a326f08304fff7f4f0f344fffffff2a326f48b04f08304f08306fffffff88304ff9304f",
  "ff304f183f4f88b8ff8af442a2b66g12/6c4754aaabfe0803040ff344191f55ffffff4f23040c0b04fffff",
  "f2f03065f575f0803042d13048ff3040f83f4888b8c2a2b66222b66020306ffffffaa8b9effffff0203060",
  "ff3f6020f46ffffff422306060b06f31317f2f3061f13170a030f2713068ff3060383f6cecfce0f2b46223",
  "b66001344ffffff2013542233f60f13440ff344001344ffffff403344263bf68f9bcc223366ffffff0813f",
  "42733668ff3f40193f4g18/222b26ffffff333b37222b26222f262ffb66222b66ffffff622b26262b26666",
  "f662f2b267f7f772a2b26273bf6affb2f2fabf6afabae2a2b66ffffff44ffccffffff201b9c333bbf223ba",
  "e0ffbcc001bccfffffff03b8cffffff001b8c201b8e5f5fdd081b8cf73baeaffbae019bfcffffff083bff6",
  "a2b66480b06ffffff680b166e6ff6480b06cffbcec88bceffffff482b0f4c0f06480b06680b065f1b174c4",
  "f466d5f46cffb06c98bfecccfcef8fb46222f6f0003f4fffffff11315aaabfe0f030f0ff344000344fffff",
  "f402304151b150003042003061fff150803042513048ff3040183f4888b8c082b44ffffff000306ffffff6",
  "44756222f261113170ff346000346fffffffcefce0f0b064447462003061f13ff08f306251306aff3f60f8",
  "3f6888b8e082b4f2f2f660f0304ffffff6f47542f23262f2f260ff3440f0344ffffff4f67441ffb150f030",
  "4af8b8e1f1315g18/0ff3f48f8bfc0f2b443f3b77ff1b55ffffffbf9bdd3f3b773f1bf53ffbf53f1b55fff",
  "fff7f3b553f1bf5bf9bdfbf9fdfbf9bdd3f1b553f3b7ffffb55ffffffbf9bdd3f3f552afb6ffa2304fffff",
  "faaab9f2a23260a230f8ffbcc0a2344ffffffcaaf8c0e2b040a23042a23061f3315ffffff3f3315ffffff0",
  "ba3f48aab8c0a2b44g120/eeffeecccfccffffffeccfdceeefeecccfccffffffcccfccffffffccefccdddf",
  "ddeeefeeeccfcedfdfddeeefeeeddfcccfffcdcdcffdffffffccefcd222be6000b84ffffff200b94666fe6",
  "0f0b842ffbe6000bc4ffffff402b84262ba6888b8c200b86g12/251bf59ffb950f8bf4ffffff1f3bd5aaab",
  "ffaaabfeffffffeeeffeeeeffeaaabfeeffffefaabfeffffffeaabfefeabfeffffffaaabfeffffffeeeffe",
  "effffeaffbffababfeafabfeaaabfeg126/888f8cffffff2f0f1422272f000f04ffffff999fddffffff402",
  "704262f260007042007061f1715f807042517048ff704018ff4888f8cffffff262b66f62f44ffffff3f335",
  "5262366062344fff34f06f344ffffff46ff44062f44173355aeafceffffff1f33553f33558ff34407a3ff8",
  "eabcc0e2b4f223b66201324ffffff20133ff23326201324affbef201364ffffff60332f241f24f01324201",
  "3263f13352f33262f1324bff3f56fd7f5a89bac283b6ffaabeef88f8cg14/efeef88b8cfffbccf88bccfff",
  "ffff8ab8cfc8f8cfccfccf99b9ffffb9df88b8cfd9b8cfffb8ffbfbfef88b8cf9bbddg120/222be6g12/20",
  "03942223a600038f0fffc40003c4ffffff40238f0f0b842223a62003865f5fd5ffffff2513858ff3844fc7",
  "f4888b8c082bc46fab6e408f0cffffff60831c62a32effffff4ff34cc88bcfffffffc8ab8c448b0cf1931d",
  "60830e5f931d48830c65930dcff30c4f83fcc88f8c6aab6ef6fb6ef4034cfffffff557fdfffffff5135dff",
  "f34cf6236efffffffcabfcf40b4cf4034cf4034eff135dfc034cf5134cfff34cf5f3fdfd9fddff3b5d"]

/-- Packed bitset 19 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask19 : Nat := sunMask% [
  "g27/72g34/b2dffb3aeffa3ffffbf3dfffbfcfff32g21/ag123/bffbffdffbg14/3ff73f3faf2g33/d32ff",
  "f8bffffb7bg10/32g15/cfefafebfdf7fff7g24/773ff7g24/37ff773ff77f3f37fffffffffdfffdfffffd",
  "g18/bfbffd3ffbf73g17/2f77ff3f7ff6g30/2ff7ffbf57fffff3g13/eg14/cbfe8febfefffffffdg17/2f",
  "faff0ffa6g31/0fba6g21/baeg23/cg185/ef7f7f7ffffffff77f7fffffff7f7feg13/eeffeg150/e6ff67",
  "77ff6g25/77ff66ffffff6ffff6ffff7ffefffefffffeg12/effffeg74/dfffffdg11/dg33/7f7f7f5dff7",
  "g14/e7ff7g36/cedfefffffffff7fffcfdffffdff6eg23/efbff7ff9f3g14/beffff9fff2g25/ddff7f7af",
  "36f39f3ffffff7f9g26/befbffbffffffff11533g19/13ff3g31/65df666113f6ffffff99fbfffffb2eg12",
  "/a9dbaf8fbg123/3fff77ffff7g13/3fff777ffff7g24/3fffffbg17/bg23/bfffffbg13/7g15/abf7f73e",
  "g28/3efbfeffffffaff3f6ff3ff7fffffffff3fdg14/affcbffffdg126/ddg16/eeffeg31/ddfffdeeffee",
  "efffffffdffdg10/ecg18/dffffdg366/99dfbg13/23772f146f2g25/3efff6g14/dfbdg10/6cg29/7g19/",
  "7ff77dfff7g25/d6ff65f7ff77fffffeg17/dg13/effecdg35/30ff66g24/b4ff25f0f7f6fbfffeffff35f",
  "ffffeg18/afffacfffffffbbbffff9g19/effeefeg26/effbcfeffeffbfbfffffbfdffebffffffag14/aeb",
  "bg127/7ffff7g18/677ff7g33/bf6a7f3f6afe3f6ff7ff7fffffff7f3g15/bebffbffbff7fbb7f5fbf7g13",
  "/7ff76g31/dffffeffffffefd3fefff77fcf9bfffff3fdg14/9g10/7g29/77g31/effff7eefffffeff5ffd",
  "fecfffffffeeg14/dffdffffff"]

/-- Packed bitset 20 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask20 : Nat := sunMask% [
  "g28/bg35/7dffffbg11/7dg10/bg264/dg30/77fff7g30/7g18/dfffffffffdg23/d3ffff7g18/2fffff3f",
  "fff7g30/3g60/dg17/2ffaff0fff7g31/1fff7g22/ag24/dg187/7fff7g19/7g17/eg154/e6ffe77fff6g4",
  "2/7ffff7g157/7fff7g20/eg65/dff7g26/bff7ffdg16/beffffbfff2g29/7f7bff7g11/7g29/eg13/bfff",
  "bg19/33ffbg31/75fffff7g10/b9ffffffff2g13/edffefag149/3ffff77ffff7g24/3g23/bg23/bfffffb",
  "g29/afffff3g29/3g53/bffffdg610/bg13/37ffff37ff3g25/3ffff7g28/7g54/7ffff7g29/eff7ff77g2",
  "3/dg13/effeg37/36ff67g24/bffff5f5fff7g10/37g24/afffeffffffffbg26/effeffeg30/dfffffffbf",
  "ffffffffdg10/eg14/ag130/7ffff7g18/6ffff7g35/7f7fff7fffff7g31/bffffbfffffffff7g23/eg53/",
  "7g38/7g81/dg36/"]

/-- Packed bitset 21 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask21 : Nat := sunMask% [
  "g28/2g41/aeg10/7ffffffeg26/ag155/ag35/df6g23/6g15/cfefffeffff7fff7g24/773ff7g30/3fff7f",
  "3f7g10/dfffffffffdg20/bffd3ffff7g18/2fffff3ffff6g30/afffffbg37/cfffafeffeg25/6ffbff4ff",
  "f6g31/4ffa6g22/aeg23/cg185/efffff7g19/7fffeg13/eg154/e6ff6777g33/effffff6g12/effffffff",
  "feg92/dg51/7ffffffdff7g14/e7g53/7fffeffffffdff7g55/bg36/bff7g11/7g29/efbg11/777f7g19/7",
  "7g34/77dff77f7g19/7g15/dg129/3fffffffff7g13/3fff777ffff7g24/3fffffbg17/bg23/bfffffbg13",
  "/7g15/affff73eg40/ag22/dg14/affdbffffdg144/eeffeg37/eeffeeefffffffdffdg10/ecg23/dg384/",
  "abffefbcg28/befffeg17/dg10/ecg29/7g23/7g31/6g33/dg13/effeg37/30fff6g25/4fff5f0fff6g10/",
  "77fffffeg18/efffedfffffffbffffff9g23/eg28/efffcfffffffbfffffffffdg180/7f7ff7g35/6f7fff",
  "6ffffffff7ff7fffffff7g17/befffbg15/7g17/7g36/eg16/7g27/9g10/7g29/77g37/eeffffffff5ffdf",
  "effffffffeeg14/dffdffffff"]

/-- Packed bitset 22 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask22 : Nat := sunMask% [
  "g28/bg35/7dffbfbfffffffffbf3dfffffdffffbg21/bg123/bfffffdg17/7fffff3faf6g33/df7g23/6g1",
  "9/efeffff7fff7g24/773ff7g24/bfff773fff7fffbg10/dfffdfffffdg18/bfbffd3ffff7g18/6f7fff3f",
  "7ff7g30/bg49/eg10/dg17/6ffaff4fff7g31/dffb7g22/ag24/dg191/7g19/7g17/eeg153/e6fff77g54/",
  "eg102/dg51/7f7f7fddg17/eg54/7fffcffffffdff7g26/bff7ffdg17/effff9fff2g25/dfff7f7bff7ffb",
  "ffffffff7g29/efbg11/dfdg21/57g34/7fdff7f7fff7ffffffdfffffffff6g13/efffefeg125/bfff77g2",
  "4/7ffff7g24/3fffffbg17/bg23/bfffffbg29/effff73eg28/3g16/7ff3ff7g26/affdbffffdg126/ddg7",
  "2/dffdg10/edg18/dffffdg366/dddg15/777fff157g27/bg19/dffdg10/7dg53/7g30/dfffedffff7g24/",
  "dg16/efdg35/32ff67g24/bffff7fbfff7g10/37g24/afffeffffffffbbfffff9g19/efffffeg30/dfffff",
  "ffbfffffffffdg10/ag169/677ff7g35/7fffff7ffeff7g13/7g17/befffbfffff7fff7fdfbg15/7fffeg3",
  "1/dg21/7g12/dg14/9g10/7g62/eg15/7ffdg10/eg18/dffffff"]

/-- Packed bitset 23 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask23 : Nat := sunMask% [
  "g28/bg36/dffffbg11/7dg10/bg295/77fff7g30/7fff7f7g12/dfffffffffdg23/d3ffff7g18/2fffff3f",
  "fff6g30/bfffffbg41/ag12/dg17/2ffaff0fff6g31/0ffe6g22/aeg23/cg185/ef7fff7g19/7g17/eg154",
  "/e6ffe77g29/77fff7ffffff6g12/eg154/7ffffffdg17/efff7g37/eg23/dfffeg23/eg24/bfffffbg30/",
  "dffff7bff7f7fffffffff7g29/efbg11/bfffbg19/33g34/75fff777g10/b9ffffffff3g14/dffffbg125/",
  "3g23/3ffff77ffff7g24/3fffffbg17/bg23/bfffffbg29/abffff3eg28/3efffeffffffag41/bffffdg61",
  "0/bg13/37ffbf35g28/3ffff7g16/bdg10/7dg49/7fff7g31/6fffff7ff7g24/dg13/effeg37/30fff6g25",
  "/4fff5f0fff6fbffffffff77fffffeg31/bg29/eg29/efffcfffffffbg166/7ffff7g18/7ffff7g35/6b7f",
  "ff7g19/7g17/bffffbfffffffff7g60/eg16/7g38/7g29/7g38/eg12/dfeffffffffeg25/"]

/-- Packed bitset 24 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask24 : Nat := sunMask% [
  "ffabeeg17/6g17/7g20/abf7ffbfffffff2fffbf37fffbeeffff6g10/3g10/af66fffffff7fff7ffffffaf",
  "fff7g16/e7g12/7777f7f73bf72f3fffffffffbf73bg11/affffffff3f3g14/eg17/bfffbfffffffbfabg2",
  "2/3b3f6f6fffff6fffff3f2ffff73fffffffaffb2g10/bffffefffff6ffff7fff7g12/7fff77g37/7fff77",
  "fffff7fff7g14/7ff77g24/6efb767fff3fffffff2fff36ffffffaffbfeffff7g13/7ff33fffffffaeffff",
  "aeff3ffff777ffffffbffb3fffffffffeffffeefff2ffbf6g10/7g11/bg32/7fbfff6fbfef7g25/bbeffff",
  "fff7fbfffefffffffffeffff66g12/6fff7fffffffbfffffffffeeg30/2fff6f7fffffefffeeefff6effff",
  "fffff3ffffffff3ffff6633f6f37bfffffffffafffbg37/36fbfffbffffffff6f7f777fbbfbfff7ffaffff",
  "ffff3b3g15/37ff7f7fff7g11/6ffffffffbg26/7f6fff7ffbffffag11/bfffef7fff6fffffff7g27/7fff",
  "fffbfffb7ffffffabbfffffff67g12/77ffffefefffffffff6f7f7ffffffffafbg16/efffefefff3f7ff7f",
  "fffff7g11/bfffbfffffffbfbbfeg20/3bbfffffffbfbfffbfbfafffffffbffbg16/bg15/7eef6e7fff77g",
  "20/effeffffeg13/7f7fff7e7ffffeefffffffff7f7ffffeffefffff66g22/6fffffffb7b7f7g10/37ffff",
  "ffafbbffffffeeg13/73f3fb73ff7f76fffabbfbfbfff7ffffbeee7ff76fffffffbf3ffefffffaf2be6fff",
  "ffffffbffffffffeg11/bbbbffffffeeg18/afabffefefffeabfefffffffeefffeafffefffffffffebffef",
  "efffafafffefafeeg12/effffeffffffafeffffffffeg24/afffffafbfag31/efefffafabee7ffb7ffffbg",
  "23/bfffffff7g16/773ffbg14/bffbffbfffffbffb7g19/3fff77fafb7g25/afabfffffffeg14/bfbg13/3",
  "bff3fffbfbg11/7ffffffffbe3ffefefff3f6b66g245/63fbbb7ffffff3fffb7g32/7fffffabfebfbg35/a",
  "bffffffff3f3bfffaag15/eg11/bbbffffffffeg14/bfffffbfffffffffbbbg14/efffffeffffffffbffff",
  "fefffbffffeg138/bg11/bfeg27/aebfffeaffffeabfefbfbffffaffefafffeffffffffbeffffeeg10/e6f",
  "66f7ff77g10/77ffffffffefffffff6g21/6g10/eg20/77fffffff7fffffeffffffefeg11/bfffffffeg12",
  "/bbffeg20/bfbffebffffabfffebffafbfbbbfaffbeeg18/efffffbfbbeffbfffeg52/bffeaffeffefffff",
  "bfbg11/eefffffefffffffbg12/bg141/3ffffeffffffbbfffffffff6g12/7ff3ff7ffbfeb3ffff3affff7",
  "ffff7fffffff7fff7fffffffff7ffffffff3ffbf7fffffff7ff7g11/7eg16/6eg19/6fffeg15/77ffeffef",
  "ffffefffffffffe7g10/ef6ff7g38/eg20/66ffff6g12/77fffeffefffff6ffffffff7f7g10/7f7f"]

/-- Packed bitset 25 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask25 : Nat := sunMask% [
  "ffeffeg83/effffeg21/efeeg120/eg29/bfebg23/bbfefffffffeg13/bfffffffbfffag10/bffffeg129/",
  "eefbfeg24/bffbfeg21/bffffffffag23/bg13/effffeeffffffbfeg57/bg36/beg13/efffffffffeg30/b",
  "fffffffffeeg47/eefffeefffffffffbg13/eeg120/bg59/eg23/bfffefffffeg54/bbffffffffeg19/efe",
  "g22/afbg16/efffefeg66/bg63/efffeg26/effeg25/efffffeeg26/eg54/bfffffffffeg17/bg19/bg24/",
  "bffffefffffffefeg31/bbfffffffffeg24/eg18/efffeag13/efffefefffffeg132/bg23/bg26/bg17/bf",
  "fbffbfffffbg399/bg51/effeg38/eg16/aeg27/bbfffffffffeg53/eg14/eg159/bg29/aeg16/bg11/aff",
  "feffffffffbfffffeg11/effeeg56/eg53/efeg11/bg24/eg22/bffffffffbg10/bfffbfaffffeg31/bfff",
  "eg59/effeg20/efffffefffffffbg166/bbfffffffffeg15/bfffffffebbg92/eg24/eg116/effffeg17/e",
  "g34/"]

/-- Packed bitset 26 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask26 : Nat := sunMask% [
  "ffafeg41/6g17/3fffbfaeffffffffbf3g18/eg14/afeeg120/2effff8cffeg13/7fffbfbf8fafffffffac",
  "ff6ffffffffcafbffffffffd5f2ffe2f6g13/2d1f2fffffeffffffffe8fafecefff37fff7g24/bfbg27/97",
  "fff71fbf7f3f3f7fffffff9dfffdbfbffdbffff5f7ffff9fbffd9dbffd2fffe68fff2g13/6f6f6fafefaeg",
  "20/7f3fffffff0f5fa6af6ff6ffff7fffffff3fff3f8ffff4ffeffeffcfff8fffecg10/6cg13/6ff26fcff",
  "acg10/64fffffff6ff36f4ff76fcff66f6ff66fffffffeffeeffff2cfffff6f7fffefffffffcfffcea6fe6",
  "g18/eeaffeg13/bbg11/6f37feff37ffffff6fff66ffffffefffae6f3faeefffbfffffffeabfaffeafee66",
  "7fe7eebfeeg30/eabfeeffffffff7ffe2fff3efb3f37feff66ff3f3fbbffbff7bfaebfffb7f3bffefeffff",
  "bfbfeeb3fff704ff7cg12/e2fff69ffffdffffff2cff65g10/7466fff79fffee22ff76ffffff89fffef7ff",
  "6efffff5f3fffeg19/e2f2eg12/e22f26g12/6fff76fffffff2ff37eefffe6e7f666f6f76ffffffbbffbf2",
  "7bffebfffbfffafffefefefaaefeeffffff6fffeeg12/7f7fffffffeeffffff6g13/7ffeffffffafdfeeaf",
  "ffeeff5fffbfffffffffeeaffffefffffeffffffafffff6a2fef4d2f6g14/e6fffceg10/eacfeffffffff8",
  "2fff5fff7fffffffeaafffff5f7fccffef7dff7fefffeffbafffeeefefffffffaaffeffcfffcg13/efffe8",
  "fffafffffffa8ff74fffffff9ff3f9dff3598ff66baff76ffff7dffffacafff6cffffa4fbffffffffedg12",
  "/575f7g31/66df67fffffffefffe4fff7f4fdf66677f66ffffffdfffff6f5f6eeffff7ffffffefffefceff",
  "eg121/3ffff7ffff7dg12/7fff77fffffdg22/753g11/bg11/bffffd3fff7g13/bffffdbffffd2afffffe6",
  "ffcg12/6fff66aeafefffffff2f2f74fffffffaaffcg12/2aff66ff3f77ffffff3fbf7dfffffffbeffebfa",
  "ffdbbfffdg120/effffeccefecg18/cfffecffffffeccffcg18/eeffeeeeffefffdffdfffffffddfecefff",
  "ffffefffffffffddfffdfebfeeg19/eefee8f8facg19/dafbceeffbeg24/bd9ffddffffdffaffeffffff9f",
  "bfffbaafffbebg17/effebbbg10/aaffefffffffaag15/baaffefffffffefffffffffebfffffffaffebfaf",
  "ffbbg130/cccfeeg12/ebafef98cffefffffff9bg10/8effeaefffeffffffeaafeeff9g10/d9feeaffffef",
  "beffeg12/37ffe6g22/67ffffefffffff77ff64g12/17ff74ffffffbffffeg12/bfff7d9fffecf7ffff9ff",
  "fedbfffefffffff36ff2eg13/3ff37bbffbg20/3ff3fa6ff36faff2feafffeffff37afffae6ffffebg11/a",
  "affafbaffeffbaffefc8fecg14/efeeff9ffdfffffff8afeffffffffaafbdfefffcffffeffbfffffffffdf",
  "effaefd9fafffffaffbfffffaffaffdbffdg144/776ff6bbefffffffff336ff7ffffffff6ffffffffeff7f",
  "f6fffff6ff7ff7ffffff77ffffbg12/befffbfffff6ffffe448f7cg12/66ef6eg12/e88feffffffff8affe",
  "44ff7effffff62affeffffffc9ffef659f6ddffffdffaffeg13/6ffeef44fecg19/ddffdg19/ceffcfffff",
  "cffffeefe6feeff5ffdfeffefff5feeffffeff7fffffddffdfffffd"]

/-- Packed bitset 27 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask27 : Nat := sunMask% [
  "ffbg61/7fffbfafffffffffbf3g33/afeg121/bfffffccg16/7fffbfbfafag32/d5f2g19/3dff6g14/e8fa",
  "fefeffff7g30/bg27/b7ffff3fff7fffbf7ffffffffdg28/bfbfff3fffffag17/6f6fffbfeg33/af7g21/3",
  "g19/cg19/eg14/6ff2ffeffag29/7g29/6g205/7fffffff7g11/7g10/7g17/eg155/7g160/bfdg15/bg29/",
  "bfffff7b3fffcdffeg14/e7g53/7f7fcfffff7dff7g25/bbfffffcg17/effff9fffag25/ddff7ffaff6ffb",
  "ffffffff7fffffffbfffeg17/eg13/dfdg57/4fdf6ff7g10/dfffff7fff6g13/efffefeg125/bg59/3g23/",
  "bg23/bfffffbg12/eeg15/6fffffbeg41/bffffff3fffffffff3g19/afffbg131/ccffeg23/eg31/eeffef",
  "ffffffffdg10/dffeg19/dg371/ccefeg14/befef9ceg27/beg11/bffefffdg10/dffeg53/7g31/d7ff7g2",
  "9/7g17/efffffeg31/bg29/b6fffffeg14/3g25/afffefbfffeffbbfffff8feg15/efefffbg28/efffffff",
  "feffbg20/eg169/776g41/7g11/7g10/7g17/befffbfffff7fffffcc9g15/66ff6g31/d4g11/3g16/75g29",
  "/7g68/efffffffff5g29/dfffffffff"]

/-- Packed bitset 28 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask28 : Nat := sunMask% [
  "ffbg65/bg11/bfbg33/affeg120/bg29/bfag23/afbfffffffff7fffffbfeg17/2g15/afbfffeffff7fff7",
  "g26/bg27/b7fff73fffff3fff7fffffffbdfffffffffdg12/bfbffdbfbffd3ffff7g24/bffffeg30/affff",
  "fbg17/3g19/cfffaffffeg10/7dg19/dfffcg23/efffffffcg26/aeg23/cfffff7g78/effffe7fffeeg12/",
  "eg10/eg56/7ffe7ffffeff7g11/7g10/7ffeeg204/effffeffffff6fff7g18/eg12/efeg65/7g11/dfffff",
  "ffeg43/7f7fff7dff7g45/6g23/5fffffffff7dff7g55/bg27/bfbffffffbffffbbg52/77df7g48/efffff",
  "f6fdfff6f7g15/7fff6g13/efffffeg125/3fffffffff7g47/773g23/bg23/bfffffbffffffbfffffffffd",
  "g18/bg25/affeg12/aaff6fff3ff7ffffff3fff7dg14/affdbffffdg155/cg30/eeffffeeffffffdffdg10",
  "/ecg23/dg367/ddg21/bdeg23/effeaefffefffffffaffefffdg10/dffeeg29/7g55/7g32/7dg17/dg16/3",
  "g19/bbg29/6fff7fafffffaffffffffb7affffeg18/efffffbffffffbffffff9ffdg44/efbffefffcfffff",
  "ffbfffffffffdg10/ag201/effffffffeff7g11/7ff7fffffff7g17/befffbg13/df7dg47/efffffeg55/7",
  "ffffffdffdg23/dg20/effeg20/5ffdfeffffffffeeg14/dffdfffffd"]

/-- Packed bitset 29 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask29 : Nat := sunMask% [
  "fffff6g35/5g23/5ffff34fff7affff775fffbfeffffeg10/7g13/effffff75g53/7fff77g28/dffffff77",
  "g15/deffbfffffbg20/3ff3g23/b2f6fffffffff2g10/73g11/2fffffff3ff3g15/7fff7g24/77f7f7g30/",
  "3fff753ff7ffffffffbdfffff7fff5g12/bg10/d6ffbf67g23/3ffff6g18/6ff3ffffffffaffffeeff7fff",
  "ff7f5g18/2ffffffffbfdaffbg12/7g20/3fff6fffff6g15/bf6fffffff2ff26g22/aefffffff7fffffeff",
  "fffffffeffff77g24/3g27/bg13/3fffbf7fff7g11/35ffffff3ffbfffffffdbfffff6eg52/efffffeffff",
  "ef7fff7g19/7fff6ffffff67f7fffeg160/77ffffffff67g12/efffff67fff7ffffff6g12/eg16/6fffffe",
  "g68/bg62/6efffefdg22/7ffff6g18/6g11/6eg10/7fffffecfffffdfff6ffffffedg15/efffffffff3g20",
  "/bff3ffffffeg13/eff72ff7fffff3ff7fffffffbfff7fbg17/abfbffaffbffbffbffffffff3ff33g19/3b",
  "f3fffff777g24/7dff777g11/bbfbffffff3g13/b9fbbfbg125/7fffffffff7g19/7ffff5fffffdg16/773",
  "fffffbg17/bfffffffff7g13/bfffffbffffdg30/3ff3ffffffedg16/ae6ffff6ffffffaff7afffff37g10",
  "/3dffffffaffbffaffffdbffffdg607/dffbg19/35g22/eff72e2efff6g12/bfffbdfffffff5ff6cffffff",
  "31fffffaffbffffffffeff66g27/7f6ffff6g20/6g32/77fffffff7g16/66ff6ffff73g19/31fff4g18/ef",
  "ffaff4fff5f0fff4fbffaf3fff37affffeg12/6ff7g15/afbfeg35/dg19/efffcg15/bfffffbfefffffeff",
  "fffffbfbg134/7ffff7g24/bbfffffffffeg12/7ff3ff7ffffeb7fff6fff7ff7ffff7g11/7ffffff7ff7ff",
  "bbfbffbffffeg10/7g29/6dg15/beefffffefffffffff7fffff77dfffbg17/3g15/7g29/7f7ffffffeg26/",
  "6ffeg10/7fffeffffffffeg10/7g14/"]

/-- Packed bitset 30 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask30 : Nat := sunMask% [
  "g41/dg23/dffffbffff7fffff77dg159/bg66/6g10/7g12/6g55/77fff7g30/7fff777ff7fffffffffdfff",
  "ffffffdg23/d7ffbf77g23/3ffff6g30/bffffffff7fffff7g29/bffag36/3fff6fffff7g25/2ffe6g22/a",
  "eg23/eg185/ef7fff7g19/7g17/eg160/77ffffffff6g19/77fff7ffffff6g12/eg154/7ffffffdg22/7ff",
  "ff6g31/eg17/cfffffdfff6g23/efffffffff3g20/bfffffffffeg20/7fffff3ff7g11/7g25/affbffbg24",
  "5/7fffffffff7g19/7ffff7g24/3fffffbg17/bg23/bfffffbg35/3g29/7ffffeffffffbff7g18/3dg18/b",
  "ffffdg610/bg19/bg29/befffeg16/bdg10/ecg13/affbg12/7g34/6g20/6g33/7g54/31fff4g25/4fff5f",
  "0fff6fbffffffff77fffffeg31/bfbg57/efffcg15/bfffffbfefffffeg144/7g59/7ffffeb7fff6fff7g1",
  "9/7g13/bfbffbffffeg10/7g54/efffffffff7fffff77ffffbg33/7g29/7g53/eg34/"]

/-- Packed bitset 31 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask31 : Nat := sunMask% [
  "fffffeg70/eg12/effffeg24/efffffffdg87/dg24/effffffffbg20/bffbg23/bffeg33/eg10/bg85/dg1",
  "3/dfffffffffdg23/deffbfeg24/bffffeg21/bffffffffag16/dg27/bfdaffbg33/bg25/bg36/aeg13/ef",
  "ffffffffeg30/bg41/bg32/bfffffffdbfffffeg279/eg19/eg24/eg22/eg68/bg63/efffeg29/eg31/eg1",
  "7/efffffffffeg23/eg30/bfffffffffeg17/bg19/bg24/bffffag41/bbg35/dg40/b9ffffbg160/dfffff",
  "dg18/bfffffbg17/bg29/bffffdg30/bffbfffffffdg16/bg13/bfffbfffffbg12/dfffffffffbffafffff",
  "bg635/bg29/aeg16/bffffdfffffffdffedfffffff9fffffag11/effeeg114/efffeg26/dfffcg25/dfffd",
  "f9fffdfbffafbfffbfaffffeg31/bfffeg59/cg23/efffffefffffffbg166/bbg25/bfffffffebg41/bbfb",
  "ffbg45/edg23/eg17/dg103/eg17/eg34/"]

/-- Packed bitset 32 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask32 : Nat := sunMask% [
  "g75/7ffffff7ffffbfeffffeg24/eg129/bg23/3g47/77g11/6g26/7fff7g24/77f7f7g30/3ffff73ff7ff",
  "ffffffbdfffffffffdg12/bg10/d7ffbf77g23/3ffff6g30/affffffff7fffff7g29/bfdaffbg33/3fff6f",
  "ffff7g25/6fff7g22/aeg23/effff77g24/7g41/7g21/75g17/dg71/efffff7g19/7fff6g174/77fffffff",
  "f67g18/eg11/6g12/eg22/eg131/7ffffffdg22/7ffff6g30/eeg16/ecfffffdfff6g23/efffffffff7g20",
  "/bff7ffffffeg20/7fffff7g14/7g25/afffffbg35/3bfffffffff7g24/7dfff77g11/bbg22/b9ffffbg12",
  "5/7fffffffff7g19/7ffff7g24/3fffffbg17/bfffffffff7g19/bg35/3ffbfffffffdg30/bg21/3dg12/a",
  "ffffdbffffdg630/bdg28/aeg21/dfffffffdffedg29/7g34/6g53/77g54/31fff4g25/4fff5f0fff7fbff",
  "ffffff77fffffeg31/bg59/efffcg23/efffffeg185/eg18/7ffffeb7fff7fff7fffffff7g11/7g12/bbfb",
  "ffbg15/7g54/efffffffff7fffff77ffffbg33/7g29/7f7g51/eg34/"]

/-- Packed bitset 33 in the quad geo6r07pos x certificate. -/
noncomputable def certificateQuadGeo6R07PosXMask33 : Nat := sunMask% [
  "g41/5g23/5ffffb7fff7fffff775g43/dg53/7ffff7g62/bg47/b7g11/6g10/77g11/6g56/7fff7g30/7ff",
  "f757ff7fffffffffdfffffffffdg23/d7ffbf77g28/6g18/7ff3ffffffffaffffefff7fffff7g29/bffag3",
  "6/7fff6fffff6g15/bf7fffffff2ffe6g22/aeg13/efffffffffeg185/ef7fff7g19/7g179/7ffffffff67",
  "g18/67fff7g19/eg22/eg68/bg97/6g30/6eg10/7fffffeefffffffff6g23/eg40/eg16/7aff7fffff7ff7",
  "fffffffbfff7g25/ag261/7g24/5fffffdg17/73fffffbg17/bfffffffff7g19/bg63/af6g11/bg21/3g13",
  "/afffffbg665/aeg21/dg10/edg13/ag14/77g29/eg59/7g24/77ff7g26/1fff4g25/5fff5f1fff4fbffff",
  "7fff77fffffeg31/bg59/efffcg23/efffffeg144/7g30/bg25/3ff7ffffebffffefff7ff7ffff7g11/7g1",
  "3/bfbffbffffeg10/7g29/6dg15/beffffffefffffffff7fffff77ffffbg33/7g29/7g35/6g17/eg34/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R07PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R07PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R07PosXMask2
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R07PosXMask3
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := certificateQuadGeo6R07PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo6R07PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo6R07PosXMask6
private noncomputable def m9 : Nat := certificateQuadGeo6R07PosXMask7
private noncomputable def m10 : Nat := certificateQuadGeo6R07PosXMask8
private noncomputable def m11 : Nat := certificateQuadGeo6R07PosXMask9
private noncomputable def m12 : Nat := (sunMask% ["g3600/"])
private noncomputable def m13 : Nat := certificateQuadGeo6R07PosXMask10
private noncomputable def m14 : Nat := certificateQuadGeo6R07PosXMask11
private noncomputable def m15 : Nat := certificateQuadGeo6R07PosXMask12
private noncomputable def m16 : Nat := certificateQuadGeo6R07PosXMask13
private noncomputable def m17 : Nat := certificateQuadGeo6R07PosXMask14
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := certificateQuadGeo6R07PosXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo6R07PosXMask16
private noncomputable def m20 : Nat := (sunMask% ["g3600/"])
private noncomputable def m21 : Nat := (sunMask% ["g3600/"])
private noncomputable def m22 : Nat := (sunMask% ["g3600/"])
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := certificateQuadGeo6R07PosXMask17
private noncomputable def m24c0 : Nat := certificateQuadGeo6R07PosXMask18
private noncomputable def m25 : Nat := certificateQuadGeo6R07PosXMask19
private noncomputable def m26 : Nat := certificateQuadGeo6R07PosXMask20
private noncomputable def m27 : Nat := certificateQuadGeo6R07PosXMask21
private noncomputable def m28 : Nat := certificateQuadGeo6R07PosXMask22
private noncomputable def m29 : Nat := certificateQuadGeo6R07PosXMask23
private noncomputable def m30 : Nat := certificateQuadGeo6R07PosXMask24
private noncomputable def m31 : Nat := (sunMask% ["g3600/"])
private noncomputable def m32 : Nat := (sunMask% ["g3600/"])
private noncomputable def m33 : Nat := (sunMask% ["g3600/"])
private noncomputable def m34 : Nat := certificateQuadGeo6R07PosXMask25
private noncomputable def m35 : Nat := certificateQuadGeo6R07PosXMask26
private noncomputable def m36 : Nat := certificateQuadGeo6R07PosXMask27
private noncomputable def m37 : Nat := (sunMask% ["g3600/"])
private noncomputable def m38 : Nat := (sunMask% ["g3600/"])
private noncomputable def m39 : Nat := certificateQuadGeo6R07PosXMask28
private noncomputable def m40 : Nat := certificateQuadGeo6R07PosXMask29
private noncomputable def m41 : Nat := certificateQuadGeo6R07PosXMask30
private noncomputable def m42 : Nat := certificateQuadGeo6R07PosXMask31
private noncomputable def m43 : Nat := certificateQuadGeo6R07PosXMask32
private noncomputable def m44 : Nat := certificateQuadGeo6R07PosXMask33

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 35268, 60, 34155, 27589, 22569, 50695, 164241, 9198, 134807, 103804, 75797, 31004, 114052,
    100676, 100724, 48186, 50901, 214811, 29895, 49484, 209095, 83102, 214868, 99542, 102525, 277,
    214892, 53973, 219485, 29870, 86262, 439, 214905, 214848, 85879, 55103, 172719, 214975,
    267312, 27793, 164364, 63755, 252300, 83172, 214917, 55150, 63536, 215065, 146742, 55176,
    52759, 599, 215033, 109619, 144439, 214947, 63675, 37886, 265800, 120532, 64742, 56190, 91911,
    38757, 215098, 23914, 31356, 155249, 88867, 51280, 144012, 196726, 215114, 38708, 136216,
    87097, 162703, 258523, 155070, 146843, 249271, 10517, 173162, 31402, 215129, 104935, 164482,
    164626, 10482, 237906, 49906, 191596, 89336, 1417, 23046, 170380, 31454, 86675, 64419, 246978,
    23453, 215149, 41363, 215162, 76356, 175462, 64200, 85893, 64552, 76752, 120599, 99620, 55657,
    104414, 10610, 63762, 30133, 10674, 203572, 23511, 32166, 215178, 64701, 249236, 127984,
    31812, 54044, 55601, 55993, 135059, 221778, 31302, 215605, 80829, 65054, 215268, 215285,
    28857, 215632, 91948, 195289, 192088, 56773, 195414, 131851, 86071, 215667, 209199, 162528,
    121154, 159369, 65625, 323547, 111166, 48497, 219954, 321794, 98815, 118021, 185479, 114308,
    42064, 215417, 188752, 80664, 132222, 215619, 41436, 215648, 84135, 261476, 225099, 252692,
    1947, 152729, 76711, 56839, 215478, 185920, 155083, 2106, 152113, 166199, 165473, 242286,
    38694, 12502, 65603, 122941, 31967, 101274, 215792, 189166, 110118, 106153, 145978, 215990,
    106553, 66270, 35408, 115394, 41946, 67327, 66355, 165084, 115566, 175862, 303860, 3111,
    24912, 112987, 123314, 78810, 324674, 196254, 105088, 11155, 89618, 89712, 165220, 155647,
    207024, 215395, 318952, 309676, 64937, 30354, 2383, 185266, 215321, 86398, 91006, 221559,
    2009, 131947, 164936, 11632, 266314, 28968, 66574, 11207, 161631, 164968, 215498, 83812,
    306088, 56395, 147143, 41692, 215702, 80702, 235522, 92224, 24030, 235771, 215551, 172891,
    215340, 118049, 28299, 185938, 215381, 135184, 345597, 186207, 105310, 3589, 39435, 104027,
    215786, 39498, 43412, 226427, 232889, 271185, 211081, 106163, 93208, 58490, 215868, 166382,
    138677, 2915, 138937, 42610, 2936, 202694, 156257, 2973, 171401, 171414, 226632, 200391,
    224215, 128514, 146018, 68799, 138733, 41912, 122508, 144574, 297678, 216085, 48850, 316408,
    29252, 25820, 14903, 200950, 220340, 122643, 93311, 123257, 42970, 93349, 43707, 106793,
    122816, 89889, 34420, 77817, 67475, 138843, 90435, 67593, 99101, 215961, 34369, 88905, 164920,
    23777, 145823, 222536, 215721, 92212, 57042, 56590, 173515, 11401, 189110, 186017, 197022,
    211026, 57343, 315209, 176939, 248984, 51992, 287320, 3757, 87533, 138579, 324456, 13501,
    39048, 112726, 279761, 2911, 67848, 226472, 166835, 112748, 195374, 306210, 209337, 106260,
    41815, 243636, 25720, 48605, 237975, 216076, 39579, 156329, 138950, 121802, 133765, 115360,
    198040, 295003, 24133, 38091, 311094, 84322, 24767, 146033, 175477, 81007, 77718, 195394,
    195521, 68841, 89877, 42009, 43049, 138339, 90033, 32322, 4548, 113875, 216185, 3778, 177345,
    85671, 215833, 110188, 29155, 66918, 3882, 132060, 121766, 42816, 36442, 230727, 29295,
    170850, 303662, 159281, 347645, 309575, 267692, 325938, 186359, 113096, 190394, 282409,
    115964, 223815, 238530, 236020, 43956, 94518, 148564, 216409, 159937, 233166, 237367, 216442,
    223867, 349378, 69628, 216476, 167009, 174037, 216505, 184327, 171807, 16189, 336205]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [207847, 302413, 350057, 116281, 348253, 44177, 90607, 257137, 356635, 278772, 216521, 178187,
    216537, 175915, 227388, 216554, 216569, 5274, 216585, 53575, 16281, 216656, 32745, 16475,
    321662, 149017, 192930, 233365, 351350, 355526, 216713, 357543, 233403, 186481, 118999,
    216789, 227592, 149121, 270437, 216848, 216883, 167632, 309010, 94703, 333472, 167656, 211576,
    204331, 116865, 342382, 113240, 91277, 216906, 332039, 116889, 139859, 216944, 332383, 244628,
    186751, 217001, 268159, 362890, 304231, 71177, 300936, 309025, 349985, 186972, 337056, 103211,
    270533, 361627, 357767, 71378, 289135, 95376, 358422, 239000, 270636, 329475, 268311, 190755,
    242439, 228188, 193418, 6564, 362910, 276768, 144617, 217242, 193510, 17647, 259464, 327790,
    281881, 271749, 59958, 348141, 193593, 29526, 271766, 265557, 71689, 344499, 45489, 217343,
    302797, 217401, 322369, 217422, 145634, 34667, 217451, 259613, 233823, 322015, 259678, 325662,
    217472, 30667, 217514, 193763, 357843, 295635, 343263, 351515, 217558, 45816, 168127, 228526,
    189985, 217600, 30675, 349080, 217654, 217667, 72238, 217689, 337176, 146253, 355442, 239260,
    189559, 220942, 235282, 174591, 168358, 204760, 217744, 310578, 150306, 135615, 268695,
    355372, 79467, 212811, 7820, 286120, 141088, 96356, 302171, 217929, 146638, 72914, 18959,
    240662, 252114, 8074, 228977, 292253, 218122, 218137, 168941, 84979, 223153, 315890, 195898,
    73237, 340107, 91335, 187572, 284511, 52357, 218250, 305665, 187649, 340083, 313527, 258356,
    19845, 162311, 218291, 49206, 73470, 134518, 218325, 286414, 255092, 19972, 36888, 276176,
    73480, 334156, 47132, 141681, 218339, 218357, 218374, 90848, 97184, 218495, 284082, 218512,
    169210, 61747, 54745, 8895, 218553, 218604, 29643, 53830, 88132, 74159, 255330, 203085, 62402,
    117287, 230524, 282461, 214217, 62416, 218842, 218848, 97657, 318033, 345371, 213355, 62466,
    345613, 184508, 282763, 294651, 218896, 200679, 239900, 281234, 102086, 314848, 218960,
    102104, 205501, 108698, 219018, 219027, 269741, 318644, 357781, 213482, 275627, 266897,
    126647, 199766, 359844, 130939, 21568, 316062, 184976, 352036, 113563, 173020, 219241, 334599,
    209968, 172652, 327510, 111025, 142796, 300599, 75122, 219286, 183781, 308606, 357314, 269851,
    219299, 323380, 176247, 126900, 133954, 279663, 219328, 113714, 270914, 229942, 210740, 98380,
    219386, 353305]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [257015, 9099, 75394, 80209, 52518, 219398, 127019, 27486, 48195, 102354, 40807, 175, 98414,
    52718, 54848, 91454, 34211, 83084, 127267, 219437, 40301, 22626, 91470, 129867, 9205, 27931,
    52935, 75609, 9331, 9505, 240, 82154, 75984, 91433, 383, 201529, 48303, 55070, 391, 50874,
    29954, 99636, 111536, 23019, 256862, 22653, 54970, 164434, 188627, 27616, 80296, 338648,
    104150, 63628, 272451, 75692, 127560, 9892, 215072, 111128, 30003, 127975, 173146, 9364,
    89916, 120733, 87372, 55599, 112224, 89534, 119577, 117815, 224948, 173079, 183020, 51031,
    10755, 63346, 32186, 55765, 64521, 219569, 52962, 89432, 88451, 173089, 55397, 80521, 40415,
    104442, 160937, 120423, 266020, 236606, 219667, 83371, 144703, 219610, 28168, 185148, 42117,
    120242, 56199, 104526, 127684, 51143, 99698, 164724, 170389, 219526, 206003, 76497, 219548,
    35387, 83481, 10944, 92039, 50340, 170561, 219999, 143186, 77166, 240893, 28052, 55787, 23350,
    219706, 129556, 219626, 80426, 1263, 160499, 56038, 153582, 188689, 10050, 88678, 164641,
    76145, 100788, 65013, 197797, 89939, 159024, 1835, 65275, 220025, 57741, 190120, 14547, 3657,
    159239, 13444, 127671, 87591, 165897, 159657, 164699, 136960, 98516, 28155, 101101, 39138,
    104961, 10254, 100920, 249227, 1163, 170516, 263230, 64721, 64783, 219945, 77969, 48495,
    49665, 243249, 164863, 290934, 152747, 41542, 12129, 241549, 53103, 23637, 25154, 145857,
    196284, 322027, 236747, 56862, 92173, 65909, 138023, 57810, 65979, 56494, 191843, 183629,
    252833, 243509, 131975, 323261, 11975, 66752, 82652, 222549, 235075, 155113, 352712, 106089,
    13414, 195451, 138166, 300652, 67720, 58809, 93178, 67778, 258684, 220188, 198278, 119257,
    135291, 2980, 54176, 121746, 78480, 29219, 289156, 220271, 220280, 153205, 110280, 131227,
    118392, 88775, 67200, 92491, 91142, 32089, 132594, 30298, 224486, 67577, 104387, 63943, 80778,
    10166, 30057, 83388, 225705, 111263, 85449, 219983, 24329, 42043, 295084, 256241, 287310,
    83760, 240323, 103837, 56816, 77357, 3476, 197958, 65445, 51250, 30245, 2705, 51845, 53123,
    112144, 11277, 28244, 278839, 206378, 240339, 315186, 121547, 143159, 42323, 252767, 165567,
    92866, 115173, 58201, 4456, 223667, 240405, 32356, 58399, 114562, 271315, 165576, 3809, 58891,
    15442, 52617, 222476, 221838, 177502, 177511, 138619, 209139, 87322, 105514, 220211, 219852,
    123023, 225157, 224368, 12735, 198331, 77602, 132508, 93241, 48883, 165801, 226669, 173931,
    33799, 84310, 173597, 13845, 220329, 341880, 13923, 156491, 105706, 123291, 115534, 189954,
    43726, 52140, 68429, 128604, 220381, 290424, 115620, 129725, 220393, 12969, 321676, 222713,
    296495, 156998, 339851, 101921, 327617, 270368, 315268, 346798, 111403, 306421, 216682,
    216693, 149075, 220528, 267972, 227802, 362926, 157185, 233441, 247826, 208303, 186935,
    341547, 360568, 291904, 349976, 324897, 17521, 17560, 45533, 298246, 220815, 276988, 290715,
    7267, 276992, 95607, 328887, 273707, 82940, 273721, 289732, 245140, 297028, 124474, 214256,
    362942, 350254, 362945, 96518, 331073, 350446, 168843, 330779, 125416, 229015, 280932, 221094,
    310260, 150837, 224725, 229224, 162500, 141736, 221178, 130800, 97301, 221226, 128991, 224747,
    303736, 74688, 74713, 80014, 362587, 221334, 272784, 142903, 293117, 221433]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9058]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [75384, 47, 75429, 29835, 27453, 29880, 37562, 37297, 136145, 91401, 98434, 27676, 63508,
    127054, 55028, 1304, 80304, 10902, 729, 99604, 40348, 127092, 117777, 130021, 64012, 104950,
    102402, 192298, 248966, 143213, 270954, 93093, 68073, 9149, 63210, 1117, 252664, 22887,
    266923, 10214, 37618, 38183, 154082, 170532, 3247, 102587, 113851, 311112, 154161, 166016,
    252716, 137498, 30407, 57918, 147925, 105319, 14621, 202622, 338077, 78461, 225055, 122562,
    283540, 125541, 352936, 255572, 234794, 54554]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [9058]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [75385, 90904, 27459, 29835, 27453, 261389, 127, 75429, 75457, 127054, 98399, 37562, 136145,
    31087, 34173, 318455, 91476, 10902, 48150, 40328, 64354, 729, 9149, 164319, 158870, 127092,
    117777, 170988, 10093, 222523, 93093, 52090, 163668, 37855, 111534, 9501, 172731, 104950,
    155273, 10214, 37618, 50303, 113851, 166002, 221968, 252716, 262317, 146471, 30407, 56520,
    170745, 147925, 92370, 338077, 3067, 78636, 243398, 77925, 105895, 16488, 153072, 222099,
    125541, 194928, 109048]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 75384, 27453, 126977, 222149, 27526, 82100, 48195, 235485, 127128, 91401, 55070, 9505,
    55073, 98434, 75984, 75609, 31571, 172720, 55332, 35519, 27616, 48150, 117777, 201529, 257,
    460, 22626, 163219, 9754, 209110, 30948, 338648, 146668, 91617, 75688, 63628, 91604, 226077,
    215072, 51031, 41229, 222191, 63210, 80521, 134108, 102402, 127975, 164719, 63977, 114149,
    119577, 88451, 10958, 55397, 9314, 38570, 87372, 111128, 104508, 28092, 129867, 158870, 51663,
    53036, 56094, 86892, 214249, 175580, 83481, 64012, 80304, 10423, 112224, 164667, 28384,
    160937, 129556, 164724, 37618, 1317, 10902, 111988, 80502, 117842, 237984, 159657, 40415,
    22840, 248900, 64506, 197797, 41621, 303266, 66752, 222549, 106089, 270954, 201671, 93104,
    78358, 202622, 156203, 24084, 32050, 110280, 165897, 138328, 1117, 104387, 252664, 22887,
    104961, 23350, 76038, 10848, 10214, 103519, 23125, 76145, 197781, 65013, 3247, 117890, 206720,
    51744, 87005, 1835, 81189, 207106, 135079, 3428, 230019, 121050, 163233, 65979, 34553, 112144,
    172760, 66828, 147925, 39416, 143213, 43437, 67712, 58793, 58811, 219852, 67040, 90297,
    222335, 147709, 77602, 290966, 32089, 132594, 68429, 43023, 105828, 68909, 1336, 89327, 63943,
    28052, 80778, 171004, 226163, 48461, 249227, 222239, 80426, 160499, 202454, 154082, 102587,
    159053, 113851, 170423, 311112, 92593, 154161, 112320, 64893, 43108, 226521, 11542, 2318,
    87137, 279800, 80875, 137417, 12128, 185225, 236197, 11609, 3411, 232046, 170452, 303289,
    77357, 222037, 166150, 39251, 80673, 196800, 220070, 197958, 56494, 51847, 53123, 28244,
    206356, 240339, 315186, 121547, 84157, 143159, 42323, 11941, 323261, 197884, 35795, 14390,
    153337, 190293, 110141, 57403, 58399, 159258, 68073, 66152, 123023, 222489, 225055, 4147,
    148176, 156378, 236792, 29369, 135373, 67577, 220393, 156912, 253576, 163174, 159888, 222713,
    289044, 222745, 139434, 70108, 70147, 149374, 32838, 362961, 268180, 146116, 341239, 312280,
    238907, 239013, 291905, 326689, 351601, 84798, 232242, 301775, 343185, 280535, 290715, 328939,
    46041, 297028, 283540, 104059, 217863, 248274, 204877, 72819, 79639, 362942, 294360, 234096,
    319655, 96518, 331073, 312490, 19446, 306877, 339522, 130191, 280932, 125541, 54504, 19722,
    298942, 218398, 229224, 234249, 281024, 229236, 221176, 345296, 213242, 151115, 274327,
    336011, 223295, 250141, 21005, 180619, 255406, 80014, 74730, 136010, 130963, 279639, 224828,
    299504, 234794, 176257, 118866, 230613, 63086]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [29835, 127019, 37297, 37276, 9149, 27486, 127054, 52718, 175, 40807, 91345, 22653, 9099, 27789,
    111536, 99636, 137182, 75630, 27676, 82093, 52935, 623, 219437, 120733, 127092, 83239, 266923,
    64521, 183020, 54848, 214701, 9364, 40328, 9892, 120242, 89916, 76268, 100788, 173079, 50340,
    3465, 58201, 87591, 101079, 104526, 120330, 51143, 1263, 63827, 81067, 188689, 170389, 173146,
    38183, 64783, 145882, 224463, 131975, 4492, 352712, 159239, 300644, 135290, 54176, 127671,
    52090, 43726, 224486, 28356, 164699, 127560, 55950, 28147, 203231, 127684, 114342, 64625,
    32186, 111144, 164641, 236606, 64721, 219945, 89939, 219983, 164863, 207062, 226277, 67600,
    31549, 220025, 236747, 137498, 138023, 3476, 134977, 191605, 109950, 121104, 223667, 216168,
    32373, 29219, 121833, 131227, 133793, 67394, 290424, 12969, 100133, 101921, 216682, 6043,
    285788, 71317, 276988, 7267, 289732, 359135, 60909, 240677, 350446, 330779, 194405, 323186,
    260193, 246583, 194928, 113694]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [88353, 246882, 29835, 37297, 127054, 37276, 102355, 27789, 22336, 54834, 312, 119983, 109970,
    55462, 82093, 127092, 9708, 111067, 89709, 387, 22735, 161559, 38183, 41164, 214701, 75630,
    214992, 91640, 155266, 64625, 223597, 33686, 10925, 219709, 10207, 230675, 127454, 64173,
    76652, 64783, 50340, 121104, 190274, 29242, 131227, 22399, 76545, 82315, 104526, 120330,
    81067, 83456, 49975, 41421, 238031, 226277, 161286, 67600, 144261, 144325, 270280, 170750,
    101585, 11323, 137822, 176864, 92322, 138119, 101730, 159239, 36047, 137893, 52090, 53238,
    209214, 14049, 216682, 26088, 5622, 348289, 237820, 239034, 204519, 306049, 95979, 143871,
    143898, 246583, 142903]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [88353, 246882, 37297, 52718, 40807, 37276, 54834, 312, 22336, 109532, 52935, 196774, 22735,
    111536, 82093, 112318, 161559, 10925, 9099, 214701, 76652, 38183, 75630, 80321, 27676, 55012,
    120733, 1304, 247022, 33686, 54850, 131719, 91652, 98516, 64173, 76268, 89709, 224057, 50340,
    25154, 24395, 224463, 58201, 4492, 224376, 121833, 87591, 224037, 89916, 203231, 91679,
    155266, 230675, 64028, 100961, 127454, 81067, 188689, 64521, 226277, 161286, 220035, 270284,
    129608, 170750, 176864, 352712, 190274, 51509, 159239, 36045, 98747, 93178, 135290, 54176,
    67394, 106861, 143551, 204488, 204519, 220821, 280480, 314055, 276988, 298345, 341352, 307275,
    97627, 142122, 234538, 203096, 352801, 246583, 194858]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [29835, 127019, 9149, 37562, 22336, 102355, 75457, 27486, 52718, 127054, 75745, 175, 254, 91345,
    22653, 111536, 9099, 27789, 514, 75630, 82095, 137182, 55462, 623, 219569, 109970, 219437,
    127092, 64521, 28755, 183020, 31645, 214701, 9364, 40328, 83239, 91640, 120242, 224197, 83456,
    38183, 10739, 41166, 120694, 58201, 352712, 190274, 160589, 28704, 89916, 104526, 120330,
    188689, 170389, 100788, 41332, 64783, 219738, 153182, 300644, 78491, 29242, 127671, 137893,
    52090, 224179, 209214, 85867, 127560, 130293, 28147, 127684, 114343, 111966, 63827, 76268,
    10050, 10925, 237878, 238005, 219983, 303244, 1931, 137498, 138023, 3476, 271137, 78182,
    114333, 191605, 109950, 121104, 102225, 176567, 92412, 36047, 105450, 3046, 121833, 68195,
    53238, 155979, 122562, 133793, 221647, 67394, 290424, 58640, 12969, 43892, 333762, 204073,
    101921, 216682, 237820, 224255, 332392, 359135, 283745, 354497, 240677, 323186, 260193,
    281202, 344986, 142903, 293141]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9058]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [75384, 27453, 27459, 257015, 9099, 52518, 29835, 9149, 127019, 27486, 37562, 48195, 52718, 175,
    136145, 127054, 91433, 91345, 75457, 98399, 9505, 75609, 48150, 55070, 219437, 240, 27931,
    63210, 75984, 158870, 127092, 99636, 201529, 111536, 188627, 111847, 75630, 146648, 22653,
    111128, 117777, 9501, 27616, 318455, 146668, 9754, 111534, 63628, 113779, 137182, 215072,
    129867, 219569, 41229, 10755, 40328, 28017, 51031, 80304, 89916, 37618, 183020, 109764,
    237929, 164719, 32186, 64506, 64521, 85542, 50303, 164513, 55397, 55950, 160937, 28155,
    249227, 10214, 170389, 88678, 224197, 83371, 10902, 173146, 76497, 28092, 10944, 22981, 9364,
    40415, 104387, 10166, 129556, 63977, 188689, 28755, 236606, 221465, 100788, 83481, 104316,
    86987, 137417, 220025, 190120, 3465, 243509, 109948, 176567, 147925, 235075, 352712, 106089,
    13414, 127671, 3067, 226669, 165897, 159657, 120242, 77166, 50932, 136960, 104950, 28052,
    120330, 10848, 80502, 197797, 64783, 170532, 48495, 28832, 226525, 102603, 166002, 31549,
    241549, 103973, 293833, 145882, 25257, 138023, 222527, 188944, 153178, 56494, 191605, 121104,
    131975, 165567, 132400, 66752, 192280, 4456, 43437, 240407, 300652, 67720, 15426, 159258,
    198313, 29219, 226497, 52090, 77602, 88775, 122562, 203709, 78636, 177155, 110296, 52140,
    236792, 32089, 132594, 290424, 224486, 67577, 1117, 160589, 76545, 104526, 252664, 101413,
    80778, 127684, 10050, 219610, 80614, 160958, 219983, 104817, 164877, 185463, 225746, 11609,
    219780, 3476, 30407, 196800, 220070, 197958, 51845, 53133, 28244, 11887, 121547, 192298,
    248966, 159490, 32356, 110141, 202622, 338077, 201696, 209373, 123023, 225055, 112876, 68195,
    200420, 152248, 226676, 222057, 240435, 66315, 307512, 173597, 161712, 32064, 13881, 257389,
    14985, 263496, 92491, 133793, 58640, 220395, 12969, 43892, 273086, 227268, 204073, 237637,
    101921, 216682, 70212, 329151, 149098, 287687, 99185, 36642, 16923, 107616, 295427, 285788,
    208303, 362961, 71317, 267132, 359341, 132773, 334868, 298246, 332392, 7267, 328887, 124282,
    322466, 239230, 45881, 297028, 292061, 124474, 234097, 60909, 319655, 130696, 96518, 345646,
    331073, 350446, 239414, 158595, 168843, 330779, 280932, 164167, 125541, 224725, 19704, 229224,
    260193, 61921, 128991, 281202, 352779, 80014, 213568, 194928, 109048, 200044, 206183, 137132,
    142903, 293107, 176257, 293141]
private theorem eq13 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [80209, 75394, 75429, 102354, 34173, 34211, 31087, 82095, 52935, 172800, 54970, 164319, 338648,
    30041, 9331, 383, 272451, 22626, 119577, 275752, 56038, 64354, 206050, 9892, 89534, 39138,
    10093, 225705, 297400, 165260, 1835, 303244, 31899, 224463, 105895, 29954, 30003, 63943,
    101439, 23839, 155273, 40450, 1263, 164724, 10982, 82369, 206029, 64721, 219945, 49665, 65267,
    322027, 236747, 65902, 90060, 262317, 146471, 225107, 78182, 315186, 252767, 58201, 93079,
    122208, 92370, 220271, 87591, 110280, 118392, 243398, 105706, 91142, 213760, 30298, 189226,
    216693, 94882, 294220, 186935, 300972, 46156, 194254, 229015, 339522, 19681, 97301, 224996,
    205941, 360071, 22119]
private theorem eq14 : m13 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [47, 22336, 75394, 91401, 102355, 34173, 75745, 82095, 35519, 226077, 164319, 83456, 222191,
    98434, 86892, 133981, 56094, 82369, 41332, 28704, 89534, 40450, 1275, 175580, 1835, 31708,
    58201, 58793, 147984, 137893, 110280, 224179, 105895, 236127, 230668, 63943, 103519, 56038,
    206029, 154082, 49665, 154161, 303244, 303266, 34553, 78182, 114333, 57918, 315186, 252767,
    270954, 57403, 43603, 213760, 154431, 5012, 240511, 94882, 327417, 290715, 321761, 46156,
    248274, 158337, 362942, 283745, 354497, 339522, 221176, 205941, 360071, 54554]
private theorem eq15 : m13 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [47, 75394, 91401, 102354, 34173, 27676, 52935, 460, 54970, 35519, 338648, 266923, 98434, 383,
    119577, 222191, 22626, 164724, 114145, 51744, 131227, 9892, 28704, 55787, 103519, 173079,
    1835, 224463, 323261, 159239, 58793, 110280, 91142, 82154, 30003, 63943, 87372, 56038, 76145,
    154082, 3247, 49665, 170561, 247303, 65267, 56816, 322027, 236747, 78182, 57918, 315186,
    252767, 58201, 270954, 57403, 2980, 68073, 54176, 220271, 87591, 163174, 294220, 6158, 186935,
    290715, 283540, 248274, 362942, 221176, 54554]
private theorem eq16 : m13 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22336, 75394, 75429, 102355, 34173, 145392, 75745, 81, 164290, 31087, 82095, 28105, 54970,
    164319, 9331, 30041, 383, 196714, 83456, 100266, 30003, 56038, 56094, 275752, 222191, 10093,
    225893, 88853, 9892, 89534, 50277, 103519, 109970, 23177, 49620, 31899, 101594, 147984,
    224179, 215947, 225184, 105895, 29952, 230668, 85867, 101439, 100860, 23839, 155273, 40450,
    10982, 82369, 29974, 206029, 154082, 49665, 154161, 165260, 31708, 303244, 2528, 262317,
    146471, 78182, 28558, 326527, 114329, 58201, 92370, 203788, 68530, 112705, 87591, 209214,
    113900, 243394, 225935, 77739, 156520, 213760, 5012, 240511, 225954, 294220, 251348, 186935,
    327417, 300972, 46156, 158337, 283745, 354497, 194254, 339522, 19683, 237843, 327903, 334261,
    225982, 301939, 272753, 360071]
private theorem eq17 : m13 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9058]
private theorem eq18 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, -1, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [88353, 20, 47, 37276, 126977, 40787, 54834, 170065, 22424, 54850, 83084, 91401, 30977, 235485,
    22626, 9314, 82154, 214811, 49484, 224037, 75814, 9205, 35519, 22735, 29856, 172720, 86260,
    55103, 119955, 232522, 85430, 27526, 22548, 63299, 63331, 102525, 131639, 164434, 338650,
    63516, 55176, 163219, 91617, 214989, 158945, 50268, 196361, 176353, 50415, 112318, 161559,
    111988, 214249, 100904, 258523, 91751, 134885, 155070, 98434, 64618, 223558, 117842, 80521,
    51663, 85867, 203231, 89709, 131719, 64012, 31807, 104387, 114342, 248900, 127454, 202454,
    81067, 1304, 114149, 104414, 91679, 64028, 76652, 24263, 222239, 64173, 88688, 82315, 100810,
    155266, 23046, 230675, 37618, 38708, 171004, 54044, 31454, 28384, 101412, 22887, 99620, 10214,
    87099, 103441, 63979, 41391, 41327, 197781, 80602, 232646, 215601, 88970, 160553, 65625,
    207024, 102824, 185479, 114314, 41542, 80875, 284161, 215619, 92693, 93629, 12248, 57740,
    308625, 131843, 136995, 11323, 28281, 11401, 35795, 120532, 89327, 252664, 56190, 89939,
    113851, 165200, 219964, 232584, 92593, 155623, 170440, 226243, 210623, 215395, 207070, 226277,
    147217, 165992, 51744, 215268, 184903, 54642, 11542, 132208, 256241, 143180, 171134, 56773,
    128062, 207224, 207106, 135079, 85420, 53133, 130340, 170750, 100017, 121154, 143159, 197746,
    213789, 35988, 176864, 2736, 3628, 136751, 93104, 112472, 3698, 36045, 250541, 249489, 177552,
    3882, 49644, 328077, 221846, 249512, 115317, 177363, 106347, 134314, 171492, 224376, 222335,
    35408, 102993, 237335, 132183, 130139, 138349, 106861, 12969, 104442, 160499, 111263, 89927,
    160959, 164863, 43108, 138007, 161286, 185463, 232607, 42064, 147074, 209152, 102617, 78093,
    243416, 131828, 171180, 163128, 112144, 215330, 242286, 129641, 191344, 88487, 43287, 267386,
    32351, 4386, 93701, 102225, 222563, 87484, 153792, 226563, 232735, 233007, 128311, 51509,
    43454, 105350, 190293, 58811, 248984, 232889, 145982, 101314, 138579, 184250, 106209, 202684,
    48748, 29144, 219825, 195360, 306210, 121692, 278718, 166882, 135290, 147654, 223742, 138267,
    230118, 232912, 238158, 42754, 170467, 148176, 67363, 276366, 25934, 143431, 30558, 25023,
    82472, 59132, 114978, 138843, 118467, 324674, 4362, 134211, 15161, 31856, 226327, 232710,
    185713, 67801, 37425, 122998, 177502, 110180, 58473, 223710, 115277, 209337, 84275, 267509,
    4662, 289214, 253261, 121746, 4147, 131227, 122830, 203463, 165939, 220393, 68909, 321672,
    78930, 253576, 251890, 186335, 43892, 323417, 4967, 333762, 282409, 115964, 161957, 238530,
    358834, 5051, 156998, 236020, 161986, 190454, 100133, 216430, 339192, 233219, 216442, 49028,
    167037, 349903, 69753, 204125, 204132, 315262, 338219, 328793, 313073, 44147, 339234, 297895,
    356627, 253740, 350076, 265528, 332360, 346715, 148892, 220437, 201798, 110587, 325970, 70157,
    233365, 171893, 70270, 233386, 198643, 233401, 139788, 5700, 16955, 175501, 216940, 163779,
    178600, 36672, 221670, 44703, 214633, 198771, 332636, 178632, 113311, 278636, 6066, 274592,
    95230, 128749, 268172, 143551, 356685, 350182, 204488, 209601, 270575, 241609, 249811, 270636,
    95447, 228173, 217149, 59794, 95459, 211228, 233587, 264237, 220637, 359344, 346925, 261339,
    214060, 17560, 341764, 59855, 6792, 233686, 230195, 327790, 311210, 220713, 228305, 350621,
    7026, 233755, 220773, 134697, 233769, 225405, 354930, 351601, 223017, 45588, 322413, 140418,
    232252, 280535, 161495, 124116, 259709, 26476, 278208, 341969, 174591, 268560, 230766, 46128]
private theorem eq19c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [7568, 310059, 349573, 329544, 214205, 145782, 39865, 163035, 301821, 81857, 79459, 233866,
    322664, 246273, 142049, 143871, 234447, 282461, 218825, 74224, 142122, 234538, 234549, 206572,
    74324, 234588, 234602, 182823, 234611, 21005, 110878, 169394, 85094, 311400, 62625, 205501,
    316679, 270907, 262650, 234643, 205916, 272199, 180687, 62696, 21267, 353220, 175153, 328132,
    151528, 117417, 27190, 47622, 52685, 357166, 80014, 224161, 130236, 234703, 151660, 234719,
    151741, 362756, 180999, 223402, 234758, 194858, 234768, 191248, 29755, 144104, 323380, 325474,
    126774, 136871, 126900, 256104, 142944, 48076, 234794, 118857, 102505, 230613]
private theorem eq19c450 : m19c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1, 1)
  c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, 1, -1) (0, 1, 1) (c19c0
  ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat := [9058]
private theorem eq20 : m19 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, 3, -1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [9058]
private theorem eq21 : m19 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, 1, -3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [9058]
private theorem eq22 : m19 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, 3, -3) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [9058]
private theorem eq23 : m19 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, 1, -1) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [29835, 257015, 22321, 40284, 22307, 22336, 27486, 102355, 75601, 22571, 219437, 127054, 129395,
    222149, 232522, 214816, 40918, 127092, 75688, 146648, 277, 75630, 27698, 100697, 75667,
    158870, 29856, 439, 27616, 225686, 86260, 113779, 387, 154038, 91597, 146668, 209110, 230668,
    9754, 137207, 63618, 267320, 225668, 51102, 172719, 170044, 215053, 55176, 271064, 111093,
    90957, 170176, 252292, 163219, 91565, 91580, 91640, 221776, 111128, 10045, 23282, 50932,
    28135, 104950, 160937, 28054, 1145, 10848, 249227, 10207, 222192, 76545, 28384, 10214, 80502,
    111079, 77166, 64506, 133981, 85557, 35690, 38570, 80304, 82315, 164667, 215187, 34491,
    235949, 55452, 183825, 31528, 82369, 56176, 54005, 10682, 104257, 314631, 129506, 183853,
    10610, 64707, 28147, 37893, 30133, 56094, 23177, 263240, 35376, 83456, 231726, 41219, 222191,
    10783, 120231, 172826, 83629, 41166, 85867, 104446, 10423, 170516, 85542, 35623, 89364,
    120498, 237878, 246978, 10517, 237929, 22981, 51107, 89563, 76126, 83573, 213685, 175580,
    41332, 10958, 237910, 40415, 103519, 112097, 29998, 80778, 215141, 1547, 136914, 135007,
    28244, 121104, 43229, 165515, 11401, 236245, 57942, 65013, 323547, 154111, 203323, 215258,
    1761, 154161, 147034, 238031, 28832, 215270, 209235, 91948, 192088, 11609, 144261, 56308,
    195414, 131947, 222527, 39249, 65979, 102925, 51250, 51845, 11323, 112369, 197884, 170752,
    49973, 41421, 92028, 311112, 93549, 43108, 51744, 309676, 104649, 117970, 152747, 171085,
    225746, 144864, 30354, 28214, 41621, 147251, 56839, 203859, 76943, 92173, 222039, 175684,
    23777, 238057, 11207, 138023, 241569, 130458, 231743, 153182, 163233, 271137, 56444, 103858,
    78182, 114333, 206356, 317091, 191605, 221612, 84157, 42342, 172760, 133665, 234998, 235789,
    137401, 115169, 222549, 66828, 147984, 209373, 198313, 219865, 3046, 224179, 156443, 226957,
    215947, 36101, 78717, 15542, 89903, 50043, 235855, 129725, 67577, 238005, 92039, 114180,
    225712, 349946, 222336, 231197, 38786, 287310, 102861, 82272, 267347, 241665, 219780, 191828,
    322978, 121210, 131986, 102935, 215733, 25503, 128231, 206436, 222368, 227007, 207278, 247506,
    128254, 147539, 145003, 147382, 276213, 58142, 156174, 14390, 207167, 138119, 159490, 51922,
    110048, 133758, 105382, 147654, 128502, 287278, 195502, 42674, 25752, 293972, 198020, 238144,
    4137, 198040, 53238, 290974, 209214, 175608, 39628, 25783, 225935, 24787, 175477, 105668,
    38136, 166508, 200966, 68826, 138822, 67363, 29369, 130573, 185819, 174007, 154431, 290426,
    42009, 302618, 138843, 2106, 235754, 260801, 33745, 156564, 198166, 176824, 93657, 81360,
    185635, 240382, 203246, 103570, 122899, 92996, 13252, 159133, 152140, 164058, 77528, 185999,
    185658, 85487, 82652, 270954, 215792, 100412, 147937, 243585, 203788, 67712, 58793, 176933,
    58809, 36367, 25638, 221824, 138244, 221846, 232767, 42550, 138660, 210875, 58528, 25720,
    3970, 171467, 52851, 132106, 78491, 105565, 52090, 77602, 186277, 243713, 177633, 93241,
    100053, 309720, 270215, 82686, 34030, 78636, 66315, 90334, 32064, 143427, 43023, 67475, 68469,
    25975, 78810, 51330, 249441, 235043, 128204, 181690, 153484, 136733, 112564, 226890, 135236,
    110118, 83884, 3778, 87533, 118293, 102249, 32410, 106209, 24593, 37425, 3853, 93898, 195360,
    223631, 138236, 106260, 166382, 94215, 152205, 87301, 105534, 230106, 323614, 156376, 198053,
    226669, 77739, 238265, 4231, 207539, 160751, 222620, 156720, 238323, 238336, 296453, 163689]
private theorem eq24c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [222638, 156827, 253521, 148417, 238384, 192533, 238406, 294046, 183930, 177665, 238435, 211108,
    341038, 94374, 265819, 238480, 139130, 159839, 181928, 192571, 345745, 139184, 334734, 203986,
    333406, 222698, 222715, 103047, 333762, 5012, 362990, 235215, 94518, 340260, 272373, 273078,
    116054, 15915, 238553, 204073, 101921, 113118, 189292, 216430, 358621, 315223, 238630, 223880,
    201798, 233337, 162855, 216682, 319405, 116618, 348289, 178256, 279143, 233401, 139788,
    336211, 267924, 225954, 178361, 331425, 186541, 208169, 26145, 275419, 16845, 238732, 354143,
    320842, 225269, 167677, 162042, 157138, 157153, 233424, 237455, 332039, 70563, 178600, 70584,
    309844, 94820, 302216, 178632, 237820, 311854, 162097, 123382, 232446, 298139, 319975, 244715,
    317644, 238812, 338687, 132691, 358478, 238847, 259387, 71179, 360215, 238876, 271597, 157407,
    349985, 59661, 79304, 283222, 95328, 212510, 238944, 238982, 268311, 239034, 210407, 153654,
    239056, 135531, 323117, 53665, 17853, 299902, 145092, 278206, 301761, 343185, 217451, 157779,
    352587, 362028, 289660, 30667, 329527, 358204, 232262, 124170, 157846, 353782, 239183, 270760,
    239194, 273742, 337664, 354909, 86132, 245019, 332155, 72238, 239230, 239238, 337176, 239260,
    285977, 72312, 95724, 239267, 235282, 174577, 124338, 18210, 259713, 158073, 158087, 302865,
    230237, 315664, 291964, 268580, 168397, 18303, 46220, 124416, 217804, 217816, 141085, 248274,
    356387, 158337, 362942, 361481, 158382, 256721, 354497, 319655, 125131, 81894, 96537, 354513,
    8171, 306760, 316551, 19151, 224150, 362513, 317197, 8241, 286219, 239343, 355778, 239356,
    50505, 254887, 125262, 162636, 8336, 19288, 305620, 280840, 346381, 168706, 280859, 254916,
    239391, 194230, 228981, 361294, 218076, 168792, 239395, 155000, 265608, 225874, 174751, 26733,
    239439, 317829, 8489, 239477, 322567, 339522, 230352, 350285, 323922, 133059, 239564, 197484,
    315890, 195896, 85003, 355581, 53781, 224721, 361503, 125558, 168962, 284511, 319713, 230422,
    218325, 288424, 323969, 97171, 236726, 303211, 160413, 358323, 145794, 350856, 237839, 29621,
    218581, 305007, 73682, 218604, 134797, 317928, 213257, 265668, 20311, 274990, 330073, 62120,
    73878, 344173, 117124, 250632, 269528, 199313, 126168, 130865, 239692, 231351, 107951, 239766,
    229440, 97587, 296183, 108167, 249048, 142049, 269627, 239818, 40041, 311068, 286530, 239824,
    223987, 213355, 199521, 142241, 108375, 282353, 274742, 21099, 102086, 225552, 324117, 62625,
    324305, 328986, 239925, 262913, 239980, 206777, 325457, 197524, 331149, 292852, 136857,
    223350, 133406, 126643, 359846, 151741, 108941, 310729, 180963, 353233, 305201, 314441,
    360264, 363001, 255752, 225982, 286699, 208955, 360148, 277873, 326326, 172656, 265169,
    109150, 21855, 181201, 47923, 240137, 312621, 308592, 98165, 88834, 75199, 262973, 62881,
    256072, 47980, 246828, 206183, 137132, 142903, 40763, 360884, 136871, 126884, 329739, 176257,
    270922, 343698, 175551, 109481, 75332, 281485]
private theorem eq24c450 : m24c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  c24c450 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (2, -1, 1) (0, 1, 1) (c24c0
  ++ c24c450) = m24 := (fastChain eq24c0 eq24c450)
private noncomputable def c25 : List Nat :=
  [75394, 9099, 27453, 35268, 9117, 60, 27459, 27589, 75457, 37562, 127019, 81, 80346, 31004,
    48150, 48195, 134807, 9149, 98399, 75797, 136145, 28105, 48186, 40328, 50901, 75558, 219485,
    9205, 175, 52556, 22653, 102525, 29952, 75745, 37320, 117777, 103437, 75984, 111534, 201529,
    53973, 10166, 129867, 188631, 120330, 82095, 9505, 318455, 9602, 155249, 100860, 85893, 83102,
    9501, 52759, 215098, 49486, 214905, 80454, 91911, 31088, 240169, 50241, 181304, 164421, 40450,
    109970, 55056, 214892, 225893, 599, 214947, 136216, 98576, 76222, 23046, 10982, 87097, 127584,
    960, 37863, 28704, 89534, 114343, 129556, 64521, 76497, 51031, 54594, 214992, 101413, 1275,
    188689, 28765, 64742, 49620, 109764, 31109, 1117, 104387, 120627, 215178, 1485, 85907, 275752,
    10482, 249271, 146856, 55397, 37342, 88867, 89336, 170389, 104414, 221465, 183020, 10755,
    31402, 170532, 111166, 155199, 243509, 65603, 160589, 23839, 34910, 203572, 120303, 83481,
    240208, 109648, 23453, 154082, 64783, 83645, 48495, 219983, 24030, 112144, 80941, 200912,
    215786, 106089, 220243, 225055, 127671, 152248, 203709, 113900, 177147, 159657, 23203, 252664,
    37618, 224197, 50303, 10925, 28092, 170255, 191596, 197797, 80614, 102603, 132222, 120885,
    220025, 31708, 162528, 293833, 215498, 258728, 145823, 87428, 28558, 11863, 28267, 223647,
    159219, 247211, 222358, 111205, 352712, 112722, 226472, 112786, 37465, 144723, 200391, 156329,
    3067, 137893, 122562, 316408, 226676, 25820, 211693, 173597, 24767, 200950, 170874, 317287,
    327538, 177159, 52140, 32089, 132594, 57522, 3111, 58640, 105895, 236127, 120242, 104526,
    10254, 31812, 219738, 89618, 166002, 241539, 236193, 171134, 215648, 128005, 197958, 215551,
    104767, 66604, 152996, 13135, 12535, 237299, 112558, 267536, 122033, 190250, 192263, 93675,
    267652, 226843, 222403, 235075, 104027, 68530, 215990, 43838, 200274, 43506, 2911, 93867,
    171350, 209315, 154349, 123023, 222489, 43603, 297678, 216085, 48850, 106584, 166973, 122797,
    201002, 213760, 94071, 34420, 220395, 207577, 68994, 91170, 327592, 197597, 183372, 148443,
    87724, 177891, 5026, 240511, 334439, 216822, 240550, 227788, 91277, 107633, 220589, 281528,
    94882, 59194, 247900, 240595, 265541, 160161, 145634, 332392, 145147, 239159, 295657, 297028,
    46156, 124474, 135615, 283745, 286164, 96518, 331073, 295911, 160309, 348834, 242540, 221021,
    183119, 350446, 298811, 46755, 292302, 19683, 194354, 158728, 146393, 20036, 218374, 90879,
    260193, 282726, 99437, 352909, 355815, 299113, 239753, 143870, 237843, 218879, 97659, 274373,
    219180, 241530, 21906, 117638, 325351, 98227, 205941, 360071, 279663, 213679, 293141]
private theorem eq25 : m24 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, -1, 3) (0, 1, 1) c25 =
  m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [75385, 54780, 82029, 52897, 50695, 214848, 91433, 31087, 34173, 52718, 375, 109619, 254,
    134051, 50277, 164319, 27931, 164290, 214971, 51052, 240809, 83753, 190122, 118049, 101278,
    9198, 27755, 28017, 120159, 10093, 120258, 131975, 189166, 165897, 12969, 34891, 120726,
    101439, 155273, 219577, 91743, 877, 131601, 86987, 12195, 92729, 121337, 188783, 103543,
    186135, 290655, 164968, 31899, 326527, 101594, 38694, 13186, 156189, 4456, 122208, 203420,
    92370, 112705, 243394, 123257, 51640, 156520, 92491, 290485, 295427, 140002, 124282, 286120,
    234097, 60941, 18959, 155441, 260236, 352779, 327903, 200044]
private theorem eq26 : m25 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -1, 7) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [75384, 52897, 127239, 63250, 30977, 22863, 31575, 104108, 9198, 27526, 375, 158903, 109567,
    164290, 91617, 1417, 111952, 50277, 86659, 35708, 34891, 22607, 86320, 81039, 243060, 117808,
    34828, 31645, 82251, 114128, 118049, 89200, 214975, 55601, 226163, 22840, 219658, 175427,
    175410, 236748, 103543, 290655, 101594, 13186, 63381, 120159, 63738, 203203, 120726, 101094,
    135059, 76624, 41401, 86892, 86987, 65625, 226229, 12203, 121337, 262155, 164968, 181490,
    326527, 203740, 181708, 122208, 223742, 134312, 87591, 87626, 231835, 165831, 331892, 51640,
    93349, 106734, 290485, 112987, 24956, 77126, 325938, 191392, 192613, 267819, 339934, 254749,
    162270, 158776, 155441, 260236, 108095, 180564, 182831, 288912, 209947, 200044, 62897, 230613]
private theorem eq27 : m25 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -3, 5) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [75384, 82029, 50695, 63250, 214848, 91433, 52718, 9198, 27526, 98434, 254, 215033, 109619,
    230628, 27931, 63210, 35708, 86320, 86659, 215072, 51280, 55657, 82251, 101274, 165897,
    214975, 89916, 101439, 55601, 1417, 22840, 64200, 219658, 173146, 101594, 131975, 57918,
    118049, 38694, 13432, 189166, 303860, 112987, 34891, 63381, 64701, 135059, 226163, 91743,
    131601, 86987, 65625, 105088, 261476, 120694, 164968, 326527, 278839, 203740, 258738, 4456,
    122208, 101730, 201696, 87626, 331892, 123257, 93349, 148987, 295354, 140002, 321761, 286120,
    60941, 18959, 245693, 155441, 260236, 294651, 352779, 213568, 200044, 62897, 109364, 219386]
private theorem eq28 : m25 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -1, 5) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [75385, 54780, 52897, 127239, 34173, 30977, 22863, 31087, 52718, 104108, 254, 375, 158903,
    109619, 27931, 109567, 28118, 63264, 35346, 164290, 219513, 134051, 214971, 50277, 240185,
    190122, 9198, 120159, 86320, 41401, 10093, 251648, 175427, 117808, 83753, 290655, 13186,
    63381, 120726, 101439, 101094, 91743, 131601, 86987, 226229, 12195, 121337, 188783, 262155,
    103543, 186135, 326527, 101594, 242316, 164036, 190147, 122208, 112705, 165831, 123257, 51640,
    156520, 35025, 24956, 296470, 191392, 192613, 295427, 140002, 234097, 158776, 155441, 260236,
    129029, 108095, 62897]
private theorem eq29 : m25 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -3, 7) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [37175, 75394, 22276, 27459, 164250, 91399, 80350, 22432, 48150, 31027, 30977, 27653, 9301,
    251505, 30004, 91454, 34206, 222121, 75793, 22863, 184, 127239, 136881, 91470, 129391, 160451,
    109527, 31575, 54961, 48186, 34172, 29952, 27526, 111543, 63264, 22653, 303, 37255, 201529,
    158903, 31191, 111535, 164290, 9708, 37320, 23018, 63420, 252555, 109584, 55000, 63381, 75984,
    281736, 41013, 49594, 38361, 134064, 214975, 55631, 53973, 103396, 1013, 111952, 130027,
    134590, 41401, 117808, 144696, 55056, 104145, 120330, 129423, 63399, 241193, 64742, 111988,
    38471, 38918, 114343, 76222, 64488, 86871, 1275, 80813, 219658, 114128, 252461, 175410, 33641,
    31088, 224316, 120627, 101413, 171004, 171015, 91849, 109970, 89709, 28765, 240185, 907,
    31645, 102216, 191596, 206391, 51299, 101094, 197349, 104335, 184874, 175427, 164551, 11686,
    243449, 272982, 118049, 137822, 203203, 77951, 51068, 84078, 35572, 104467, 188687, 86892,
    232549, 82251, 80614, 219759, 120694, 90093, 247362, 164957, 39222, 51246, 197823, 173435,
    39276, 129583, 226208, 188985, 11339, 12502, 51663, 86320, 28704, 225853, 243060, 56161,
    55694, 136897, 83538, 64040, 1305, 83557, 309302, 170255, 226229, 165200, 215222, 253158,
    92572, 211298, 206720, 161068, 309687, 210056, 241264, 314501, 147299, 306086, 258728, 153598,
    247415, 226735, 197706, 65514, 33920, 29069, 80940, 92831, 260823, 213789, 129641, 325559,
    104767, 251675, 13186, 152940, 122207, 192298, 147910, 80721, 236896, 226474, 278718, 105505,
    37465, 225055, 121802, 224223, 133771, 24084, 122448, 241375, 249327, 231835, 4201, 191771,
    90340, 106793, 176712, 213760, 203463, 24956, 25959, 118481, 113065, 2136, 10254, 89336,
    155266, 41327, 91932, 131148, 154082, 183211, 160558, 89618, 92078, 2249, 92593, 161286,
    159099, 173364, 230019, 261863, 2705, 127505, 132311, 159219, 226803, 226847, 147828, 138451,
    12586, 121654, 66105, 132400, 66752, 42471, 248926, 104027, 143213, 155334, 138564, 68530,
    148001, 211081, 223431, 37410, 249489, 177539, 119241, 156252, 114668, 48809, 223449, 68073,
    303769, 39563, 223742, 131865, 343896, 67022, 118399, 155979, 152248, 161824, 275299, 173291,
    84317, 113900, 156428, 183676, 165831, 170874, 220340, 77682, 25860, 106734, 35049, 57522,
    66385, 114950, 248806, 112987, 24250, 14167, 115008, 106858, 68909, 236127, 154436, 154487,
    327592, 329923, 296741, 340449, 115781, 336507, 320653, 335527, 181957, 212045, 361945,
    216619, 167254, 44313, 116501, 263768, 291284, 352520, 334441, 149075, 227507, 287597, 244462,
    345914, 227658, 227701, 216822, 315412, 186627, 91277, 313432, 295404, 149322, 149359, 220589,
    162873, 291446, 157258, 332382, 254749, 325550, 158413, 8114, 326856, 289005, 232450, 242540,
    161523, 37504, 141286, 283861, 355154, 168813, 229030, 53730, 88051, 294479, 232317, 355192,
    158728, 293762, 20172, 97272, 260236, 73823, 229340, 133219, 180231, 260251, 274257, 194501,
    108095, 143870, 113404, 234436, 237843, 36964, 110878, 310405, 108486, 296271, 239967, 135985,
    288912, 113541, 209947, 21906, 269918, 62897, 109364, 210740, 293141]
private theorem eq30 : m24 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, -3, 1) (0, 1, 1) c30 =
  m30 := by decide +kernel
private noncomputable def c31 : List Nat := [9058]
private theorem eq31 : m30 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -5, 3) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [9058]
private theorem eq32 : m30 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -7, 1) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [9058]
private theorem eq33 : m30 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -5, 1) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [12, 37187, 50686, 27453, 49471, 127019, 232090, 28105, 175, 202231, 219421, 119929, 231395,
    103437, 35346, 223612, 22828, 75745, 85872, 22607, 50231, 599, 10166, 40450, 127584, 954,
    235931, 75776, 214905, 52556, 51081, 1117, 136208, 164646, 164510, 82095, 109567, 28118,
    10015, 120726, 89534, 23678, 113795, 54586, 224197, 50964, 225906, 10755, 80603, 197937,
    184160, 200912, 58162, 138198, 154179, 165653, 68053, 3002, 51568, 49733, 232185, 283129,
    24751, 165042, 317287, 177147, 226975, 159657, 106978, 148578, 263745, 119402, 227605, 149375,
    54209, 241644, 330868]
private theorem eq34 : m30 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -7, 3) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [75384, 27453, 9117, 27589, 60, 127019, 91401, 31004, 27653, 134807, 27526, 248679, 127128,
    48150, 63250, 219475, 9198, 31575, 37320, 50901, 214803, 63381, 111534, 117777, 214870, 75984,
    129867, 34891, 53973, 510, 214892, 35519, 9501, 63210, 163067, 120006, 83102, 120330, 55056,
    158903, 91617, 80454, 242923, 215033, 31162, 9602, 1417, 214975, 31216, 155249, 23350, 91604,
    230628, 51663, 64625, 31454, 117808, 201529, 50241, 111952, 230882, 85893, 296431, 275116,
    10166, 109970, 28755, 64742, 221464, 88451, 51031, 10482, 82251, 64012, 241195, 160499, 1275,
    104541, 50303, 120258, 31645, 249271, 1117, 171004, 175462, 203572, 86892, 86659, 215207,
    10755, 63943, 86871, 63977, 87097, 219658, 10739, 146856, 31402, 175410, 136208, 226163,
    243060, 129556, 127454, 55657, 37618, 185165, 34828, 55397, 64783, 76752, 104387, 130293,
    89336, 51068, 202454, 48495, 159079, 318952, 102834, 112144, 118049, 24536, 65603, 77682,
    252664, 22887, 101094, 64701, 22840, 83481, 197797, 101127, 297423, 226229, 165200, 100274,
    161286, 210056, 132208, 137417, 303266, 170452, 24452, 11859, 11339, 173515, 102991, 225055,
    28618, 147413, 29242, 14860, 137893, 216085, 203709, 113900, 175451, 67313, 106734, 132594,
    57522, 201002, 15515, 106793, 159657, 220393, 38708, 215178, 104961, 28092, 91877, 191596,
    154082, 31828, 76878, 117890, 65625, 104805, 206720, 226521, 82399, 98677, 215648, 137359,
    261476, 120694, 137498, 120991, 197823, 164968, 39276, 29069, 92831, 121154, 223639, 159219,
    190250, 247191, 226843, 147828, 222309, 15326, 102225, 147925, 143213, 216152, 303750, 251803,
    144723, 200391, 343896, 155979, 316408, 275299, 230727, 200950, 317287, 327538, 220340, 94041,
    287352, 331892, 132551, 110296, 175862, 198085, 112987, 347645, 58640, 68909, 155266, 10925,
    89927, 89939, 89618, 92607, 234973, 215646, 185225, 236197, 290820, 48527, 235513, 166150,
    56898, 215702, 197958, 145823, 34553, 135089, 296631, 132311, 13150, 57984, 115026, 207407,
    190130, 177252, 58720, 112558, 122033, 184168, 306177, 15256, 93675, 267652, 12586, 186183,
    66752, 192298, 114517, 237318, 211026, 223663, 115217, 104027, 101730, 190274, 13432, 93760,
    211081, 223449, 68073, 237975, 201696, 114674, 161314, 134312, 156329, 222489, 224223, 66216,
    105591, 87626, 122599, 32473, 161824, 25820, 240435, 24767, 165831, 170874, 231225, 93349,
    52140, 138328, 34420, 278872, 241696, 296741, 113081, 110359, 207703, 259012, 251873, 244054,
    205752, 289044, 5066, 222745, 16281, 223902, 319421, 190501, 334815, 247725, 266770, 293719,
    227788, 315412, 91277, 216898, 149322, 227833, 220589, 216940, 281528, 36672, 160053, 233443,
    363020, 247900, 361251, 240595, 265541, 128693, 160161, 233517, 358091, 232252, 145151,
    217600, 241855, 140693, 341969, 168358, 135615, 72819, 363028, 294360, 283745, 234096, 154887,
    96518, 331081, 19446, 130191, 130787, 125541, 19722, 298942, 355192, 264650, 153444, 146393,
    255092, 90848, 229236, 284992, 97272, 345296, 255181, 155441, 9040, 180231, 113404, 230524,
    310840, 97657, 182831, 37538, 47635, 21441, 184540, 151716, 113541, 200044, 323380, 325351,
    109364, 219342, 195218, 230613, 63086, 209061]
private theorem eq35 : m24 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, -1, 1) (0, 1, 1) c35 =
  m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20, 75394, 9099, 81, 75457, 27459, 48195, 35268, 214848, 37562, 52718, 9314, 9149, 75797,
    28105, 48186, 75745, 175, 188631, 40328, 82095, 214905, 102525, 9708, 215072, 22653, 41074,
    52759, 599, 188689, 183020, 214992, 86320, 28704, 219709, 10982, 64521, 49484, 98434, 460,
    104526, 114343, 55601, 40450, 23046, 91911, 170389, 104414, 240208, 215786, 177147, 165897,
    9505, 88867, 98576, 215098, 64200, 224197, 31812, 275752, 76497, 37342, 220025, 31708, 215498,
    215551, 101274, 127671, 152248, 311094, 173597, 303860, 3111, 236127, 214947, 160589, 120627,
    101413, 135059, 76222, 76145, 196254, 219738, 105088, 92547, 101136, 102603, 226346, 162528,
    293833, 132400, 3630, 352712, 105450, 123023, 43603, 68195, 297678, 211693, 147728, 122797,
    32089, 114950, 67394, 90435, 240511, 209582, 145634, 290715, 321761, 292061, 286120, 60941,
    286164, 292302, 255067, 158728, 90879, 260193, 282726, 143870, 281202, 246322, 143898, 21906,
    62897, 205941, 219386, 293141]
private theorem eq36 : m35 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -1, 3) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9058]
private theorem eq37 : m35 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -3, 1) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [9058]
private theorem eq38 : m35 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -1, 1) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [75394, 22276, 80350, 27459, 81, 48195, 35268, 52897, 40879, 37562, 22863, 31027, 9149, 75797,
    129391, 30977, 175, 48186, 127239, 52556, 28105, 89200, 164290, 31191, 75745, 103396, 50231,
    40328, 318455, 9708, 9384, 29952, 37255, 41074, 111067, 85907, 599, 109584, 63399, 23018,
    89534, 54044, 114343, 76222, 104414, 160451, 23203, 86824, 214992, 86320, 28704, 120726,
    104526, 197349, 23839, 91911, 275752, 131148, 114128, 80614, 236748, 13186, 177147, 103437,
    31088, 160589, 120627, 101413, 98576, 40450, 100949, 76624, 41401, 175427, 76497, 240208,
    38471, 215551, 28267, 251752, 222358, 242140, 80721, 123023, 173597, 186108, 24956, 24250,
    118481, 236127, 120159, 203203, 134590, 51299, 10254, 23046, 171015, 224197, 144696, 86363,
    219983, 241539, 31708, 258728, 33920, 12502, 200912, 58075, 105213, 3630, 68530, 43603,
    231835, 152248, 106584, 211693, 114906, 90340, 32089, 114950, 67394, 94071, 57551, 154487,
    68994, 327592, 148443, 26088, 334441, 287597, 216822, 157258, 232201, 162270, 88051, 218206,
    158728, 90879, 260193, 260236, 282726, 108095, 234436, 345371, 242192, 135985, 129198, 21906,
    98227, 62897, 293141]
private theorem eq39 : m35 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -3, 3) (0, 1, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [54780, 9117, 75394, 27453, 22276, 27459, 52897, 81, 37562, 127019, 80350, 40879, 48150, 34206,
    30977, 136145, 127239, 9149, 134807, 251505, 48186, 34172, 119929, 28105, 22779, 184, 22863,
    75558, 175, 202231, 104108, 22828, 40328, 75745, 103396, 82095, 103437, 52556, 63381, 37320,
    29952, 33641, 100761, 80237, 232, 111534, 9501, 22948, 28016, 164290, 31191, 31088, 50231,
    318455, 144238, 158903, 10166, 129867, 109567, 35346, 214905, 100860, 219421, 23018, 120159,
    41013, 120330, 89200, 63399, 188631, 599, 28118, 76222, 197439, 175410, 55056, 241193, 117808,
    275752, 76497, 51031, 960, 23046, 35572, 109970, 41401, 240185, 127584, 54351, 22653, 214975,
    203203, 120627, 49893, 50277, 55397, 102216, 31693, 170255, 9194, 86320, 225853, 89534,
    136208, 101413, 86871, 1275, 80813, 170389, 10755, 54594, 231053, 104311, 243509, 23203,
    28704, 120726, 215178, 101094, 114343, 55601, 243060, 40450, 51068, 242213, 136897, 28765,
    1305, 50303, 175427, 155199, 101594, 251752, 175698, 112206, 65603, 12602, 215786, 80721,
    1117, 160589, 134590, 197349, 98576, 37618, 64783, 191658, 309687, 101156, 134216, 226327,
    120694, 164936, 287112, 32230, 197937, 103543, 186135, 258728, 24026, 64951, 215551, 65555,
    87442, 213789, 129641, 12502, 223647, 242316, 93675, 232813, 13186, 226847, 189056, 200912,
    98878, 115127, 130525, 138198, 148074, 37465, 211693, 170874, 317287, 327538, 177147, 35049,
    57522, 115593, 203463, 24956, 24250, 224306, 10015, 10254, 23839, 55631, 41323, 241168, 80614,
    64811, 226229, 51189, 211298, 165284, 166039, 12203, 57652, 31708, 128005, 131905, 303266,
    121337, 241264, 282979, 215498, 30107, 57005, 28558, 326527, 127505, 348178, 127520, 66604,
    12561, 159219, 190147, 306177, 226803, 110012, 222311, 105213, 114513, 143212, 155334, 68530,
    112705, 211081, 154179, 43838, 223429, 93867, 49701, 3883, 42539, 243650, 119241, 156252,
    165653, 48809, 203709, 32473, 41920, 25820, 198067, 24767, 156428, 165831, 177159, 114906,
    35025, 290485, 90340, 213760, 94071, 132196, 159657, 77126, 220395, 113065, 236127, 327592,
    106978, 253549, 207703, 191392, 309611, 216822, 91277, 107633, 220589, 291447, 59194, 265541,
    172134, 145151, 283451, 295657, 254749, 283745, 331073, 8114, 295911, 352594, 160309, 241644,
    348834, 242540, 179686, 242550, 161523, 296010, 169029, 194354, 158728, 218374, 293762, 97234,
    158776, 90879, 245988, 260207, 155441, 260236, 282726, 352286, 73823, 363051, 73836, 133219,
    62190, 180231, 239753, 296613, 108095, 299126, 234436, 189825, 348450, 108488, 118759, 239967,
    129108, 264855, 142349, 205559, 241530, 21906, 325315, 335168, 269918, 325351, 98227, 62897,
    360071, 117684, 293141]
private theorem eq40 : m24 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (4, -3, 3) (0, 1, 1) c40 =
  m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [35268, 9099, 126982, 48195, 75457, 9205, 27589, 98399, 50901, 31575, 52759, 146856, 27931,
    63264, 235931, 375, 80454, 81039, 41391, 64521, 64742, 85907, 35708, 48160, 219513, 134051,
    91911, 10093, 109764, 112144, 164036, 190250, 200950, 32089, 3111, 104387, 104526, 101439,
    56007, 86987, 219757, 219983, 164888, 65651, 137678, 188783, 290847, 262155, 80941, 57963,
    247211, 67682, 247540, 12653, 235075, 2911, 119257, 226676, 156520, 52140, 183372, 295427,
    240595, 124282, 234097, 352909, 355815, 218879, 97659, 274373]
private theorem eq41 : m40 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -5, 7) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 164250, 27653, 31027, 9801, 223612, 63264, 104145, 85872, 34828, 38527, 31645, 160451,
    75776, 164510, 144696, 131148, 35708, 231395, 55000, 235931, 111952, 104335, 50964, 225906,
    219757, 39222, 1013, 80392, 100949, 127707, 248707, 154082, 219983, 164888, 159099, 24378,
    90093, 173435, 144501, 114460, 357026, 191924, 191771, 92491, 112987, 25959, 340449, 183372,
    212045, 227701, 363071, 157258, 305080, 124282, 283861, 325096, 330868]
private theorem eq42 : m40 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -7, 5) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [35268, 9099, 48195, 31027, 27589, 98399, 50901, 85872, 31575, 75776, 9801, 146856, 375, 111952,
    34828, 223612, 104145, 155249, 81039, 41391, 64521, 64742, 85907, 275116, 118049, 235931,
    80454, 91911, 219658, 104335, 31645, 35708, 112144, 190250, 200950, 191771, 3111, 14167,
    80392, 104387, 104961, 56007, 225906, 131148, 109764, 23453, 154082, 219757, 219983, 137678,
    262155, 173435, 80940, 57963, 2911, 226472, 112987, 183372, 212045, 157258, 240595, 339934,
    283861, 325096, 355814, 274373, 301458, 108698, 209947]
private theorem eq43 : m40 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -5, 5) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [35268, 126982, 224846, 48195, 75457, 9205, 9401, 31575, 302053, 98399, 27931, 63264, 31645,
    35708, 235931, 104145, 242697, 64521, 38527, 223612, 375, 81039, 100949, 10093, 104335,
    164510, 109764, 262155, 112144, 52812, 87458, 164036, 190250, 357026, 191771, 3111, 39727,
    48160, 134051, 80392, 127707, 82226, 225906, 219757, 219983, 114222, 164888, 65651, 256909,
    84135, 188783, 290847, 173435, 161640, 57963, 104767, 284180, 114460, 12653, 235075, 2911,
    226676, 92491, 52140, 173657, 181849, 240493, 157258, 184014, 240595, 124282, 234097, 283861,
    155055, 62216, 355814, 97659, 240730, 345371, 301458, 151535, 336651]
private theorem eq44 : m40 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (8, -7, 7) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,7,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,5,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,7,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,5,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,3,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,3,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,1,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,3,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,1,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,1,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,3,1) (0,1,1) R07.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done14 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,3,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,1,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,3,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done17 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,1,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done13 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,1,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 19 29 dirs19 dirs29 (3,3,5) (2,1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done13
private theorem done18 : Certified 19 29 dirs19 dirs29 (3,3,5) (2,-1,-1) (0,1,1) R07.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done20 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,3,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,1,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,3,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,1,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done19 : Certified 19 29 dirs19 dirs29 (3,3,5) (2,1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-1,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-3,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-1,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-3,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done25 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,-1,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-5,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-7,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-5,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-7,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,-3,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-1,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-3,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-1,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-3,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,-1,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-5,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-7,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-5,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (3,3,5) (8,-7,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 29 dirs19 dirs29 (3,3,5) (4,-3,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 19 29 dirs19 dirs29 (3,3,5) (2,-1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done24

theorem complete : Certified 19 29 dirs19 dirs29 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo6.R07.PosX
