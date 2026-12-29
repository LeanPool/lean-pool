/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R08Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R08.PosZ
/-- Packed bitset 0 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask0 : Nat := sunMask% [
  "884f01fc08f58b0041ffffff882039g18/880801a80f21effeeff99999ba2f238f2f03ddf15fffffff8f0f",
  "01af22ffdc4d45991935dd755f9dbf1f99315fffffffd9313fffffff9b311fffffff99395f99311fbf333f",
  "99bd9fff777fd93f1f99f11fffffff9b3f5fbf33fffb333ff93f1fc9002f9df91f98014fffffff8c20ffff",
  "fffffa400fffffff88280fffffffafaaff99999faae73f99600f88f05fffffff9b8f4faf62ffcf010f8918",
  "0f8f00018e08f18f0041ffffff8a2031ffffffce45f5ffffff9b1b1f9a0201ffffff9b99f9ffffff9a20f1",
  "aaf11fffffff8e8f11af6affcaf1818a080g25/8822b3ffffff880003ffffffcc4c47ffffffafaaabfffff",
  "faa2623f830f788f80fffffff8e0f23ff22ffc80103880827g120/8880118c2a518c0451ffffff882031ff",
  "ffff884011g12/885895ffffff9999f9aa363398ff1188f89fffffffaaff91ef66ffffffffaa2a37g240/c",
  "cc445cc4c45cc4fcdg18/dd555dffffffcccc45cd4445ef6667dddddfeef6ffcc7545ccf44ffffffffe4f6",
  "5ffffffcc4545df4c45f805099c1c21d80441ffffff982473g18/ba2e239f8c99ff2623999d99bf37339c7",
  "40598f41fffffff9a8f89bf26ffd80511990c859b1151dd7d7dd999dg19/991155ffffff991951dd5f55bf",
  "33739999d9bb377fb931519df35fffffff9b9fd9bf33fff91151991955ffffff9ce989g13/86131ffffffb",
  "a63a3ffffff98c989986101bf6323f9d999ba67a3d86901b8f98g13/bf63ffd84901be6b37aaaaff9d19f1",
  "c808ffffffff8820f1fffffff82ff5ffffffb919f388a0f1af2afbfd9df9aa26f39f31f189f0ffffffff9a",
  "0fffaf2affc901f1fffffffff445fcfe45fcf645fffffffcfcfdfffffffcf465fffffffcfc45fcf4e5ffff",
  "7ffdfdddfeff67fcf445fef44ffffffffeffcdfff7fffcf545fcfd4588c125fd5f3188cd61g30/88f9ad9a",
  "4121aff32399d9bbaa672399733188f12fffffff8a4f6faf6bffc84321884925a8f2018cfa01g12/99f331",
  "ffffff88f601ffffff88fe0fccf645aff223ffffffaafe2f88f301d9f21fffffff8aff21eff6ffe8f30988",
  "fa05ba00f9af88f1fa00f1g18/8a80f1ffffffaa48f9fa00f1ef66f7db99f9bb37f38a20f18g11/9fdff5a",
  "f22ffca8ff1ffffff882085fc08f5fa23f7ffffffa8f0bdffffffaa22f7ffffffcc4cc5880085afa2a79d9",
  "99dea26af88209f98ffafffffffaa2fa7af22ffffffffea2ab78f120f8f2a01af0043ffffff8f2035fffff",
  "f8f5001ffffff8f2a018f0421afff339f99f9eff6678fa00f8ff81fffffff8f0ff9af26ffeff323cf4c458",
  "f10418f98418f10c1ffffff8f3071ffffff8f1041ffffff8f1f498f98c9ffffffbfbbfbaf3fe3af32e38ff",
  "04fffffff9f1f51af32ffcff3419f3845880001ccfc458c00c1ffffffbb2f33g18/aa2a23cd4445af2263d",
  "dddddaa3623892201bbf3bfffffff9b5f11ffffffc84103ffffffc84031fc0825c81061ffffffca20f1fff",
  "fffcb0021ffffffc90821c90121ef32f3ddddfdeb2f23c82021c8f02fffffffca0f31ef2affff0129c818a",
  "5981021cc08f1880f41ffffff993131ffffff888889ffffff890f018a0041afa2f3g12/8820f1aef22ffff",
  "fff8a0f01af22ffffffff880805"]

/-- Packed bitset 1 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask1 : Nat := sunMask% [
  "880f01fc08f58b0041ffffff882031g18/880801a80f21effeeff99999ba2f238f2f0399f15fffffff8f0f",
  "01af22ffdc4545991935dd755f9d3f1f99315fffffff99313fffffff9b311fffffff99395f99311fbf333f",
  "99b99fff777f993f1f99f11fffffff9b3f5fbf33fffb333ff93f1f89002f9df91f98014fffffff8820ffff",
  "fffffa000fffffff88280fffffffafaaff99999faa273f99200f88f05fffffff9b0f4faf22ffcf010f8918",
  "0f8f00018e08f18f0041ffffff8a2031ffffffce45f5ffffff9b1b1f9a0201ffffff9b99f9ffffff9a20f1",
  "aaf11fffffff8a0f11af22ffcaf1018a080g25/882233ffffff880003ffffffcc4c47ffffffafaaabfffff",
  "faa2623f830f788f00fffffff8a0f23ff22ffc80103880827g120/8800118c2a51880051ffffff882031ff",
  "ffff880011g12/881015ffffff9999f9aa363398ff1188f89fffffffaaff11ef66ffffffffaa2a37g240/c",
  "c4445cc4c45cc4f45g18/dd5555ffffffcc4c45cd4445ef6667dddddfeef6ffcc7545ccf44ffffffffe4f6",
  "5ffffffcc4545df4c45f805019c1c21980441ffffff982473g18/ba2e239f8c99ff2623999d99bf3733983",
  "40598f41fffffff9a8f89bf26ffd80511990c059b1151dd7d759999dg19/991155ffffff991951dd5f55bf",
  "33739999d9bb377fb9315199f35fffffff9b9fd9bf33fff91151991955ffffff9ce989g13/86131ffffffb",
  "a6323ffffff98c989986101bf6323f9d999ba6723986101b8f98g13/bf63ffd84101ba6b37aaaaff9d19f1",
  "8800ffffffff8820f1fffffff82ff5ffffffb919f38820f1af22f3f99df9aa26f39f31f189f0ffffffff9a",
  "0fffaf22ffc901f1fffffffff445fcfe45fcf645fffffffcfcfdfffffffcf465fffffffcfc45fcf465ffff",
  "7ffdfdddfeff67fcf445fef44ffffffffeffcdfff7fffcf545fcfd45884125fd5f31884161g30/88f9ad9a",
  "4121aff32399d9bbaa672399733188f12fffffff8a4f6faf63ffc84321884925a8f2018cfa01g12/99f331",
  "ffffff88f201ffffff88fa0fccf645aff223ffffffaaf62f88f30199f21fffffff8aff21aff6ffe8f30188",
  "fa05ba00f1af08f1fa00f1g18/8a00f1ffffffaa08f1fa00f1ef66f79b99f9bb37f38a20f18bg10/9b1ff5",
  "af22ffca0ff1ffffff882085fc08f5fa23f7ffffffa8f0b5ffffffaa22f7ffffffcc4cc5880085af22a799",
  "999daa26a788209f98ffafffffffaa2fa7af22ffffffffaa2ab78f120f8f2a01af0043ffffff8f2035ffff",
  "ff8f1001ffffff8f2a018f0021afff339f99f9eff6678f200f8ff01fffffff8f0ff1af26ffeff323cf4c45",
  "8f10418f18418f1041ffffff8f3071ffffff8f1041ffffff8f1f418f98c9ffffffbfbbfbaf3f63af32638f",
  "f04fffffff9f1f51af32ffcff3419f3845880001ccfc45880041ffffffbb2f33g18/aa2a23cd4445af2263",
  "ddddddaa3623892201bbf33fffffff9b1f11ffffffc80103ffffffc80031fc0825c81061ffffffca20f1ff",
  "ffffcb0021ffffffc90821c90121ef32f3ddddfdeb2f23c82021c8f02fffffffca0f31ef22ffff0121c818",
  "259810218c08f1880f41ffffff993131ffffff888889ffffff890f018a0041af22f3g12/8820f1aaf22fff",
  "ffff8a0f01af22ffffffff880805"]

/-- Packed bitset 2 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask2 : Nat := sunMask% [
  "fbffbbff9dg14/baffbg19/cf8ffbg10/effbbdfbg15/dffffffffefafabg18/ddfdffffbg18/7bfffffff",
  "ff7fffffffffd9bg11/77ff99bfbfff77fffb3fffbbfdffffffffbf3g16/dffffdffdffdffddg13/eff7g1",
  "1/4dg11/eg13/dffdffeffffffffeffffffdg25/dffdff9f9fff9f9ffbg12/bfbffbffffffff47f7ffffff",
  "df9g15/9ffff9ffffffbff7ffag11/af9ff1g12/dg67/eg16/efeg14/efeg16/ccdg122/ddffddg31/d75d",
  "7g25/dfdfdff77f7g23/7g296/77g10/eg11/77e7g14/77fffeffeffffffffeefeg15/7ee7f9dff99fddfb",
  "g12/bffffbg32/67f799fff9bf77f3bffeffbafcg26/df4cf5g129/d9g14/bf7bbfffffffef7f7g21/7fff",
  "9fd99fffffbfffffffag29/efffffbffffffbg29/7ff7ffffffff7g17/bffbef6ff7ff3ffffbg154/bbffb",
  "g43/eag14/efbfffffffefffff7fffbbffbg25/eeg127/dg35/dfffffffffbg16/dffdfbfffff3fbg21/7g",
  "18/9ffdg20/baf7g11/7f7ffffffddfffdffffffffefff9d9dfdffa6ffbaf6ffbg11/baaff7g13/eeef7df",
  "ff9f9fff9g15/e7bfffffffff7cdfffffffef6fbg19/eff6ffefffffeffcffffffffaf6g15/cffcdg25/ef",
  "f7g10/77ffffffffcf5feg19/ef7fe7ef77efeffccfffffffff5ff5g12/dffcc5fd9db9g57/7effddffdef",
  "ffe3ff37fffff7bfffffffff5ff1g19/bffbbffbg16/aa7fbffffffff6ff7g10/afffffffff77g12/e3fef",
  "6eg14/bbfbbg13/e7fe7999fb9dfddg14/bbb7bbg32/eff7g18/aff6bfffffffefcff5g12/ef6ef7"]

/-- Packed bitset 3 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask3 : Nat := sunMask% [
  "ffffffff9dg14/bg43/bdg17/dffffffffefafeg20/dfdffffbg19/bg37/99bfbfff77fffbbfffbbfdffff",
  "ffffbf3g16/dffffdffdffdffddg13/eg14/6dg25/dffdffeg41/dfffff9fffff9g17/bg41/9g11/bff7g1",
  "4/ag17/dg245/ddffdg33/77g27/dfdg328/77g40/77g16/efeg16/efff9dfff9ffdg14/bg47/bf7fffbff",
  "efffafcg26/dfdcg131/ddg14/bg13/7g27/9fd9g290/bffbg61/bg17/bfffbg26/eg127/dg62/dffdg50/",
  "9ffdg20/bbg13/7g26/9d9dfffff6ffbaf6ffbg11/bfag16/eeeffdfff9f9fff9g17/bg10/edg31/eff6ff",
  "efffffeffeffffffffag17/cffedg25/eg13/77g32/ef7fefef77ffeffccfffffffff7g15/dffcdffd9dbg",
  "62/ddg11/bfffffffbfffffffffdg22/bffbfffbg16/bag11/6g37/effef6g15/bbfbg14/effffdddfffdf",
  "ddg74/effeffffffffefcg17/eeff"]

/-- Packed bitset 4 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask4 : Nat := sunMask% [
  "g25/bffbg21/8ffbg10/effbbg59/bg19/bg51/bg45/dffddg13/eg14/cdg25/dffdffeffffffffeg44/9f",
  "fffbg12/bfbffbg18/df9g15/9ffffdffffffbg318/dfddg28/dfdg338/eg13/eg61/9ffdfbg12/bffffbg",
  "42/bfffffbffeg167/dg15/bfffbfffffffeg29/bfdfdg56/bg59/bfffefffffffbg207/eag14/efbg212/",
  "dfffffffffbg16/dffdfffffffffbg64/bbg22/ddfffdg14/9dfdffffffbafeg64/efbg10/edfffffffffe",
  "g21/effeffeg65/eg23/dfdg21/efffefefffeg165/bg17/affbg49/eg46/dfdg16/bbfbbg32/eg57/"]

/-- Packed bitset 5 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask5 : Nat := sunMask% [
  "ffffffff9dg14/bg43/bg18/dffffffffeg26/dffffbg19/bg45/77ffffbfffbffdffffffffbf3g24/dfff",
  "ffddg28/4dg28/dg11/effffffdg31/9fffff9f9ffbg12/bfbffbg36/9ffff9ffffffbff7ffeg11/af9ff9",
  "g258/ddffddg31/df5d7g25/dfdfdg29/7g297/7g40/77fffeffeffffffffeefeg20/9fff99ffdfbg12/bf",
  "fffbg36/99fff9bfffffbffeffbefcg161/ddg14/bffbbfffffffef7f7g25/9fd99g13/eg340/bg17/bfff",
  "bg154/dg35/dg26/dffdfbg29/7g18/9ffdg20/bbg13/7f7g26/9dfdfff7ffbaf6ffbg11/baaff7g22/df9",
  "fff9g17/bg10/edg31/eff6ffefffffeffeffffffffag47/eg14/7g32/ef7fefef77efeffdcfffffffff7f",
  "f5g19/d9df9g61/ddffdefffffff37fffff7bfffffffff5ff1g19/bfffbffbg17/affbg49/eg17/bbffbg1",
  "8/d99ffddfdg16/bbg57/effeffffffffefcffdg18/"]

/-- Packed bitset 6 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask6 : Nat := sunMask% [
  "ffffffffdcg14/aaeeg39/bfdffbbg10/dffdg10/cfffffffffdecdffffffffddfdffbfffbg14/bffbg37/",
  "99ffbfff777ffbffff99f5g10/7f7ffffffffbffbffdfffff9fceffffddg14/efefffffffffaf67g26/bfd",
  "fffffffffbff7ff8f4fffffffffbff6g10/dfffdff7f8ffcff8fdcfbg12/bffffbg36/9ffdf9ffffffbff6",
  "f3ag11/9ffff1ffffffeffdf9dffcg26/baeebbffffffffe6b3g55/effeffffffffaeffffe6e77g120/ddf",
  "dddg33/777g24/ddfdg31/5g17/7g240/effdcffffcg29/77g27/dddfeg24/ecfefffffffeecdcfff5e57f",
  "8cf899ffdfbg12/bffffbg36/99fd99bf7fb3bf7ee798fc9g20/befbbdf4cd5dfdfdfdg59/9fdfffbfff7f",
  "bf7f7fbfffdg21/dfdfdfdf5fffffffdffddg14/bffbbfffffffff7f7g25/9dd99bbf7b3ffff73b9ff9g19",
  "/dddf9ffffff7g160/7g26/dffdfffff77feff7ffeff7g20/cffddfcff55facfadffffbg55/bffffbfb6f2",
  "3fbfffbbfff3g19/e8cfedfc5f75g120/bafcf9g31/bf6f3g24/dbfff9bff7f3g18/dffffdffffffeafff9",
  "ffffff9eecfdg19/afefffffffffaf6f7g24/9dddfdfb66ffba76ff9cg10/ba6ff7g13/eeef79ffeff8ffe",
  "9g16/ebg10/6bg34/6ffefffffcffe9fffffff8g11/efffbfcffcdg121/ddddb9dffcg18/bg38/ddfddeff",
  "6f3fff6e3fff7bfffffffdfdff1ffffffcccdcg127/dcdefdcfdcg27/eeeg39/e7fffeffe7fffffffeecf7",
  "dg13/e4f5f"]

/-- Packed bitset 7 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask7 : Nat := sunMask% [
  "ffffffffddg14/bg62/dg20/dfcdg33/bffbg45/7ffffbffffbbfdg10/7g10/bffbffdfffffbfffffffddg",
  "28/6g39/bfffffbfcfffffffffbffeg10/dfffdffffbfffff9g17/bg53/bff7g14/bg11/efffffdg44/7g2",
  "39/7g359/7g69/eefeffffefffbffbf9ffdg14/bg47/bf7fbfbf7ffffafc9g28/eg131/ddg14/bg13/7g36",
  "/bg284/bffbfffffbg63/efbfffffffbfffbg21/efeg128/bg107/bg35/ag13/6g34/e6fffbf7g33/eeeff",
  "ffffff9fff9g17/bg10/eg35/6ffffffffeffe9fffffffag11/efffbfcffcdg125/bg83/bg19/eccdcg133",
  "/dfddg28/eeg40/7ffffffeg10/dg17/efff"]

/-- Packed bitset 8 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask8 : Nat := sunMask% [
  "ffffffffddg14/bfeg45/bbg13/dg10/dfffffffffdfcdg132/effffdg69/bfffff9f5fffffffffbffeg10",
  "/dfffdffffafffff8g17/bffffbg48/bffffbg12/9ffff5ffffffeffff9dg44/7g69/bg169/7f7g59/dg26",
  "7/dg29/7g69/ecdefffdfdg25/bffffbg42/bf7fb3bf7ff7g29/bg12/dg65/bfffffbf7g29/dfdfdfffdff",
  "fffffdffddg14/bg13/7f7g30/bbf7b3fffff7g233/7g31/cffdffcffddfbeg70/befbffbg29/dcfedffdf",
  "fdg120/bafffbg35/7g30/bffff3g30/eeg11/eeg22/ag13/7g33/b67fffbf7fffcg12/7g16/eeffffffff",
  "fdfff9g17/bg46/7ffffffffefff9fffffffcg17/cffddg126/bg66/effffbfffffbffffbg157/dfddg28/",
  "eg77/efdf"]

/-- Packed bitset 9 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask9 : Nat := sunMask% [
  "ffffffffdcg14/bbg41/bfdg17/dg10/efffffffffdecdfffffffffdfdffffffbg17/bg37/99ffbfff7fff",
  "fbffffb9fdg10/7g16/dfffff9fdfffffddg28/6g27/bfdfffffffffbfffff9fcfffffffffbg13/dfffdff",
  "ff9fffff9fdeg14/bffffbg36/9ffff9ffffffbff6ffag11/9ffff1ffffffeffff9dg245/ddfdddg33/7f7",
  "g24/dffdg299/eg29/7g57/eefeffffffffeefefff7ef7f9dfd9g18/bffffbg36/99ff99bf7fb3bffeffb8",
  "fc9g20/bffbbdf4cd5g129/ddg14/bffbbfffffffff7f7g25/9fd99ffffb3fffffff9ff9g272/bg72/efaf",
  "ffffffbfffbg20/aeffffe7g124/bfdf9g60/dffff9fffff3g18/dffffdfffffffbfff9ffffff9ffdfdg19",
  "/bg13/6f7g24/9dddfdffe6ffbaf6ffbg11/baeff7g18/dfffff9ffe9g17/bg10/eg35/6ffefffffeffeff",
  "ffffff8g15/bfcffcdg122/dddf9g61/ddfddeffffbfffeefffffbfffffffdfdff9ffffffcccdcg127/ddd",
  "ffdcfdeg29/eg44/effeffffffffeffffdg18/"]

/-- Packed bitset 10 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask10 : Nat := sunMask% [
  "ffffffffddg14/aeeg45/bg11/dg13/cfffffffffdecdg137/dg27/bf77g38/bfffffbg11/bg13/dffffff",
  "ffbfffff9fddg14/bffffbg54/eg11/9g11/effdf9dffdg27/eeg12/7g57/effeffffffffeefffffeg162/",
  "7f7g327/dg29/77g31/eg24/eefefffffffeecdefffdfdg25/bffffbg42/bf7fb3bf7ff7baffbg21/efbbd",
  "fcfddg126/dffddg14/bffbg10/7f7g30/bff7b3ffff73bfff9g19/dg252/bg72/efaffbg29/eefeffeg12",
  "4/bbfffbg33/7f3g30/bff7f3g18/dg16/9g31/ag11/af7f7g32/e7fffbf7g15/beg21/bfffff8fffdg17/",
  "bg10/7bg34/7ffffffffcg11/8g17/cffddg126/bdffdg67/bfffffbffffbfffffffdfdg147/cfddg27/ee",
  "g41/7fffffff7g31/"]

/-- Packed bitset 11 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask11 : Nat := sunMask% [
  "9bffdbffddg14/bbffbg19/cfcfbbbfdfffefffeffbdf9bffffffafefag19/afeeg14/dffddfffff9g17/b",
  "fffffffbg11/dfffffbfffbfbfffff9fff9g11/bg19/bg17/ddfdffddfddg13/efeg10/efcdfffffffffef",
  "eg13/dddddfeeffffffeeg38/dfdddddfddfdg36/dfdg15/dffdfdfffffffffeg20/effeg118/eeg134/99",
  "ffdb9dffd9g12/bbffbbffffffb9fdd9g12/9fdf9fffffffffddfdbfffbg331/efefffffffffefefeg56/b",
  "fdd99ffdf9g12/bbfffbg22/abdffd9fffffaf9bff99bfffbfbefeag19/bffeg141/dfdddg13/bfffbffff",
  "fffeg17/9fddfffefeff9fdd9feffffffefeg21/eg15/bg23/ebeg10/ag17/bffffafefffffffffeeg28/a",
  "feeg134/bbg46/efffaffbffbfafffafbfffbffeffbg25/bfeg19/d9fdffddg13/bffbbfffffff9fff9g10",
  "/effdffdfffffbbfffffffefebffbffag22/eg16/ddffffdffbg25/bfdg15/bddffffffffdfddfbfffffff",
  "bg40/99ffdffdddfdg12/bbg10/bg11/dfcfedffffffbfffbfffddbdffffbfbaeeg22/eeg18/dfdfffdg15",
  "/efbfffffffbffd9fffffffefefafdfddffefffbfbfddffeffeefafeeag61/affffbffffffbffffbffffff",
  "efffff9fdddfffffffbffffbafffefafffeg19/ag18/dddffddfdg44/dddfffefffefdddfffeeffafebeee",
  "g38/9dffbfddffdg14/effbfffffffbg15/9f9dffffffffbfddg10/eeg39/d9dff9dddffdg13/bfffbg24/",
  "dbffffefeffbg54/"]

/-- Packed bitset 12 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask12 : Nat := sunMask% [
  "g25/bg24/dffbg10/effbdg35/eeg42/bg19/dg11/bg68/ddg28/cdg40/eg44/dfdg39/dfdg15/dffffdff",
  "fffffffeg20/effeg118/eeg171/dfdg28/ddfdg352/eg56/bfffb9ffdfbg12/bbfffbg22/abg10/afffff",
  "ffbfffffbffeeg19/bffeg143/dg15/bfffbfffffffeg29/9fdfdfeg46/bg71/eeg28/afeg183/efffafff",
  "ffffbfffafbfffbffeg30/eg20/bg19/bffbg35/bbfffffffeffffffffeg76/dg39/bg40/bbg22/bbg22/d",
  "ffffdffffffbfffffffddfdfffffffafeg22/eeg40/eg13/dfffffffefffbg11/bfbfffffeffeffeg65/eg",
  "47/efffefefffeg19/eg138/bfffbffdg17/effbg23/dg11/bfddg52/bfffbg19/bfffbg32/effbg54/"]

/-- Packed bitset 13 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask13 : Nat := sunMask% [
  "ffffffffddg14/bbg22/dfdffbg13/bdffbg33/eg14/dffdg24/bg19/dg72/dfdfffffddg26/efcdg11/eg",
  "16/ddg10/eg38/dfffffdfdg39/dfdg15/dffffdfffffffffeg20/eg122/eg134/ddffdg32/dfddg28/dfd",
  "g338/eg11/efeg56/bffd9g18/bbfffbg22/abg10/af9bff99ffffffbffeeg19/bffeg143/ddg14/bfffbf",
  "ffffffeg29/9fdd9g336/efffag11/afbg212/dg26/dffdfbfffffffbg40/99g22/bbg22/dfdffdg14/ddf",
  "dffffffbafeg23/eg18/dfdfffdg17/bg10/ddfffffffefffbg11/bfbffffffffeffeg65/eg23/eg23/eff",
  "fefefffeg19/eg18/dddg60/effddfffeffffffffeeg157/d9dffddfdg16/bg36/eg57/"]

/-- Packed bitset 14 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask14 : Nat := sunMask% [
  "g25/bg24/dffbg10/eg15/efeg21/eeg42/bg19/dg11/bg21/bg19/bg23/dffddg13/eg14/ddg32/efffff",
  "ffeg44/dfddg38/dfdg30/eg142/eeg134/bbffffdffffbg12/bbfffbfffffffdfdg32/bg347/efffeg66/",
  "bg12/bbfffbg22/abfffdffffffag14/effeg19/bg162/bfffbfffffffeg35/eg46/bg24/bg11/eg34/eeg",
  "28/afeeg182/efffafffffffefffaffffffffeg28/bfeg25/dg14/bffbffffffffdg35/effffffffeg48/b",
  "g27/dg17/dg21/bg40/bbfffffffdg14/bbg22/dfffedffffffbg18/afeg22/eeg54/dfffffffefffag11/",
  "bfffffffefffefffefag61/affffbg42/ag29/ag23/dffdg63/efffffbeg47/dg20/bg23/9g11/bg14/eg6",
  "8/bg35/bg54/"]

/-- Packed bitset 15 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask15 : Nat := sunMask% [
  "g25/bg24/dffbffdfffffffeg17/eg22/eg24/bg17/bg19/dfffffbfffbg62/dfdfffffddg28/ddg40/eg4",
  "1/dffdfddg38/dfdg30/eg20/effeg119/eg134/99ffdf9fffdbg12/bbffbbfffffff9fdf9g12/dfffdg36",
  "3/efeg79/bbfffbg22/abffffbfffffag11/bfffffeg19/bg147/dg14/bfffbfffffffeg17/9ffdfffefef",
  "fffffffeffffffffeg278/bg46/efffaffbffbfffffaffffffffeg50/ddffffdg14/bffbbfffffff9fff9g",
  "13/dffdg14/efebffbffeg22/eg25/bg25/bfdg15/bddg21/bg40/99ffdg19/bbg22/dfffedg10/bg11/bf",
  "fafeg42/dg35/dfffffffefffafdfffffffffbg10/eefbg65/affffbg11/bg12/dfdddg43/ag23/dffdg44",
  "/dddg15/eefffffbg160/ddfffddg47/dbffffffeg57/"]

/-- Packed bitset 16 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask16 : Nat := sunMask% [
  "ffffffffc9g14/8a60g20/dfd9f9adcff9fffeffffd9f9faeff3af7ff3ddg10/dfcfffffffffdccdfd9959",
  "f5dffdffffffbg15/793g10/dffffffffdff9g10/7b3f9ffdbfff7f7fffffff9fffbfffffff9f7f7g15/7f",
  "3ff9f1fffff91g14/ef8fffffffffaf00g10/bcg10/afff9f99ffffffffbfafff8ff5ffffffffbg13/99ff",
  "9f85fdff5ffdfdcg14/ce7ff7g18/dfdffffffeffffffffdfddfffffffffef6f7eeg10/dedfffffffffcff",
  "dffcefcg26/cee6g11/55fffffffdfcddg19/ee66ffffffffccff5fffffffcedf7fffffffcccdffcc4c7g1",
  "21/d9f9d9affafbg12/abf8bdfffffff9f8f9g12/89f89fffffff9ff9ffffffffbffffb89ff9fffffffbbf",
  "f9g259/dfd5ddcffc4g28/57dffffffcfcdcdcfcccdff6667ffdddfeeffffffffeg14/e6f6fffffffcecdc",
  "fdf4c55fdffddg18/9aff73g22/ab9ffdb9fff72f99ff99ffff33bff76798ff1fffffffdaff8fffffffd8f",
  "d9999fd95g126/dfedcg14/a6531fffffffaf3a3ffffffdfc989d8e989ff6323f9d999faffabfa7b63b8ff",
  "8g19/dcfff9be6f37g240/bbg46/efffaffaefafffffafffffffeaef2fff7f7faaff2ffffffffa6f6fffff",
  "fffaefaffa6f3fbff7d9dffe8bg12/9ff7b3fffffff8ffa3g10/8fccfecdfff6a3ffffffeafebfaaffe7dd",
  "ffdg19/e8ff89aafeb7bb51f9g33/4f1ffffffefc9f9fac8f9ffeeffdbd9f9fb77f3ee76f78g11/9fdffff",
  "fffffcacff9ffffff99fffdg18/aaf0fffffffffaf2f7ffffffcfcdfd88ccfdfff6f7fdd9fdeae6ffaaf2f",
  "f9g11/aaeg21/9ff3df8ffa0g16/2bg10/00fffffffcffb9fcffeefffff3fbffffffff66faff27fcg11/8g",
  "15/bfcffcffdf75ddg18/8f7171fffffffff36bg12/8fdfc9ffffffbffbfbef7fe3af73e3g12/bf7f7ffff",
  "fffcffbcdfffffffb73fbdffd5g51/7373ddfdddfb7733bb7373bbffbfffffff9b7f1fffffffddfddg127/",
  "d953fdcfcag14/db73fffffffff8fafdg12/cafafdffeg16/a72ffeg11/eag22/"]

/-- Packed bitset 17 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask17 : Nat := sunMask% [
  "ffffffffddg15/beg23/dffbfffffffffeffffdg51/dffdffffffbg17/3g19/dg13/7f3f9fffbfff7f7g19",
  "/bf7f7g20/9fdfffffd9g26/ef67g11/eg14/bfd9ffffffffbfefff8ff5ffffffffbg22/dffdffdfdcg38/",
  "dfdg15/dffdg11/6g16/dg47/e7g11/7g45/cffdfffffffcedg141/ddffdg61/dffdg299/eg29/77ffffff",
  "fefeg11/6667ffffffeg24/e7f6g20/dffddg18/bbff73g22/abfffffffff72f99ff99ffff3fbfffeff8ff",
  "9g160/ddg14/bf773fffffffff7f7g20/777ff9fdd9ffffffff7ffff9ffdg271/bbg46/efffag11/afffff",
  "ffffef2fff7f7ffbff3ffffffffaffeg205/dffffbg24/dg23/99fffdg19/bf7g11/7f7ffffffdfdffdfff",
  "ffffffefffdddfdffe6ffbaf6g14/baeg27/8ffe9g16/7bg10/6g12/bg11/bfbffffffff6ffeg17/8g148/",
  "bdffdg53/77ffdfffdffffbfff77ffffffbfffffffdf7g141/dddffdcfceg15/bf7g34/eg33/eeg22/"]

/-- Packed bitset 18 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask18 : Nat := sunMask% [
  "ffffffffcdg14/efeg23/ddg11/eg20/dg13/cfffffffffdecdffffffffdffdffffffbg40/dg12/3ffffff",
  "fff7f7fffffff9g13/7f7g17/7ffbfdfffffd9g26/af63g11/cg10/eg15/bfefffag11/bg13/dbfffff5fd",
  "ffdffdfdcg40/dg33/eg23/effdffcffcg28/eg12/7g10/cddg31/deg10/dedfffffffffdecdffff4c7g12",
  "1/dffdddg357/dddfffdeg28/77fffffffffcdcdffffffff6667ffffffefffffffffeg14/e6f6fffffffee",
  "cdefff4e5dffffddg46/ag11/ag11/bbbfffef9aff9g20/affbbdfffddg126/dffddg28/7b7ffffffffdd9",
  "9ffffffff773ffffffffbffbbff7f73bfff9g19/dfffffff7g243/bbg50/ag11/affffffffbef6fff7f7fb",
  "fff3ffffffffaefeffffffffaefeffe7f7g121/bbfdf9g35/3g35/3fffff7g12/dg16/bffffff9bfffdg31",
  "/af6f7g23/7ffffffebe6ffaaf6ff9g11/aaeg21/9fffff8ffe9g28/6bg23/bg10/6ffefffffcg11/8g17/",
  "cffcg127/bdffdg53/773fffffffff7f3fff7f3ffffbfffffffdg11/dffddg127/dfdffdcfceg27/efeg39",
  "/e7fffeg11/eeg22/"]

/-- Packed bitset 19 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask19 : Nat := sunMask% [
  "g25/bfeg25/bfffffffffeg19/bg46/bg17/bg92/bffffffffbg16/efffffffffbg14/eg26/bfeg47/eg71",
  "/eg62/effeg44/efeeg165/bffffbffffbg12/bbffbffffffffbfffbg324/eg55/eeg80/bbfffbg22/abg1",
  "0/ag11/bfffffeg165/efeg14/bfffbfffffffag24/efeffffffffafffffaffebg276/bbg46/efffag11/a",
  "ffffffffaeg55/eg17/bbg10/bbg10/eg11/abfffffffefebffeffeg110/bg46/bbg22/abfeg20/eg14/ef",
  "ffffffffaeeffbafeg44/affebg16/eg12/bfffffffeg15/bg10/effbg65/affffbg11/bg79/bg71/bffbf",
  "fbg166/efeeg52/eg57/"]

/-- Packed bitset 20 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask20 : Nat := sunMask% [
  "g25/bg25/bfbfffffffffefffffffffbg36/effffbfbg12/bg17/bg35/bg53/bffbfbfffffbbg16/efffff",
  "ffffafaeg10/beg10/ag15/bfag29/bfffbfag11/eg98/efffffeefeg26/effeg22/eg63/eeeg124/bfbff",
  "affag14/abfefffffffffbfafbg324/eg55/eg45/efffffffeeg26/bbfffbg22/ag11/ag11/bg32/bfffbg",
  "151/bfffbfffffffbfbfbg11/bg19/bfffffffbfbg30/bg245/bbg50/ag11/afffffffebeg34/befeffbg1",
  "3/eeg29/eg11/eg10/eeg14/effeg34/effbg50/bg10/eeg14/effeg26/efefffffffffbbg23/bg13/bg33",
  "/bffffbbfbg38/bffbffaffaag16/ebg10/bag23/bg10/effeffag32/effeg26/affffbg11/bg34/eg31/e",
  "fffeffffffffbfbg59/bfbfffffffbffffbbg166/efeag27/afag41/ag38/"]

/-- Packed bitset 21 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask21 : Nat := sunMask% [
  "ffffffa240f2g12/ae60f0af40f0fa42f2fffffffbd9f9e766f6aa62f1af40f0a34ff2fffffff65ff7faf8",
  "f8f2g10/eecdfca240f8664ccf22490g13/2a480fffffff324a0ffffffffac88fffffff22fb0f33591f2b6",
  "c0f225a0fa24f8ffbf9ff67f84fffffffaafb8f224c0ff250c8f24005g13/2f804fac010f24a08fffffffa",
  "cfcff666f6f24a08f24180fbcc8ff35311f26ff0faf9f8f2f24ffffffffbd99ff2f00a2a70efaad8f8g12/",
  "225028afdcf83f52f0fffffffad8aa767666335331225020ffffffabdae8aadfa8faf8f826ffafffffffab",
  "f9a822f068eecfc8g18/22400032403033531ffffffffac898777777aaca8873511123c401ffffffe64f45",
  "ffffffeefcefffffffaac98c624808f240dcf24014g13/24014f24034f24216g13/eeefef26f14f26236f3",
  "4c1ff6521cf64f54faf8fcf2f01ffffffffacfbcfac8bc6644cc226222g12/264084224f103342f0ffffff",
  "fac8faffffff624f00a24010ffffff225200a24f00faf8f8baf88g13/2240f8a340f8e34080g12/2340c12",
  "340943f5280fffffffbc8fc7777f7634280634480ff64802352a4a34fc0fbfaf823f08fffffffebcf88234",
  "0882240f82f5ff8g12/aafafa23f2f07646f4fffffffaeaf87f67f66ec6f42240fa6344f0ffffffa6fff0f",
  "afaf862f0ffffffffaac9f8f644fc2f44c9aecca9g24/36662bfffffffecc896f666726662326440927460",
  "1bedec9fffffffefcf92ef62fffffffaecda9274609g24/2254832247937f4fc5fffffffacc8f66e6e7227",
  "6afa64481234c81225681a2ff91fafef922f48fffffffaacd89664ccd3f73ff3f519g15/511f3f591f3f5b",
  "1g11/df7f777f3f531f3f51bf3f551f3f571fbf7f3ffffdffbff11fffffffbfdf9f3f511fffffff777555g",
  "12/335113337f31335311fffffffbd99977f777335313735111335511f75311bf5f91ffffff33f11ffffff",
  "fbbf9ff33551dg126/665454g12/e6445467f6767777ddfffffffeccdc666676664654775f556f44546656",
  "54e66f76fefcfc76fc5fffffffeefddc6e445c26c1d8g18/2f6500274110364384ffffffffc988666766ae",
  "cb88f66362274540665320a66f22fef9f826f14ffffffffecdcc36510d67f4cce6f44cg12/77f55d66f45c",
  "76ff4efffffffefccc66f76e66f65c66f44ceffccc6fff4ce6ff5cfefcfc66f44g10/ddd67ff4c2260c8g1",
  "8/224f01e240103f52f0fffffffbfbbf6f66662242002a4f803757116656c4f24f00faf8f877f45fffffff",
  "aecf88f2cf08a240c8b355f1g13/24000f24010b242f0g12/e666f6e6fe44a64800a3442fa2f200b24f42f",
  "afaf9aaf44g13/a640f832f0f8aff001g12/63f08026f41076f64ffffffffafafa66f66622f208fffffff3",
  "f40062f204e6ff12faf8f922f05fffffffaafdcb66f009g120/22c8e822c000g37/aeaaaffffff33d311ff",
  "ffff23c40022d280b2cf80fff8f822f20fffffffaac9882fd0fcg120/2240c8224041g12/2240423241503",
  "24a58g12/6666f6ffffff225265ffffffaadac8aa4f6ffbf9f922f26fffffffaac9cc264f4f"]

/-- Packed bitset 22 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask22 : Nat := sunMask% [
  "ffffffa240f2g12/a260f0af40f0f242f2fffffffbd9f9e766f6a262f1af40f0a34ff2fffffff65ff7faf8",
  "f8b2g10/eecdfca240f8664ccf22490g13/22480fffffff324a0ffffffffac88fffffff22fb0f33591f236",
  "c0f225a0fa24f0ffbf9ff23f84fffffffaafb8f224c0ff250c8f24005g13/2f004f24010f24200fffffffa",
  "cfcff666f6f24200f24100fbcc8ff35311f26ff0faf9f8f2f24ffffffffbd99ff2f00a2270efaad8f8g12/",
  "225020afd8f83f52f0fffffffad8aa767666335331225020ffffffabdae8aadfa8faf8f822ff2fffffffab",
  "f9a822f068aacfc8g18/22400032403033531ffffffffac898777777aaca88335111234401ffffffe64f45",
  "ffffffeefcefffffffaac98c224008f240dcf24014g13/24014f24034f24216g13/eeefef26f14f26236f3",
  "441ff25214f24f54faf8fcf2f01ffffffffacfbcfac8bc6644cc226222g12/224004224f103342f0ffffff",
  "fac8faffffff224f00224010ffffff225200a24f00faf8f8baf88g13/2240f82340f8234080g12/2340c12",
  "340943f5280fffffffbc8fc7777f7234280234080ff64802352a4a34fc0fbfaf823f08fffffffabcf88234",
  "0882240f82f5ff0g12/aafafa23f2f07646f4fffffffaeaf87f67f66646f42240f22344f0ffffffa2fff0f",
  "afaf822f0ffffffffaac9f8f644fc2f44c9aecca9g24/366623fffffffecc896f666726662326440127460",
  "1bedec9fffffffefcf926f62fffffffaecda9274609g24/2254832247937f4fc5fffffffacc8f6666e7227",
  "6af224481234481225681a2ff91fafef922f48fffffffaacd896644cd3f73ff3f511g15/511f3f511f3f53",
  "1g11/df7f777f3f531f3f513f3f551f3f531fbf7f3ffffdff3ff11fffffffbfdf9f3f511fffffff777555g",
  "12/335113337f31335311fffffffbd99977f777335313335111335511f35311bf5f11ffffff33f11ffffff",
  "fbbf9ff33551dg126/665454g12/66445467f676777755fffffffeccdc666676664654775f556f44546656",
  "54e66f76fefcfc76f45fffffffeefddc66445c2641d8g18/2f6100274110364304ffffffffc988666766ae",
  "cb88f66362274540265320a66f22fef9f826f14ffffffffecdcc36510d67f4cc66f44cg12/77f55d66f45c",
  "76ff4efffffffefccc66f76e66f65c66f44ceffccc6fff4ce6ff5cfefcfc66f44g10/ddd67ff4c2260c8g1",
  "8/224f012240103f52f0fffffffbfbbf6f6666224200224f00335711665644f24f00faf8f877f45fffffff",
  "aacf88f24f08a240c8b351f1g13/24000f24010b242f0g12/e666f6e6f644a24000a3442fa2f200b24f42f",
  "afaf9a2f44g13/a240f832f0f82ff001g12/23f00022f01076f64ffffffffafafa66f66622f200fffffff3",
  "f40022f204a2ff12faf8f922f05fffffffaafdcb22f009g120/22c0e822c000g37/aeaaaffffff33d311ff",
  "ffff23c40022d200b2cf00fff8f822f20fffffffaac9882fd0fcg120/2240c8224041g12/2240423241503",
  "24250g12/6666f6ffffff225265ffffffaadac8a24f6ffbf9f922f26fffffffaac9cc224f4f"]

/-- Packed bitset 23 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask23 : Nat := sunMask% [
  "ffffffefc9g14/ae63g26/e76g15/ab6g10/77g22/ecdg131/beffff9eg14/6fbfffffffff2fb6g32/bffe",
  "ff3f37ff2g11/3fb6g10/9fffbffffaffbffafd9g14/b673fbg24/7677f7g18/bfdbfbaedff9ffffff36g1",
  "0/eff9f9aef9fdffffeg19/7767e7fffffff7f3g14/7f7f77g12/33f733fffffff74ff7fffffffffdeffff",
  "ffffbc9ffffc9bg127/bffbfbg12/377bf7fffffff3f3f7g36/bfff51bb7fd3fffffffbfbdg13/bffffdg2",
  "40/efefefffddg27/7f77g13/6f6767g12/77ff67ffdg15/6eff6fffffffeecdefffcfdg25/af7fa3g10/e",
  "g14/eeg15/2b7fb33f5fd5g13/effcfffffffefcf89efeg13/dg43/7fff7g13/3f7f7f3f5f5g13/bfffdff",
  "fffffffdfdfbfffdg10/ddg14/bf73g10/3g17/777g12/bbf733ffdb55bfffb3g19/bg155/7ff77fffffff",
  "7g17/6fff7g16/77f7ff57g13/eff7ffffffffeffdffeffddfeeg21/2f6f23fffffff6e7g14/66676g13/e",
  "fefebf75371g12/26f36ffffffffecfedfedbbdefffeg19/77f7fffffffffeffeg13/66ffeg13/efffef7f",
  "ffffffffddffffff66f5g11/dddefffffaafbfbg33/3f7g12/eff7g14/b7f7f3g11/3fffffff7f7fffffff",
  "feeg11/eeg22/2f3fffffffff2e3f7g13/667g15/b67fff7f3fff64g10/ag17/ec9ffbffbffaff9dg13/6f",
  "f3bg10/77g13/eff7g17/7ff7fffdfefff9fffffff2ff1g14/efffdg121/aeebebffc9ebg60/affffbbfdb",
  "d9bfffbg159/dddg13/77777g25/77f7g22/dfffff5g33/"]

/-- Packed bitset 24 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask24 : Nat := sunMask% [
  "ffffffffdg15/aeeg45/bbg35/ecg133/eg32/7ff6g38/3f77ff3g11/bff6g10/dffffffffaffffffffdg1",
  "4/bffffbg48/bffffbfffffdffffff3g11/effdf9effdg28/eg73/effffffffbefffffeg134/bg25/7f7f7",
  "g40/7bg276/efffffffddg27/7f77g67/eecdefffdg27/effffbg42/7f7fb3ff7ff7g24/efffebeg77/3ff",
  "f7f3f7f7g27/dg18/dg29/7g32/bff7b3ffff77g193/7g38/77f7ff7g26/efffffefffdfeeg71/eg34/ecf",
  "edfedffdg121/efffbg33/7f7g31/7f7f3g11/7fffffffff7ffffffffeeg11/eeg22/ag11/2g35/b6ffff7",
  "fffff65g28/eeg31/bg10/7g35/7ff7fffffefffbfffffff6ff5g14/eg134/dg62/eg175/ddg76/7g33/"]

/-- Packed bitset 25 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask25 : Nat := sunMask% [
  "g24/eg47/eg171/effffbg27/6ff6g32/bffeff3f37ffag11/bfb6g10/9ffffffffaffffffff9g68/bffbf",
  "bg27/9fbeffdg30/eg43/3bf733g22/eg148/bfbg25/7f7f7g41/bfffff7fffffffffbg19/dg240/efffff",
  "fffdg29/77g71/eg31/efffeg11/eg35/bbg19/effeg11/ebg135/dg62/bfffbbfffbg279/eg22/efffeff",
  "ffffff6f7g41/bg14/aff36ffffffffeffedfefffdefffeg67/efffef7g10/dffffffeef7g13/deffffffe",
  "g37/7f7g31/7f7f3g21/7g21/eg23/eg11/6g35/bfffff7fffffeg29/efdg11/9g14/eg14/77g34/7ff7ff",
  "fffefffbfffffffeff3g14/eg134/dg239/dg110/"]

/-- Packed bitset 26 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask26 : Nat := sunMask% [
  "ffffffffcdg14/eeeg47/6g10/7g23/ecdg132/effffdeg14/eg11/2ff7g38/3f77ff2g11/3g13/dffffff",
  "ffafffffafddg74/effffbg21/dfbeffdg28/eg10/7f7g45/7fff7g10/efffffffffefffffeg129/bffffb",
  "g25/3f7f7g58/dg18/dg240/efffefffddg27/7f77g32/7g23/eff6ffffffffecdefffcfdg25/eg47/bfff",
  "bbbg33/abeg134/ddg28/7g32/bbf7b3ffff77bfffbbg19/bg251/eeg71/efebf77f73g12/aeffefffffff",
  "fecfedfedffdg120/bafffbg33/7f7g30/b7f7f3g11/3fffffff7g11/eg11/eeg22/eg11/6f7f7g31/b67f",
  "ff7f7fff6g11/bg28/effddg28/7g35/7ffffffffeg11/eg17/eg125/bffffbfffdg62/bffffbfffffbbff",
  "fbg159/ddg110/"]

/-- Packed bitset 27 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask27 : Nat := sunMask% [
  "g24/ef67g27/76g15/ef6g10/77g23/cg133/effffbg15/7g11/6fb6g35/eff3f37ff2g11/bfbg11/9fffb",
  "ffffefffffffd9g15/677g26/7677f7g24/aedffbfffffffeg13/9fbaef9g26/7f67f7g24/7f7f77g12/33",
  "f733fffffff76ff7g10/effffffffbeffffffbbg130/bg14/777ff7fffffff3fbf7g43/b7g10/bfbg260/e",
  "fefefffddg29/77g13/6f676g37/6fff6fffffffffcfeg31/eg47/affffbbffffdg13/effeg11/abg135/d",
  "g29/bg32/bfffbbffdbfdbfffbbg271/eeg21/6f6f77g24/666f6g13/efefeff75371g12/2ef36ffffffff",
  "ecfedfefbffffffeg19/7ff7g12/eg13/66ffeg19/7g10/dffffff6ef7g13/defffffeeg37/3f7g12/eff7",
  "g14/b7f7f3g11/bfffffffff7g21/eeg22/6g11/6fbf7g13/66g16/b6ffff7fffff64g10/ag17/ef9g11/9",
  "g14/6ff7g11/77g13/eff7g17/7ff7fffffeg11/6ff3g14/eg373/ddg14/77777g26/7f7g62/"]

/-- Packed bitset 28 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask28 : Nat := sunMask% [
  "fffffffff7g17/7g27/7e7ffeg25/dg23/cfffeg128/debfff37dg13/7ff6ffffffff6ff6g20/bffe9g13/",
  "3f37ffafff9fffffffbf3fffffffffbf9fffbffffaefdffffddg15/6f7g25/b7677f6777g15/bfdbfbaedf",
  "fafffffffeg13/9faaef9g26/7f67e6g21/dbf7f7ff7g26/4ff5fffffffffdeffffffffbcfbffffdfcfbfd",
  "fffffdfdg49/3ffb5g13/7533fff5ff5fffffffbf33ffffffffbdfbdfbfdbdeeedeeg18/666fe6fffffff7",
  "f7f7ffffffffdffbg25/bdbf9fb5ff3fffffffaf9eg19/afedfaffdff9g12/efefeg12/efffffffffdfdg1",
  "0/ag13/bfdfbdefefeeg20/cfbfbff9bfffffffffdffdg12/eg16/eg14/effefffffdg30/eg12/bdff9fff",
  "ffcefedefbfddg29/76g10/dff6f676g19/bg17/ag13/eg33/eeffeg23/bffeffffabg16/bbg16/eeffeg1",
  "2/bfffffdg129/dfdg38/ddbdg11/bg14/dbbdbfffbbffffffbfffbg16/dfdg241/eeg21/6f6ff7fffffff",
  "6e7f7ffffffffddf9666g22/753f1g12/aef3fffffffffecdfdfefbfffffdeffffffdg12/77f7g13/effff",
  "fffffdfd66ffee67fffeg12/7ffffffefffcffffffeef7g11/dfdeffffcaeffeg19/efefeg10/7f6g10/bf",
  "efe7fef3eff2g19/befaafffffffff7g21/eeffeffddf1g13/6fff6fffffff6eff6g13/66ffff7fff6g13/",
  "7fffffa4ff6fffffffag17/efdfffbfdfffff17g14/7f7fffffffff7f77g14/7f7ffffffbg14/7f7g18/7f",
  "fffffffbfffffffbg175/bg24/3ff7f3fbfffbg24/bffbg128/7fd57dg12/777f7g25/7f77g28/dg23/ddf",
  "dffffff"]

/-- Packed bitset 29 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask29 : Nat := sunMask% [
  "g27/7g27/7f7g186/effffb7g14/7ff6ffffffff6ff6g38/3fb7ffag11/bfbfffffffffbf9fffbffffeeff",
  "fffffdg15/6f7g26/76f7f6g18/bffbfbfefffafffffffeg13/9ffaef9g26/7ff7e6g24/7ffff7g29/7g10",
  "/eg18/efbfffffffdfdg67/7f37ffffffdfffffffbf33ffffffffbffbdfbfdfdg24/77fff7fffffff7f7f7",
  "g39/bfbfbfff3fffffffbfbg20/effffafffff9g12/efffeg12/eg36/bfffffefffeeg22/bfbff9g122/ef",
  "fffffffdg29/77g13/6ff76g85/efffeg26/eg22/bg18/effeg148/dfdg69/bffffffbbg27/dfdg241/eg2",
  "2/6ffff7fffffff6f7g39/7f3f7g12/aff3fffffffffefffdfefbffffffeg19/7ff7g13/eg12/66ffeeg18",
  "/7ffffffefffcffffffeef7g11/dfdeffffefeg37/7f6g15/7feg25/bffbafffffffff7g21/eg23/6g11/6",
  "g17/6g23/7fffffag29/efdfffbfffffff97g14/7f7fffffffff7f77g14/7f7g21/7g29/bg379/dfdg12/7",
  "7ff7g25/7ff7g62/"]

/-- Packed bitset 30 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask30 : Nat := sunMask% [
  "fffffffff7g17/7g27/7e7g28/dg157/effffb7g17/7ffffffff6ff6g44/ag11/bfbfffffffffbf9fffbff",
  "ffeeffffffddg15/6f7g28/77f6g24/aedffafffffffeg13/dffaef9g26/7f67f6g24/7f7ff7g26/4ff5ff",
  "fffffffdeffffffffbfffffffdfcfbfffffffdg76/5ffdfffffffbf73ffffffffbffbdfbfdbdeffffeg18/",
  "677ff6fffffff7fff7g43/b7ff3fffffffbfbg22/effag18/efeg14/eg42/efeffeg24/bg125/efefefbfd",
  "dg29/77g13/6f676g37/bg78/eg41/effeg148/dg74/bfffbbffffffbfffbg16/dfdg241/eeg21/6f6g10/",
  "6e7g14/666g39/bef3fffffffffefffffefbffffffeg22/7g13/eg43/efffcfffffffef7g11/dfdfffffef",
  "eg37/7f6g17/eg25/bg13/7g21/eeffeg19/6g11/6eff6g13/66g28/a6ff6fffffffbg17/efdg11/17g16/",
  "7g11/77g16/7g42/7g16/bg368/7fd57g13/777f7g25/7f77g28/dg33/"]

/-- Packed bitset 31 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask31 : Nat := sunMask% [
  "fffffffff7g45/7f7ffeg53/eg129/ebfffb7g54/bg43/bfbfffbffffeeg54/77f6777g51/aefbg123/bg5",
  "9/7fff7g43/bffbffbffbfefefeeg31/7fff7g11/bg68/effag35/eg72/bg46/eg17/eg49/bfffffffffee",
  "fefffbg32/7g14/ef77g114/bffeffffabg230/bg12/bg295/eeg34/6e7g69/efffffefbffffffeg36/eg7",
  "7/eefffeg47/bfeffffeffeff2g55/eeffeg31/6eg16/67ffff7fff6g49/efffffbfffffff37g26/7f77g1",
  "4/7f7g51/bfffffffbg368/7ff77g45/77g62/"]

/-- Packed bitset 32 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask32 : Nat := sunMask% [
  "ffffffff41g14/ee64f5g21/bfbe766f7fb66f3af62f3a36ff3fffffff6fff7fffffff2g10/efcdfdbbd9f",
  "df6cdef2fcfag14/e6d7ffffffff7eb2fffffffffc9ag11/2f337b3f2b6f2faadbeg13/77ff7fffffffabf",
  "befaadfbffff8effff00g14/6fc7ffffffff2fa0g11/cffefffff3fe6ff3fbbfffffeff3f3fff2g11/3g13",
  "/99ffaf8dfaaf0ffafd8g14/667g23/d9ff7f76f7f377f32273f3g12/aafffbfffffff6g10/abf9fbaaf8g",
  "26/efecfdfffffff7f75fffffffffccdd77777g13/77f77fffffffe6ff4dffffffeeffefffffffefcdcdee",
  "ccddf244ddffec9g14/7757dg25/eeefffffffff26f37f37e3ffffffffeffddg19/bcfbdfaccbde7fcfd2f",
  "7ag14/677cf5fffffff3faf3g11/bg12/a37ag14/abg11/bg16/aff8fdg240/af45c9afccag26/7f73bfff",
  "fffffcc896f6667f7662327662b376fffbedfc9g12/2eff2fffffffafefafafce9dg24/eeg26/affffffff",
  "bffafafffabafffabafffc9afff99ffffffaaff8fffffffabff8bffffddg128/75dg14/77577fffffff3f3",
  "1fffffffffd999fff777f37733f37333b3f733f75351bfff99g18/bbffffffffbg241/a6cfdg19/7f7f7g2",
  "2/d8f666f6fffefaff667ef27676f66576fa7ff2fffffff26ff4fffffffffcfcffedd9ffff6cdfff7g15/7",
  "f7g12/eg10/ecdf6f7eff7f6g18/cdf6ffddfffffff6ffeg11/ddffffffa2f0f9g33/6f3fffffffffbffff",
  "66f7f766f77a6ff33777f36656f5f7fff3ffffff77g10/afcffbfacffdb3dffdg19/7f5fffffffff7f3f7g",
  "13/7f7f7f7fff7fffbfff3f7ffb3f3ffb7fff7ffffffbbg16/bfd9ffbff2ffaff00g13/6ff4g11/64g10/a",
  "ff6ff66ffffe3g10/66f6ff25feg11/2fff5g13/effag122/b3f9fbfff55g50/7f773ffffff33f7f333f3d",
  "1b3ffd7ffffff33ff5fffffffbbf9f9g126/ea72ef6f62g14/67667ffffffffaeag15/6f6ffffffff62f26",
  "g13/eeff6fffffff62ff6g14/eefff"]

/-- Packed bitset 33 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask33 : Nat := sunMask% [
  "ffffffffcg15/ee67g46/eg10/7g24/cfffffdg132/9eg14/6g11/2fb6g11/eg26/3f3fff2g11/3g13/9ff",
  "fbg10/afd9g14/e67g23/dg33/aafffbfffffff6g10/ebf9fbaaf9g28/eg10/7f7g10/cddg20/7f77fffff",
  "fff7g14/efffffffffcdffffcdg128/bffbg15/77ff7fffffff3fbf3g42/bbg11/bg16/bffffdg248/ddeg",
  "26/7f77g10/dcdffffffff6767fffffff7fffffffffdg13/eff6fffffffefefefffcfddg24/eeg26/ag11/",
  "afffffffafffbbbfffddafffbbfffffffeffcfffffffefff9bffffddg129/ddg15/777g10/7bfffffffffd",
  "999ffffffff7733ffffffbbf7b3ff7b51bfff99g19/bffffffffbg267/7f7g23/ag11/afffffffafefeff7",
  "7f7g13/a6ff6fffffffffefeffeffbg26/7f7g12/eg11/cg10/7g18/dfffffddfffffff6g14/ddfffffffb",
  "fffbg33/7f3fffffffffbg11/7f7ffffffb7f7f3g11/3fffffff7g47/7f7fffffffff7f3f7g23/7fffffff",
  "bf7fff3f3g15/bg28/aff9cg13/eff7g11/76g10/bg12/3g10/7efffff5feg11/ag17/effbg127/bfffdg5",
  "3/773ffffffb7f7f3fff3d1b7fff7ffffffb7g167/7777g91/"]

/-- Packed bitset 34 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask34 : Nat := sunMask% [
  "g55/7eg28/7g157/deffff9g27/2fb6g11/effeffffffffeg20/2g25/9fffbffffeffdffffddg14/667g24",
  "/bff7f77f7f77ff7g18/aefffbg21/9fbaef9g28/eg10/7f7g11/ddf7f7g28/7fffdg10/eg11/effffdfdg",
  "120/effdg20/777ff7fffffff3fbf3g11/bg30/bbg274/efcddfffddg29/77g10/ddd6f677g37/6fff7g18",
  "/dg24/eeg26/affffffffbffag19/afffbfffffffefffcg11/8bffffddg129/ddg28/bg10/d999fffffffb",
  "fffbg18/bfff9dg19/bg250/eecfdg19/7f7f7g22/d8f666f6fffefag31/2fff6g11/cffeffbfffffcg20/",
  "7f7g12/eg11/cdf6ffeff7g23/effddg22/ddffffffeffffbg33/7f7fffffffffbfffffff7ffeff7g79/7f",
  "7fffffffff7f3f7g13/7f7fff7fff7g23/7g27/9ffffffffbff9dg13/6ff7g11/76g13/eff76fffffbg19/",
  "eg11/2fff5g13/effbg125/dfbfffdg74/b3fff7ffffff3fff7g163/77ff7g26/7f7g62/"]

/-- Packed bitset 35 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask35 : Nat := sunMask% [
  "g25/eg25/bfbfffffffffefffffffffbfffbg37/bfbg12/bg28/bbg10/bbg11/bg16/bg32/bfffbffffbef",
  "fffeag14/efefffffffffafaag11/eg26/bfbg29/bfffbfaffeffffffffeg14/eeg82/efffffeefeg26/ef",
  "feg22/eeg56/efffffeefffffaefffffeg64/bffbg35/bg13/affag27/bfafbg75/ag242/efefffefeeg52",
  "/eg16/eg28/efffffffeeg26/eeg26/ag11/afffffffefffbbeg29/ebfffbg163/bg15/bg19/bfffffffbf",
  "bg276/eeeg49/ag11/afffffffefeg37/eg11/eg35/eg11/eg29/eg37/eg50/bg10/eeg13/beffeg26/eg5",
  "0/bg33/bffffbbfbg41/bffaffabg13/effeg11/eeg10/ag11/ebg10/effeffag32/effag123/bfbg61/bg",
  "12/bbfffbg156/eafbffefeag14/effefffffffffafag80/"]

/-- Packed bitset 36 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask36 : Nat := sunMask% [
  "g108/eg13/efefffefeg29/bfffffffffefag11/bg43/bffbefbfffbffffbffffffeg26/afbeg11/efffff",
  "fffbg49/bfffeffffeafbg20/eeg25/bfffffffffbg46/affbfbaefbg26/eg83/efffefeffffffaefffffe",
  "g148/bfbfbg11/bg306/efefffag33/bbg10/bbg54/afffffafefbg25/eeg26/affffffffbffag43/affff",
  "bg163/bg13/bfbg306/eeeg49/afffffffffefag47/efffffbfffffeg35/eg79/effbg47/bg10/eg53/eg4",
  "2/bg77/bfffffbffeg17/eg15/eg23/bg49/effbg123/bfbg105/bfbfbg126/eeffefefeg15/eg12/eeg81",
  "/"]

/-- Packed bitset 37 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask37 : Nat := sunMask% [
  "ffffffeff7g17/7f7ffffffffeff7g13/7e7f7ffffffeff7f7g42/efffffefefef6f6g17/6f7fffffff7f7",
  "f7fffffffffefeg11/bf7fff7g22/bg14/bffbefefffafffffebfef76g17/7ffffffff7ff7ffffffffbffe",
  "ffef7f7fbffabf7f7f7g37/bfbbffafbabeefffffeg16/66ff7fffffff7f77f7fffffffeffefff77e7f77f",
  "b3g27/bfbg16/efaefbfbg24/7ff7f7ffffff77f7fffffffffbffbf77fff7ffffff77fff7g36/bbffafebf",
  "bbbfaeffffeeg46/eeffffbfffff6f777g19/ag17/affbffaffbfefeg21/676ff7ffffff777ff7fffffffb",
  "effbg12/e7g54/effbeg17/6feff7ffffff7f7ff7ffffffffefff7ffff7ff6fff6ffff7g42/bffffbebfff",
  "bag18/eg23/afffbg12/eg24/afbfbg12/bbg10/efefffbg29/7f777g11/bb6f677fffffff6ff77g24/bg1",
  "2/bfffffffffbbg24/eeg23/affaffeffeffbffafefffeg20/efffbg12/bfffeg176/bffbbfffffffbfffb",
  "g294/eeeg21/ef677ffffffff667g12/afe66f6fffefaff7f76g20/efbg15/effefbefbafffffeffeg17/7",
  "f77g11/6ffffffffefffff6ff6ff7fffffeffeg20/eg26/efeeffeg19/e6ef7g10/7f7fffffffbffbfefef",
  "67f3efe3fefff7g19/afbfbg19/affabg25/77777fffffff777f7g13/777fff7fff7g25/bfbg23/bfffbff",
  "fbbff37g13/77f7ffffffff77f77g13/77f777ffffbbg42/bbfffffffbfbg213/bfbg144/eeefef6e677g1",
  "3/66ef7fffffff766f7g15/77f7fffffff6ff67g37/effefffffff"]

/-- Packed bitset 38 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask38 : Nat := sunMask% [
  "fffffffff7g45/7e7g56/eg129/effff77g17/7ffffffff7ff7g11/effefffffbffeg46/bfffbffffeeg22",
  "/66g30/77f7f77ff7g27/bg20/aefbg26/7ff7f7g22/bf7ffff7g49/bfffffffbbffbg59/bg29/bg17/bff",
  "bffbffbfeg23/677ff7fffffff7fff7g11/bg306/efefffbg32/77g13/6f677g113/affefffffbffag227/",
  "bbg11/bg294/eeeg21/ef6f7g23/afe66f6fffefag26/efbg21/efbbfffffeg20/7f7g33/7g58/eeg37/7f",
  "7g12/efeff7f7eff7g27/bg51/7g11/7fff7g13/77ffff7fff7g25/bg25/bffffffffbff37g13/7ff7g11/",
  "77g16/77fffffbg52/bg215/bg152/7ff77g13/77ff7g27/77g62/"]

/-- Packed bitset 39 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask39 : Nat := sunMask% [
  "fffffffff7g104/efffffefffeg21/eg23/efeg55/bfffffffffbffffffbffff7g41/effefffffbffeg44/",
  "bfbfffbffffeeg22/eeg23/effffff77f7f77g30/bfbg18/affbg123/bg89/bg17/bffbffbffbfefeg21/e",
  "feg23/effbg68/effbg18/efeg14/7ffffffffefff7ffff7ff7g82/eg65/afffbg12/bbg10/efefffbg32/",
  "7g14/6f77g50/bg60/effaffeffeffbffag30/bg12/bg183/bg307/eeeg21/efeg10/6e7g12/afffffffff",
  "efag26/efbg15/efffffefbbfffffeg44/eg11/7g58/eg51/bfeffff7ffeff7g27/bfbg61/7fff7g13/77f",
  "fff7fff7g25/bfbg23/bg11/37g28/77g76/bg215/bfbg150/7ff7g46/77f7g60/"]

/-- Packed bitset 40 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask40 : Nat := sunMask% [
  "ffffffeff7g28/eg27/eff7f7g42/efffffefefef6f6g17/7f7g11/7g25/7fff7g22/bg14/bffbefefffbg",
  "11/7g17/7g23/effffffffbffaff7g43/bbffeffffeeg22/66ff7g23/effffffff77fbg47/efaffbg39/7f",
  "7g26/77fff7g36/bbffffeffffffaefffffeg58/7f777g19/ag52/777g10/7g15/bg12/e7g292/efefffbg",
  "33/7g11/bbg12/6fff7g37/bfffffffffbg25/eg27/affffffffbffafefffeg37/bg183/bbg306/eeeg49/",
  "afffffffffefafffffeg20/eg20/efffffbfffffeg35/eg20/7fffffeffeg49/eg51/bfffffffffeff7fff",
  "ff7g21/bg24/bg28/7fffffffff7f7f7g19/7fff7g25/bfbg23/bg11/77g13/7ff7g11/77g76/bg215/bg1",
  "46/eeefef6f67g14/66ff7ffffffff6ef7g26/7ff7g49/"]

/-- Packed bitset 41 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask41 : Nat := sunMask% [
  "fffffffff7g28/eg30/7g44/efffffefffef7g33/7g67/bfffffffffbg11/7g41/effffffffbffag44/bff",
  "bfffffabeeg22/eeg13/7fffffffffeg11/77fbg28/bfbg18/affbg39/7f7g68/bfffffeffffbfaeg88/ag",
  "17/ag12/eg47/eg71/eg38/7ffffffffeg11/6g56/befffffbg18/eg65/afbfbg12/bbg10/efefffbg101/",
  "bg60/bffaffffffffbffag26/efffbg12/bg180/bffbg307/eeeg35/eg13/afffffffffefaffff7g21/eg2",
  "2/bfffbfffffeg44/eg11/7g29/eg26/efeg51/bfffffffffeff7g27/bfbg22/bbg37/7f7f7g19/7fff7g5",
  "1/bfffbfffffff77g26/7f77g67/bffffffffbg215/bfbg144/eeefff7ff7g14/eeg11/7eg70/eg10/"]

/-- Packed bitset 42 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask42 : Nat := sunMask% [
  "g14/c8c9fad88dfbcc8fffffffffc889fbc889fff9b9fffffffafa89fac8f9fff889ffeccbg19/ac8fbfbc",
  "8bbffffff99ec8dfaef8bdfeccd98f88d9becab9af89f98e889f9f8f9dfecedffffff98efc999f89bfeeee",
  "fd8ecc9g18/b8e8fbdfe89bffffff89f8ad88d88bafd8c989d88d8bdcfd8ad8bf88d889c9f8a9dfd8a9fff",
  "fff88fac988d889afd8e998fce9g18/88d8ffd9d9d9ffffffcfeccdcfcecfdfcccdeffccdffffffefeeffc",
  "fcccdcffcfdcfceedffffffcfeecdcfccfdffffffdffcfdg24/cfccddffffffcdffcdcccccfffffffccdcc",
  "dcfcecdceccdfcdcccdcdcfcddfccedffffffcceecffeeeefcccccdg24/ccccfffdcdddffffff89caff88d",
  "afbcfcaf9f8dafd8fcef98acafff9cef9cbcaf9cfcaf9ffffff88eaf988cff9c8caf9fccef9g18/88eafbf",
  "dcffdffffff89fa8f8de88b8fe8c98ff88d8bee89ffffff89e8f9c9e889g12/89fb899fe88d89e889g24/c",
  "decffcdfcddffffff99ef8d9bffdb9fefc9f8ffcdfbef99faef9fd8ef89ddeff9dfefa9ffffff99ff9f98e",
  "ffb98ef89bfefc9g18/befffbd9ef99fffffffbfaaffafbabfffbebfafafffbfeabfafabffffffffbfeabf",
  "ffaabfffffffafaabfffbfffafaabfffeebg19/bfbfbfbffbbffffff8fc89d88cd9b8fcfd9ffffff8bcc99",
  "cffcdf98d899c9d899g12/88ea998fe99dffffffb9dddg19/88e8fbc9c89bg12/8ff98bffffffecffdd8bf",
  "d89aafbbfaafbabc9f989effbabffffff8ffba989ff8988fb89dcfdcdg18/8ff9fbc9f9f9g15/ddfffffff",
  "dffdfddfdddddfdddfdfddddfffdfdg12/dfffdddfdddddfdddddffddg19/dfddffdfddddffffffa9ffcde",
  "ccfcfafeaebfffffffbdff9afeaffa8cac9effaf9efcae9ffffffeceecdbddbd9a8cac9fccecdg18/a8fbf",
  "bg12/89ca8df8cafbffcac99ffbbdcbce898ace9f88ca8dffffffcfcaa9ffffff88ea8fcccecd88cf89g24",
  "/aaeafbc9ca99ffffffe9ff8dabffab8fffcd89ff8d8bff898bff9f89ff89c9ff8fcfffa9ffffff89ff89c",
  "dffcd89ff899bffe9g18/8dfffbc9ff99ffffff89c88f99d99b8fc8cb88d88dffffffffc99g13/cff8a9ff",
  "ffffcfea8988c889aaeafb9fcec9g18/9ac8fbc9cad9ffffffffd88dfcdf8bffffffffd88dfbdc8bfad89f",
  "f9dc89f9d98dffdfadfffffffcfecdfffffff8d88bf8dcc9g19/cdcg14/abfeaf88ea8bcfcfcdf8d8fd8fc",
  "c898bcf9fcccccfcdcfcdcfe8a9ffffffc8eecb88c889f8c8f998ccc9g19/8cffbc9c89fffffffabffaf88",
  "cc8f8fc8cdccdcdf8bcc8ffbf99fb9d9fdc9c98dcfccedffffffa8fa9df8c88d98c8af98dcfdg18/88cfff",
  "cfc8fffffffff9e88daaeaaf8fcfc9ccd88f8bcc898ac89f8af98de9c889cfcca9ffffff8cea8988c8c988",
  "c88f98ccc9g27/bbbffffffddcccdcccccfffffffaafaaf8bccc98bc99faeeaabffffffeffaffffffff9fe",
  "a89cccccd88c8f9g24/8cc8ffc9ea9dffffffabeaefc8f8abcfccedf9d8adabeeabffffff8ff8a9ffffffc",
  "ff8f9ffffff99fbb9c8dce988cfab98cfe9g18/88cafbc9e8b9ffffff8fcffd8ccfff8fcff98cfffd8fcff",
  "b8fcfff8ccfffdfcffdcfeff9fffffffceff9dddffb8ccff99ccff9g18/9ddfffcfeff9ffffffcdeefd8ce",
  "afbcfeefd88fafd8feef98aeaff88eaffc9eaf9ffeaf9ffffff88eaf9aaeafb98ebf999fef9g18/a8eafbg",
  "12/"]

/-- Packed bitset 43 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask43 : Nat := sunMask% [
  "g14/c8c9fad88dfbcc8fffffffffc889fbc889fff9b9fffffffafa89fac8f9fff889ffeccbg19/ac8fbfbc",
  "8bbffffff99e88dfaef8bdfeccd98f88d9becab9af89f98e889d9f8f9dfecedffffff98ef8999f89bfeeee",
  "f98ecc9g18/98e8fbdfe89bffffff89f8ad88d88b8fd8c989d88d8bdcf98ad8bf88d889c9f8a9dfd8a9fff",
  "fff88fa8988d8898fd8a998fce9g18/88d8fbd9d999ffffffcfeccdcfcecfdfcccdcffccdffffffefeeffc",
  "fcccdcffcfdcfceedffffffcfeecdcfccfdffffffdffcfdg24/cfccddffffffcdffcdcccccfffffffccdcc",
  "dcfcecdceccdfcdcccdcdcfcddfccedffffffcceecffeeeefcccccdg24/ccccfffdcdddffffff89caff88d",
  "afb8fcaf9f8dafd8bcef98acafff9caf9cbcaf9cfcaf9ffffff88eaf988cff988caf9f8cef9g18/88eafbf",
  "dcffdffffff89fa8f89e88b8fe8c98ff88d8bee89ffffff89e8f9c9e889g12/89fb899fe88989e889g24/c",
  "decffcdfcddffffff99ef8d9bff9b9fefc9f8ff8dfbef99faef9f98ef89d9eff9dfefa9ffffff99ff9f98e",
  "ffb98ef899fefc9g18/bafffbd9ef99fffffffbfaaffafbabfffbebfafafffbfeabfafabffffffffbfaabf",
  "ffaabfffffffafaabfffbfffafaabfffeebg19/bfbfbfbffbbffffff8fc89d88c99b8fcfd9ffffff8bcc99",
  "cffcdf98d899c9d899g12/88ea998fe999ffffff99dddg19/88e8fbc9c89bg12/8ff98bffffffccffdd8bf",
  "d89aafbbfaafbabc9f989effbabffffff8ffba989ff8988fb89dcfdcdg18/8ff9fbc9f9f9g15/ddfffffff",
  "dffdfddfdddddfdddfdfdddddffdfdg12/dfffdddfdddddfdddddffddg19/dfddffdfddddffffffa9ffcde",
  "ccfcfafeaebfffffffbdff9afeaffa8cac9effaf9efcae9ffffffeceecdb9dbd9a8cac9fccecdg18/a8fbf",
  "bg12/89ca8df8cafbffcac99ffbbd8bce898aca9f88ca89ffffffcfcaa9ffffff88ea8fcccecd88cf89g24",
  "/aaeafbc9ca99ffffff89ff8dabffab8fffc989ff8d8bff898bff9f89ff89c9ff8fcfffa9ffffff89ff89c",
  "dffcd89ff899bffe9g18/89fffbc9ff99ffffff89c88f99d99b8fc8cb88d88dffffffffc99g13/cff8a9ff",
  "ffff8fea8988c889aaeafb9fcec9g18/9ac8fbc9ca99ffffffffd88df8df8bffffffffd88dfbdc8bfad89f",
  "f9d889f9d989ffdfa9fffffffcfecdfffffff8d88bf8dcc9g19/cdcg14/abfaaf88ea8bcfcfcdf8d8fd8fc",
  "c898bcf9fcccccfcdcfcdcfe8a9ffffff88ea8b88c889f8c8f998ccc9g19/8cffbc9c89fffffffabffaf88",
  "c88f8fc8cdccdcdf8bcc8ffbf99f99d9fdc9c98dcfc8adffffff88fa9df8c88d98c8af98dcfdg18/88cfff",
  "cfc8fffffffff9e88daaeaaf8fcfc988d88f8bcc898ac89f8af989c9c889cfc8a9ffffff88ea8988c88988",
  "c88f98ccc9g27/bbbffffffddcccdcccccfffffffaafaaf8bcc898bc99faaeaabffffffeffaffffffff9fe",
  "a89cccccd88c8f9g24/88c8ffc9ea99ffffffabeaaf88f8abcfccedf9d8adabeeabffffff8ff8a9ffffffc",
  "ff8f9ffffff99fbb988d8a988cfab98cfe9g18/88cafbc9e8b9ffffff8fcffd8ccffb8fcff98cfffd8fcff",
  "b8fcfff8ccfffdfcffdcfeff9fffffffceff99ddffb8ccff99ccff9g18/9ddfffcfeff9ffffffcdeefd88e",
  "afbcfeefd88fafd8feef98aeaff88eafbc9eaf9ffeaf9ffffff88eaf9aaeafb98ebf999fef9g18/88eafbg",
  "12/"]

/-- Packed bitset 44 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask44 : Nat := sunMask% [
  "g14/cccdffdcedfbfeeg24/9fffffffffecdfffffffffddfffeccg20/bceg24/9fdffdfd9ffd9dffffbf9f",
  "fd9fbffdfdffffffdffffdffffff9fffddg16/dg19/bffdg14/ddffffdcfecfffdeffcfdecfcffeffcffff",
  "fffffdfffffffffdfffffffffcffeg10/deefdcfeg41/ddddffecfdffccdefffddffffffeg17/dg11/cfff",
  "fdg15/cg38/ddffdg13/cedfffdfffdfdffddg13/dfdg21/cfdfdg26/cceg134/99ffdfcfeffbcfefcd8ff",
  "c8d8bfe89ffffffb9fcf9g30/89fcag25/cdfeg14/99fffddbfffbdfeffffbfffdfbg11/dfff9g11/dffff",
  "ff9g11/bbffffbfeg303/bbg26/ag11/ag11/effeffeg19/bg143/eccfcg14/bfff9bffeffbbfffbg18/ef",
  "eecdffffffa8dffffcefcg19/aag16/bffffffdffffffeedfffffffebffefbffedff8feddffffffefffeg1",
  "9/a8ffcg25/aaeeg135/bg10/efffefeffeg26/efffafffffffeffeafffffffaafeffbg23/bafeg18/ddfc",
  "ffcg14/bff9bfffe9ff9fff9g31/cfedff9fecg20/cfeg20/dffffbg12/bfffbf9ffffffdfddg11/bbffff",
  "ffdfffdbfffffff9ddffd9ffdg37/bbfffffafeffffffffeefeffabfeffffffffbbg10/efffefffffffaff",
  "efffffffffbfffffafeg21/eeg19/dfefefefefcfffffdfefafffffffff9fbfffefffffffcfdfafffffffe",
  "fff8g11/8f9fefcg43/cfcfcfffffffafffff8fffc9fffddfbffffbg30/bffdg26/8fcdg20/dffcffcfccf",
  "fffdcg38/9g11/afdfff9feg21/dg19/dffffccfffffdffdfefffdfffffbfffffffeg15/9ffffffffeff9g",
  "13/eeg22/ddg15/ddfffddceefbdfefffdbfffdfffff9g30/cfeef9fffffffcg29/9g16/"]

/-- Packed bitset 45 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask45 : Nat := sunMask% [
  "g14/cccfffdffffbfeg25/bg10/eg10/ddfffefcg21/cg25/dfdffdff9fff9fffffbf9fff9fbg11/dg11/9",
  "g41/bffdg14/ddfffffdffdfffdeffefffefcffeg12/dg37/dcfeg42/dddfffffdffccdfffffdffffffeg1",
  "7/dg11/eg20/cg38/ddffdg25/dffddg37/efdfdg27/cg255/dffffddfffffdfeffffffffdg56/eg303/bb",
  "g26/ag11/ag14/effeg19/bg144/ddg20/9g43/cdffffcg40/bffffffdg17/bffffbg41/ecg28/afeeg135",
  "/bg10/efffeg31/efffafffffffefffaffffffffeg28/bg21/ddfdffdg14/bffbbffff9ffffffbg31/cffd",
  "ff9ffcg43/dffffbg18/dffffffffdg13/bffffffdffffbffffffffddffdbg40/bbg22/bbfeffffffffbg1",
  "5/efffffffbg18/afeg22/eg19/dfffffffefcfffffdfeg11/9fbg11/efffeg11/bg11/cfdfefcg61/9fff",
  "f9ffffdfbffffbg30/bg29/9fcdg20/dffdffdfccffffdg39/9g11/bfdfffffeg41/dffffddfffffdffdff",
  "fffdfffffbg23/bg11/bg14/eg23/dg16/dfffdfdg15/dfffff9g35/bg54/"]

/-- Packed bitset 46 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask46 : Nat := sunMask% [
  "g14/cccdffdffdfbfeg25/9g10/eg10/ddfffeg23/deg24/bfdffdff9fffbfffffbf9ffdbfbg11/dg11/bg",
  "41/bg17/ddffffddffffffdeffefffefcffeffdfffffffffdfffffffffdg23/dfefdcfeg41/ddfdffeffdf",
  "fceg13/eg17/dg11/eg20/cg58/dfffffffffdffddg37/efdfdg27/deg135/9ffdfdffffbdfffdd9fff9db",
  "bffb9ffffffb9fdf9g31/dg28/dg401/bbg26/ag11/ag14/effeg19/bg144/ccfcg14/bfff9g32/efeffff",
  "ffff8dffffcefcg37/bffffffdffffffeeffffffffebffffbffefff8feg32/ecg28/bffeg135/bg10/efff",
  "efeg33/afffffffefffaffffffffaffffbg23/bg21/dffcffcg14/bffbbfffe9ff9fff9g31/cfedff9fecg",
  "22/eg20/dffffbg18/dffffffffdg13/bg19/bffffdbg40/bbfffffefeffffffffefffffabfeffffffffbg",
  "11/efffefffffffeg12/bfffffafeg42/dfefefefefcfffffdfeg11/9fbg11/efffag11/bg11/df9fefdg5",
  "5/afffff8ffff9ffffdfbffffbg60/8fddg20/dffcffcfccffffdg39/bg11/efdfff9feg159/ddffffdcee",
  "ffdfefffdffffdfffff9g30/efeffbg54/"]

/-- Packed bitset 47 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask47 : Nat := sunMask% [
  "g14/cccdg10/eg35/eg10/ddfffefcg21/cg30/dff9ffdddg12/bffdfdffffffdg11/dg41/bffdg14/ddg1",
  "2/deffeffeefcg15/dfffffffffdfffffffffdg14/eefdcg55/dcdfffffdg57/cg38/ddffdg14/eg10/dff",
  "fdg37/cfdfdg26/ccg135/ddffdfffffffcfffcdcffcfddfffddfffffffffcg32/cffceg25/cdfeg28/eff",
  "ffffffdg56/eg303/bg27/ag11/ag11/effeffeg19/bg166/9g43/edffffcg23/ag16/bg14/eg14/bfffff",
  "fffefdg30/eeg28/aeeeg135/bg10/efffeg35/afffffffefffaffffffffefeffbg23/bafeg43/bfffefff",
  "ffff9g31/efefff9feg21/cfeg44/9g22/bffffffdffffbffffffffdfffdbg58/eefeffag11/bg11/eg11/",
  "ag18/afeg21/eeg29/cfffffdfffafffffffff9fbg11/efffeg11/bg11/8fdfefcg61/9fffc9fffddfbfff",
  "fbg62/cdg34/ddg38/9g17/bfeg21/dg19/dg11/dffdfffffdg41/bg14/eg22/ddg135/"]

/-- Packed bitset 48 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask48 : Nat := sunMask% [
  "g14/cccdfffffffbfeeg24/bfffffffffeeg10/ddfffeg23/deg26/dffdfd9fffbdffffbfffffffbffdfdf",
  "fffffdg11/bg41/bffdg14/ddg12/deffcfdfcfcffeffcfffffffffdfffffffffdg25/efdcg43/ddffffff",
  "fdffceg31/dg32/cg38/ddffdg19/dfffdfdfffdg37/cfdfdg26/cdg136/9ffdfffffffcfffcd8ffffdfbf",
  "f99fffffffffcg32/cg29/cdfeg399/bg26/ag11/ag14/effeg19/bg162/bfff9bg29/efffefffffffeedf",
  "fffceg21/aag16/bg14/edfffffffeffffffffedffffeffffffffefffeg23/dg25/befeg135/bg50/affff",
  "fffefffafffffffeefeffbg23/bafeg18/dg23/9bfffe9ffffff9g31/efefffdfeg21/cfeg42/bf9ffffff",
  "fffdg24/bg12/dfffdg55/efffffebfeg20/eg11/effeg15/afeg21/eg30/cfffffdfffefffffffff9fbg1",
  "1/cg11/efffag11/9fdfefdg61/dfffc9fffddfbffffbg62/ddg34/dg39/bg11/efdfff9feg159/ddg10/d",
  "fefffdg10/9g33/efbfffffffeg29/9g16/"]

/-- Packed bitset 49 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask49 : Nat := sunMask% [
  "g15/afbfffffffbfeg23/bfbfffffffffeg11/affffeefbg25/beafbffffffffefefffefabffffffbfffbf",
  "ffffbbbffbffbffbabg10/efffffffbfefebffffffffefefffefebg36/ebfaefeafeabfffaebefffafebfe",
  "ffeaffbfeafaebfffffffffaffffffffeffafbg10/effafefbg27/bfbfffffffffeefeffeeffffeeg13/ef",
  "feg26/effeeg16/eg26/effeffffffffeffffffeeeg14/effeg23/eg20/eeeeg44/ebefffaafffbeg16/bf",
  "ffffffbfffbg30/eaeg35/eg10/bfbefafffabaffaebafffafebfebbffffffabfafbg30/efeg33/effeg12",
  "9/bfafffffbabffffeffffffffbfebffbfabg16/aag10/eeffffffffbfbaffffeg27/bffbbffffffefefff",
  "eeefffeg20/efffefeg20/efeg45/effeg33/bffbbg18/effbabffffffaffbabffffffeafbbffeffeg25/e",
  "bfbfbg132/efefeg14/bfffbafeaffaafaebffffffeffeebffffffefeeefffffffeafeeffeeeg38/afeaef",
  "fffbfffffaefffffbfeffebfbefebfaefaafffffffeffaafffffffaffaafffffffeeefag31/efeebg127/a",
  "beeefffffffaffeefag13/eg18/eafffffffefeeafffffffeaeeffbg29/ebeeg11/efffeffabg10/afffff",
  "bbffffbfffffabg10/ag10/eeffffffffefefffeffebg36/affeffafeafbeg17/afeg15/effafbffffffef",
  "eefbffffffffeaffffeefbg24/effaffffffffebffefbbffbfffffffefffffebfebffffbbfbbfbffffffff",
  "effeefffffffeffefffffffffaeaafbafeg29/bg11/affaffeefafffffefffafeffebfbffabfaffbafffff",
  "ffeffeffffffffaffabg10/effbffeg29/bbfffffffffefefefefefffffffafffefebfffbbbfbffaefbebg",
  "31/aebg32/ebebfffffffffbfbg18/bg28/bfbffffffbffbfbfffffffbffbfbbg29/bfbbbg132/eeeaffef",
  "feffffffffeffefbeaeafffafag33/afffffbfefbg36/"]

/-- Packed bitset 50 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask50 : Nat := sunMask% [
  "g25/bfeg25/bfffffffffeg19/bg46/bfffffffbfffbfffffbfbg99/bg11/affffeffffffbg28/eg12/eff",
  "ffeg47/eg20/eg50/eg110/eeeg46/bffffeg30/bg34/eaeg46/bffffeffffbffffffaffffffbfffbfffff",
  "ffbfefbg463/bg26/ag11/ag11/bffeffeg165/efeg14/bfffbbffffffbfffbg20/efeffffffffafffffeg",
  "64/effffffffefffefeg32/eeeg166/bg16/eg33/ag11/afffffffeaefffbg51/abg16/bbffffbfffffebg",
  "31/efeffffffeg48/bg18/bg22/bg67/bg16/efffffebfeffffffbffbg10/efffeg10/efffffffffaeeafb",
  "afeg44/effeefffffffefffeg11/bfffffefffffffeg14/ebg10/effbffeg44/efefefffffffafffffefff",
  "fbbg10/bg79/bg71/bffffbbg168/eeg110/"]

/-- Packed bitset 51 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask51 : Nat := sunMask% [
  "g25/bg25/bfbfffffffffeg11/afffffffbg26/eg17/efag17/bg10/bg12/eg11/eg56/bfbffffffbg14/b",
  "fefffaffbffafaeg10/ag11/bg12/eg34/bg17/eg98/eg35/effeg23/eg20/eeeeg45/bffffag30/bg34/e",
  "ag36/eg10/bfbffag30/bfafbg324/eg55/eg45/eg36/bfffbg22/abg10/affffffffaffbffeg29/bfffbg",
  "151/bfffbfffbfffbfffbg31/bg287/bg50/ag11/afffffffeaefffbg30/beg19/ag17/bbffffbfffffabg",
  "10/bg10/eeg10/efffeffebg36/bg31/eg18/bfbffffffffeeg11/bg32/eg12/bg23/bffbffffbbffbfbg3",
  "3/bfbbfbbg31/bg11/bffaffeg14/effefffffabffffbafffffffeffeg11/abg10/effbg33/bg13/efffeg",
  "13/ebfffbfbfffffeffebg66/ebg11/bfbg59/bfbg12/bbg166/efeag14/effefffeeefffafag80/"]

/-- Packed bitset 52 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask52 : Nat := sunMask% [
  "g15/efffffffffbg27/bg21/affffeffbg25/beag18/bfffffffbfffbfffffbfffffffbg23/bg62/bfffff",
  "eaffffeffefffefeffeffefffbffffffbg21/bfbg10/effefffbg27/bg17/eeffffeeg94/eg80/effeg45/",
  "bffffeaffffeg16/bg43/bg47/bfbffefffafefffefeffffffbffbbffffffbffeg32/eg38/eg393/bg26/a",
  "g11/ag14/effeg26/bg136/efefeg14/bfffbbffag26/efeeefffffffeafffffeeg39/bffbfffffbfffffe",
  "efffffffeffefffffefffffeffffffffefffag59/bg128/bg50/afffffffefffafffffffeafeg33/bfeg15",
  "/effeg17/bbffffbffffffbg31/efefffffffbg42/effag20/ag29/effeg11/ag35/afffffffffbg23/bff",
  "fffffbg39/bfbfffbg46/efffeg11/efefffffffffbfbg11/eg11/afffbg47/bg15/efffffffffbg10/bbf",
  "fbffbffffbg33/bg35/bg68/bffbg183/eeag69/bfffbg36/"]

/-- Packed bitset 53 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask53 : Nat := sunMask% [
  "g17/bfffffffbg25/bfbg21/affffeffbg26/eag18/bfffffffbfffbfffffbg10/bbg80/bffeffbfeaffff",
  "effffffaffffefffaffbffbfbfbfffffffffbg11/bfbg10/eg34/bg14/effefffffeg17/eg74/effeg59/e",
  "g20/eefeg44/ebefffeafffbeg16/bfffffffbfffbg30/eag36/eg10/bfbffeffffbaffefbeg18/bfafbg6",
  "6/eg132/bfbfffffbbbg13/bfffffbfebg16/ag11/efffffffffbfbg189/bffbg23/ag10/baffffffffafb",
  "fffeg29/bfbg248/efeg12/eefffffbfeffefffffebffffeag10/bbg10/eg44/efffbg128/bffeg46/eag1",
  "1/afffffffeafeg32/ebfeg15/effabg16/bbffffbfffffabg21/eeg10/efffefffbg36/effffffffbfbg2",
  "0/eg18/bfbffffffffeeg11/affffeg30/ag33/bg11/bfbg33/bfbfffbg43/bffeffeefffffffefffafeg1",
  "4/bafffffffeffeg11/eg11/eg36/bfffffffffefffefefffffffffafffffebfffbg11/bg66/ebg73/bfbg",
  "13/bg29/bfbg135/eeag14/effefffeeefffbfeg33/bfffffbfffbg36/"]

/-- Packed bitset 54 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask54 : Nat := sunMask% [
  "g14/ccedffffffffddcg24/bfffffffefaf9fbcffffff8cffffcfbg19/bccfbg24/dffdfd99ff9dfffdbff",
  "fffffbff9fdffffffdg11/ddffddffffdffffffff9fdfdg18/bffdg14/ddg10/efdeffcdfecf8fdffd8fff",
  "bfbffbdfffffffffdfffffffff9ffbd9feffaffffeefbcffe9g48/dffccdfffffdg24/dfffefffffffdffe",
  "fdg12/dffcfdg36/ddffdg19/dfdfddcfefdg13/dfdfffffffffeefeffffefffcfdedg25/dccg135/99fbd",
  "fffffffcfffcd8ffafd9fff99ffffffbff8g20/99fbb9ffff8fcff8ag25/cdfeg398/bg11/bg15/ag11/af",
  "fbffbffffffffeffeg105/dfdfdfdfdfdffddg19/dfddg14/bfffdg21/dff9bfeg27/ecfecdffdfdfeedbc",
  "ffccffdg18/aafffbg27/ecfffffffefffefcfefdffffeddffffffcfdfeg15/dfffdfdfdg25/aeeeg15/9g",
  "17/9fffdfffffd9bg16/dg11/99fff9ffffffdfffff9bfff9g37/9fddg10/dg36/abffffffefff8bfaff8f",
  "eefeffbffffdg18/bafcfbg14/dg23/ddfbfbfffffffff9g31/edcfff9dcg21/cdcg35/eff8fdf8f8fffff",
  "effedg19/cffecbffffafffdeff9fffcg21/dffbg30/effeffaffffffbfffffffbffffffffeg11/aafafff",
  "aeffffffbfffbfeg21/aeg29/cffdffffff8fffffbfff9faffffdffffffcfdg13/99ffffffefff8fdfcfcg",
  "58/bff9fffd9bfefdfbffbfbg26/cfdfdffdg28/cdg38/eg11/bg23/9fffffffdfffefffffbfcg21/8feg1",
  "47/efeeffebfafffffffbffffffeffag13/bfffffffbfbfbfag11/bfffbg19/bfffbg12/"]

/-- Packed bitset 55 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask55 : Nat := sunMask% [
  "g14/ccedffffffffdfeg34/eg12/dffffcg22/cg30/dfd9fffdg13/bffdfdffffffdg11/dg41/bffdg14/d",
  "dg12/deffcffecfefdg13/dfffffffffdfffffffffdg14/eeffcg55/dcdg34/eg28/cg38/ddffdg19/dfdf",
  "dfcfefdg37/cfdfdg25/dccg135/ddffdfffffffcfffcdcffeffdfffddfffffffffcg32/cffceg25/cdfeg",
  "410/bg15/ag11/ag14/effeg186/bffeg31/effffffffefffffeeg22/afffbg27/eg23/efdg60/aeeeg15/",
  "9g17/bfffffffffd9g41/dfffff9g42/bg50/ag11/affffffffefeg27/afeg43/bg11/9g31/efcfff9fcg2",
  "1/cfcg42/bf9fffffffffdg19/dffffbffffffffdfff9fffdg21/dffbg30/effeffeg23/eg11/affeg15/b",
  "feg21/eeg29/cfffffffffefffffffff9fag11/eg15/bg11/9fdfefcg66/bffefdfbffffbg33/dg28/cdg7",
  "4/9g17/bfeg21/dg257/"]

/-- Packed bitset 56 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask56 : Nat := sunMask% [
  "g15/eg12/eg24/bg27/efbg21/eg32/bfffbfffffbfffffffbg65/bg32/effeffeefefffffefffbg30/bff",
  "fffffffeeffefffbg51/eeg175/effeg27/eg148/efffefeffeg17/eg32/eg29/effeg410/bg15/ag11/ag",
  "14/effeg186/bbg29/effeefffffffeefffffeg22/aafffbg27/effffffffeg14/effffffffefffeg49/ae",
  "feg135/bg50/ag11/affffffffefeg27/afeg43/bg11/bg31/efefffffeg21/efeg42/bfbg34/bg41/bg30",
  "/effeffeffffffbg16/eg11/affeg15/bfeg21/eg40/eg11/eg11/eg15/bg84/bbfffffbffffbg138/bg11",
  "/efffffbg23/eg149/effefffbfffffffffbg23/bg11/bg13/bfffbg19/bg16/"]

/-- Packed bitset 57 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask57 : Nat := sunMask% [
  "g15/dfdffffffffdg54/cg22/dcg29/dfdffff9fffffbg10/dfdg39/dg23/dg14/ddg16/dfffdfffdffdg1",
  "0/dfffffffffdfffffffffdfffffffffbfffffffbg56/dedg34/eg67/ddffdg21/dfdfcfffdg13/dfdffff",
  "fffffeefeffffffffcfdg28/cdg135/ddg10/cfffefcg53/cfffeg25/edg412/bg15/ag11/affbffbfffff",
  "fffeffeg115/dffdg67/bg42/eeffeffeg22/aafffbg27/eg14/effffffffefdg60/aefeg15/9g27/d9g29",
  "/99g16/9g56/dg36/ag11/affbffaffefeg27/afcg16/dg23/dffbfbg41/edcffffdcg21/cdcg40/dfbf9f",
  "ffffffffdg19/dffffbffffbfffdfff9fffdg21/dffbg33/effeg23/eg11/eefeg17/eg21/eg40/eg11/eg",
  "11/cfdg14/bg12/dfdg68/bffffdfbffffbg62/ddg374/"]

/-- Packed bitset 58 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask58 : Nat := sunMask% [
  "g76/eg28/eg32/bfffbfffffbfffffffbffbg62/bg35/effeefefffffeffffffffbg23/bg11/eeffeffebg",
  "52/eg46/eg86/eg41/effeg27/eg136/bbg10/efffeg11/bfffffffbg27/bfffffffeg29/eg413/bg15/ag",
  "11/ag14/effeg229/eeffeffeg22/eeg32/efffffffeg14/eg62/affeg15/bg28/bg29/bbg17/bg92/abg1",
  "0/abfffffffefeg27/afefbg41/bg11/bg31/efeg27/efeg38/efffafag29/efffeg17/eg24/bg43/bffff",
  "fffbg20/bbfbg11/bfffbg23/bg40/eg11/eg11/eg16/bg83/bbfffffbffbfbg336/ebfafffffffbffffff",
  "effag13/bfffffffbfbg15/bfffbg19/bg16/"]

/-- Packed bitset 59 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask59 : Nat := sunMask% [
  "g15/efbfbfffffbffag16/bbbfffbbbg21/aebfffffbg25/bfabfffffffbfffffffffbfffffffbffbbffff",
  "fbfffffffbffbbffffbg65/bffffffffefffafeffeafeffeffeffaafefffffeeffbfeffabffffbfbfffbfb",
  "fffffffffbfbfffffffffeeffeffebg27/bffffffffefffefeffeeffffeeg13/eg17/effeffffffffeg50/",
  "effffffffefffefeefeeg19/eeg19/eeg19/effeeg43/ebfbffeafaffeffeg13/bg11/bfbfffbfffafbg18",
  "/eefag45/bfbafefffafeffeebeffefffbffbbffffffbffafffbfbbbg15/bbbffffffeffffbg33/eg129/b",
  "fbfffafbbffffffbfbfbfffbfffffaffbffffffffbffbffffafffffffffbfabbfffffffefafbg187/bffbg",
  "23/afffffffbffbaffffffffefbfffeffeg26/bfbg128/efffefefffeg37/effeg20/eefeeffeg40/eg14/",
  "eefbfffbfeffebfffffffaffebfffffffeffaafffffffaffeg48/bffffffffbg17/bg11/bg11/bg17/bfff",
  "bg11/bfbfffbg37/bfbaffbfbbfbffffbfbg31/aafffffffeffbabffffffeefafbffffeg26/bfag11/bfff",
  "eg13/afffffffbg11/bfffbg17/efffffffffefefffffffbg36/efffefeffag11/affffffffag29/effeeg",
  "10/afbffffeg28/ag33/bfffffbfffffffbg21/bfbg11/bfffbg46/effeefffffeffffaffeg11/effbbfff",
  "fbbfeffeffffffffaffeg11/bg35/bbg13/eg11/abfabfebfefbbfffbfaffafbg35/bg31/bfabg247/efff",
  "fffefaffeffeffebfaffeffefbbeffffaffag20/bbfbfbg13/bfffbg36/"]

/-- Packed bitset 60 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask60 : Nat := sunMask% [
  "g15/efffffffffbg25/bfbg21/afffffffbg25/bfag18/bfffffffbfffbfffffbfffffffbffbg89/eaffff",
  "effeffeefefffffefffbffffbg23/bfbg10/effefffbg27/bg17/eeffffeeg94/eg15/efeg41/eg20/effe",
  "g45/bffffeaffffeg16/bg91/bfbffefffafefffefeffefffbffbbffffffbffag32/eg38/eg393/bg26/af",
  "ffffffbfffaffffffffefffffeffeg26/bg136/efffeg37/effeg20/eeffeffeg55/eefffffffeffeg11/e",
  "ffffffffeffaag59/bg128/bg49/eafffffffefffafffffffeefeg33/bfeg15/eg21/bg11/bg31/efeg53/",
  "bg11/affffffffag29/effeg11/ag35/ag33/bfffffbfffffffbg21/bfbg11/bfffbg46/eg17/eg11/eg11",
  "/eg11/bg77/bffbfffffffbbfffffbffbfbg69/bg255/efafffffffffbfbg17/bg39/bfffbg36/"]

/-- Packed bitset 61 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask61 : Nat := sunMask% [
  "g17/bg10/ag22/bbbg21/aebfffffbg27/ag18/bfffffffbfffbfffffbfffffffbffbg71/bg12/effffeag",
  "11/affffffffeffbffffbg23/bfbg10/eg43/effffffffeg101/eg128/ebfffffag21/bg11/bfbg28/eg48",
  "/bfbffffffffeffffbfffffffbfffbffffffbffafffbg19/bfbffffffeffffbg163/bfbfffafbbg14/bfff",
  "fffffbg11/bffffafffffffffbfabbfffffffffbg189/bffbg23/ag10/bag10/bfffeg29/bfbg128/efffe",
  "fffffeg37/effeg20/effeeffeg40/eg15/efffffbfeffeffffffffaffeffffffffeffaag10/eg48/bg128",
  "/bffeg46/eag11/afffffffeffeffffffeg26/bfeg15/eg21/bg11/bg21/eg11/efffffffbg36/efffeg58",
  "/eeg10/afbffffeg28/ag33/bg13/bg35/bfffbg49/eefffffefffffffeg11/effbffffffbfeffeg11/eg4",
  "7/bbg25/afffffebfffbffffffaffbfbg35/bg31/bfbg255/efaffffffffefffffeffeg11/eg39/bfffbg3",
  "6/"]

/-- Packed bitset 62 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask62 : Nat := sunMask% [
  "g17/bg27/bfffffbfbg21/afffffffbg27/affffffffbg17/bg17/bffbfffffbg83/eag10/eeg11/bffffb",
  "fffffffbg15/bfbfffffffffeeg52/eefffffeg34/eg59/eg15/efeeg41/eg19/effeeg50/efeg111/bfbf",
  "fffffffefffebg10/bbffffffbffafffbfbbbg15/bbbffffffeg38/eg420/afffffffbfffag14/effeg26/",
  "bg140/eg40/eg20/efffeffeg76/bg14/bbg59/bffffffffbg17/bg23/bg17/bg17/bg47/bffbg40/eag11",
  "/abfffffffffeg33/bfeg15/eg21/bg11/bfffbg17/eg11/eg53/ag11/affffffffbg32/eeg10/affffffe",
  "g28/ag39/bfffffffbg21/bfbg11/bfffbg64/eg11/eg11/eg11/bg88/bbfffffbffbfbg69/bg255/efeff",
  "ffffffebfafffffffbbfffffaffag21/bfbfbg13/bfffbg36/"]

/-- Packed bitset 63 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask63 : Nat := sunMask% [
  "g45/bfffffbg23/ag35/ag26/bg17/bffbfffffbg65/bg12/bffffeg11/eeffffffffeffbffffbfffffbg1",
  "7/bg11/eeg52/eg38/effeg59/eg135/efeg62/effeg45/bfbffffffffeg23/bffafffbfbg17/bffffffff",
  "eg38/eg135/eg55/eg11/eg216/ag10/bag14/eg29/bfbg284/bg14/bg60/bffffffffbg17/bg23/bg17/b",
  "g17/bg91/eag11/afffffffeffeg35/eg15/eg13/ag23/bg17/eg11/eg53/eg11/ag41/eeg10/affffffeg",
  "28/ag47/bg21/bfbg11/bfffbg49/eg11/effeg11/effbfffffbffeffeg11/eg47/bg26/bbfbbg11/bfbff",
  "bg69/bfbbg254/efaffffffffebfaffeffeg11/ag39/bg40/"]

/-- Packed bitset 64 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask64 : Nat := sunMask% [
  "f2632333f333e2ff63737f33eafbaff37f3322ea2b2f72f723eb3b226223f362abffffff63f263g12/2fef",
  "f3g12/2f62f3266333efe3276f6327aff2676f7627ff7227ffffff3fef27ff72273f7b3fffffffff7fa7g2",
  "4/3ff3f7g12/2fe2272f6337e26323a2762fa2f2636b62236f722bf26f33aafaab33f227326a2b226233f3",
  "63a3ffffffffeeeg31/22f223266333e2f3236e76f7eff66f637623eaffaff2723322f32333f3772a7a6f2",
  "f7223f373b3fffffff3f2f3g12/22fff3g12/26f2a32673f7eaebabf262ag13/eafabbf373b323e2af6f72",
  "a7666eef2363b7f362ffffffff6362ebg12/22eaf3g12/22efa3266fb3e26333baeaabe2f663ffffff7773",
  "33ffffff33f333aafaaff66a2b337333fbfaffffffff637a6bg12/32f2f3g12/2262f3fffffff26bfb22fa",
  "fba2fafb636afb737bfbf37bfb32eafb227aff226afbaaeafbff6afbg24/2aeafbg12/266efb666bfff2ef",
  "f332fff3f2fff3f77ff3f27ff3f26ff332fff3327fff3f6ffb77eff7f36ffbfffffff36ffbg12/76fff7g1",
  "2/326ff3366ff3e36b23227a23a2fb63ffffff627a23ff6a332feaf3f67eef22fa2b337b33f36aa3ffffff",
  "636a63g12/aaeafbg12/226f23ffffffef6ff72a6a33fafafbfb6aff6a7f3ffaeabb3bff33ffffff3b7b3b",
  "7e6e77fb6ab3g24/2aeeg14/2a6a333f7b33g15/663ffffff62f223f2e23366e667227227f36a2b226223f",
  "362afffffff636a73g12/a6e2f3g12/aaeafbf66b33e26f2f626f2fe2ff6f63ff2f6b7f2ff27f3feaefaf6",
  "27f2f626f2f737f3ff36fafffffff636f6g13/72eg15/626f2fe66fbfe26363266267f3f37f636267f2726",
  "3f26f7322e763ffffff226a6bf2766bg12/63e263g12/22e2fbg18/6ef777efebafffffffaffaefefebafe",
  "ffaafffeebfafeeafaffaffafeaaffffeffffeaafffffffefefeg13/efeeg14/afeaafffebbff77777f777",
  "77f7f777ff77g17/77ff777fff77f7ff77777g13/77777g13/7f7f7g13/77777f7f77fe2672faaeeafaafe",
  "ef63662g14/2e62f3b7f7ff26eaf626f2ffbeeafffffff6366g15/2e6g14/226e2f37773fe6e3ab26622ba",
  "6f26f6f62ff66732bf7733bafef2b26722f266f3b66e26ff773bbfffffff7e26bg12/2ee2fbg12/bffbbb2",
  "7633beff323ff6223ffffffef6223ffffffff6233ffffffaf7227af6a2faf62f3ff66efffffffefe2e3g12",
  "/afe2f3g14/622fffe33bfffffff37333fbfbfbf373fff3733bf77333f3fb33fb733ff37b3bf373f3f37bb",
  "3fffffff37373g37/773ffe273f7226227a2f2e76362af6272affa623722e227627227226a3f226227f762",
  "a7ffffff676677g12/22f2f7g13/a62b72663bff26bf36f6bf3a2faf3e36af362faf3f36af322eaf72f7af",
  "7226afb226ff3f36af3ffffff7f7ff3g12/22eafbg12/236af33f6bf3f37b33737333b3f373737f33737f3",
  "fffffff33f33333733733fb3bbffbbbf773b3ffffff7f7773g12/33f3f3g12/337333ffffffef6f6b276f2",
  "bafff6b776ffb667f2bf66f3be6ef7f2f7f3f66ff6f26effbf76fabffffff676f6bg12/beeg15/266f2bfe",
  "6f3be26b2b6262fbffffff63622b62fa2ff2623b72e22bf2722f626e2ff6722bg12/73737g13/73f3fbg12",
  "/62622bffffff"]

/-- Packed bitset 65 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask65 : Nat := sunMask% [
  "f2632333f333e2ff63737f33eafbaff37f3322e2232f72f7236b3b226223f362a3ffffff63f263g12/2fef",
  "f3g12/2f62f3266333ef63276f6327aff2676f7627ff7227ffffff3fef27ff72273f7b3fffffffff7fa7g2",
  "4/3ff3f7g12/2f62272f6337e2632322762fa2f2636362236f7223f26f33aafaab33f227326a2b226233f3",
  "63a3ffffffffeeeg31/22f223266333e2f3236676f7eff667637623eaffaff2723322f323337377227a6f2",
  "f7223f373b3fffffff3f2f3g12/22fff3g12/26f2232673f7eaebabf262ag13/eafabbf373b323e2af6f72",
  "a7666eef2363b7f362ffffffff6362e3g12/22e2f3g12/226fa3266fb3e26333baeaabe2f663ffffff7773",
  "33ffffff33f333aafaaff66a2b337333fbfaffffffff63726bg12/32f2f3g12/2262f3fffffff26bfb227a",
  "fba2fafb636afb737bfbf37bfb32eafb227aff226afbaaeafbff6afbg24/22eafbg12/266efb666bfff26f",
  "f332fff3f2fff3f77ff3f27ff3f26ff332fff3327ff73f6ffb776ff7f36ff3fffffff36ffbg12/76fff7g1",
  "2/326ff3366ff3e36b23227a23a2fb63ffffff627a23ff6a332feaf3f67e6f22fa2b337b33f36aa3ffffff",
  "636a63g12/aaeafbg12/226f23ffffffef6f772a6a33fafafbfb6aff6a7f3ffaeabb3bff33ffffff3b7b3b",
  "7e6e77fb6ab3g24/2aeeg14/2a6a333f7b33g15/663ffffff62f223f2623366e667227227f36a2b226223f",
  "362afffffff636273g12/26e2f3g12/aaeafbf66333e26f2f626f2fe2ff6f63ff2f637f2ff27f3feaefaf6",
  "27f2f626f2f737f3ff36fafffffff636f6g13/72eg15/626f2f666f3fe26363266267f3f37f636267f2726",
  "3f26f7322e763ffffff226a6bf27663g12/636263g12/22e2fbg18/66f777efebafffffffaffaefefebafe",
  "ffaafffeebfafeeafaffaffafeaaffffeffffeaafffffffefefeg13/efeeg14/afeaafffebbff77777f777",
  "77f7f777f7777g16/777f77777f77f7ff77777g13/77777g13/7f7f7g13/77777f7f77fe2672faaeeafaaf",
  "eef63662g14/2e62f337f7ff26e2f626f2ffbeeafffffff6366g15/2e6g14/22662f37773fe6632b26622b",
  "a6f26f6762ff66732bf7733b2fef2b26722f266f3b66626ff773bbfffffff7626bg12/26e2fbg12/bffbbb",
  "27633beff323ff6223ffffffef6223ffffffff6233ffffffaf7227af6a2faf62f3ff66e7ffffffef6263g1",
  "2/afe2f3g14/622fff633bfffffff37333fbfbfbf373fff37333f77333f3f333f3733ff37b3bf373f3f373",
  "b3fffffff37373g37/773ffe273f7226227a2f26763622762722ff2623722e227627227226a3f226227f76",
  "2a7ffffff676677g12/22f2f7g13/2623726633ff26bf36f6bf3a2faf3636af362faf3f36af322eaf72f7a",
  "f7226afb226ff3f36af3ffffff7f7ff3g12/22eafbg12/236af33f6bf3f37333737333b3f373737f33737f",
  "3fffffff33f333337337337b3bbffbbbf773b3ffffff7f7773g12/33f3f3g12/337333ffffffef6f6b276f",
  "2bafff6b776ffb667f2bf66f3b66ef7f2f7f3f66ff6f266ffbf76fabffffff676f6bg12/beeg15/266f2bf",
  "66f3be2632b6262fbffffff63622b62722ff2623b72e22bf2722f626e2ff6722bg12/73737g13/73f3fbg1",
  "2/62622bffffff"]

/-- Packed bitset 66 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask66 : Nat := sunMask% [
  "g13/afffbfffffffafbfffbfffffaeafbfffffffbebfbfffffffbeafffffffffbfag35/afbffebfbffefef",
  "ffefafffffeg10/bffffffffbfefafffffaffffbbg11/ag43/bffbffbfefbffbfbeffafeaffefaeg10/aff",
  "fafffffafbbffbffaffafaeffffffffbfbg11/eeg34/bfffefbffebfbefeefefffffeefffffffebffbffff",
  "fffeeffeffbfffffbfbfffffffffbfbbg10/eg32/affaabaefbg26/effeg18/effeeeg10/eeffffffffefe",
  "eeg31/efffefeeffffebefffbaeebfeefeg12/bbfffffffbffbbfaffbg25/ebfefbg30/affefbfffffffbe",
  "bffaffaffabfafbg13/bfbffbbfafbg66/afffffefebg123/bfbefbafaafbefbeffffffffafabbfffabfff",
  "feffffffeffafaaffffffffbfaaffffffffbfbebg30/bbffabffffffefefffaaeabffafafbg19/bffbbfff",
  "ffffbfbbbfffffffbebbg43/abfbbfbffbfbg17/bffffffeafbbbfafbbffffffffafffffbfbabfffffffff",
  "bafffffffebfbfbg30/abfbfbfeg130/bffbfffffbfffffffffbfffbfbffffbbfffbfffffffbfffbg19/bf",
  "bg44/effbefffffffeffaefffffffeffaffffffbfffeeag10/bbg10/aafffffffefefeg31/effeaffffbg1",
  "22/efefeg44/aeeaffffffffbeeafffffffebeeg32/abfeefbfffbfffefeffeeeaffefeg12/bbffffffffe",
  "fabfeffeffeefbbg10/bg47/bbffefbbeffbg28/eag17/bg10/eeffffffffefeafbg33/affffebfbg13/bf",
  "bg11/bbffffbbffbfbbffffffffbfbbg20/bfbg41/bffebfbffabeabfabffefffffffebfabfffeabfabeba",
  "ffbffaffbeag11/ag10/eeg36/bfafebffffefffefeg15/ebfffbfbffffaaeg38/bg30/abfffbfffffffbf",
  "bg21/bg10/bffbfbg21/bg44/bbfbfbg126/ebebefeaeag14/effebffaeabffaefaffaffag26/bfbg33/bf",
  "ffbffffff"]

/-- Packed bitset 67 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask67 : Nat := sunMask% [
  "g17/bfffffffeg25/bfbffffffffeefffffffffbg37/eg10/efefffefafffffeg23/ag10/bbg11/eg46/bf",
  "fbfefbffbfbfffffeaffffaeg10/efffffffffafbg11/aeffffffffbfbg12/eg34/bfffeffffefffefeffe",
  "fffffeefffffffeg50/eg32/effeefeeg28/effeg22/eeg62/eeffffebefffbfefbfeg24/bffbg31/ebg47",
  "/bfbffaffaffbffbfbg19/bfafbg318/efefffefeffffffeg92/eg35/eg27/ag11/afffffffeffffbg30/a",
  "bfffbfeg161/bg15/bg19/bg286/efeg49/afffffffffefafffffffefeg33/afffefbfffffffffeffffeg3",
  "0/abg10/bg11/bg55/eg50/bg10/eeg13/bg33/affffeg42/bg33/bg46/effbffaffabfafffefffffffeff",
  "eg12/eg10/eg11/ag11/eg36/bg13/eg17/eg12/ag39/bg30/abg11/bfbg59/bg44/bbfbfbg132/efeag14",
  "/effefffffffffag82/"]

/-- Packed bitset 68 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask68 : Nat := sunMask% [
  "g13/eg24/eg23/eg59/efefffefbfffffeg21/efag67/bffbffffffbg11/bfffffeg20/bfbbffbffbffffb",
  "effffffffbg49/bfffefbffebfbffefffffffffefffffffeg18/bfffffffbfffffffffbffbg43/affbabae",
  "fbg26/eg83/efffffeefffffbefffffeffffeg23/bffbbfag115/bfbg199/bffffbffbfffffbg92/bbfffb",
  "ffffffefefffefeffffeg26/bbg10/bbg54/afffffbg29/eg18/bffffffffag11/ag43/abfffbfeg484/eg",
  "51/ag11/ag47/efbfffbfffffeffffffffeg26/effeffeg73/effbg47/bg10/eg53/eg16/bg25/bg77/bff",
  "fffbg12/eg23/efffffaffffbg60/bffffbffffffffeg17/eg12/bg70/abfffbg114/bbfffbg126/efefff",
  "efebg14/eg12/beffffag76/"]

/-- Packed bitset 69 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask69 : Nat := sunMask% [
  "g17/bfffffffbg12/eeg11/bfbffffffffeeg11/ag35/afffffffbffefefffefafffffeg19/bfefag10/bb",
  "g58/bffbfeffffbfffffffeag16/efffffffffbfbbffbffaffffbfffffffffbfbg12/eg34/bffffffffeff",
  "fffeffeg98/effeffeg55/eeg20/effeg38/efffffebefffffeg20/bfffffffbfffbfag28/ebg47/bfbffe",
  "ffbffbffbfbg18/bffafbg66/efffffefeg124/bfbfffffbaffffbeffffffffbfffbfffbbg11/effffbg11",
  "/eeffffffffbffeg187/efffbg23/ag10/bafffffffebfbg32/abfbg248/eg11/effbefffffffeffeg10/e",
  "eeg10/bg11/ag44/effeg128/efffeg46/eag11/afffffffeffeg32/affeffbfffffffffeffffeeg29/eff",
  "effeg73/eg31/eg29/eeg11/afbg33/affffeffbg15/bg17/bfffbfbg33/bfbg47/bffefeeffafffefffff",
  "ffefffbffffbffeffbafffffafffeeg11/eg11/eg36/bfffffffffefffefeg15/ebfffbfbffffabeg38/bg",
  "30/abg73/bg44/bbfbg134/efeag14/effefffaebfffbeffffbg29/bg46/"]

/-- Packed bitset 70 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask70 : Nat := sunMask% [
  "g13/ag23/bfafffffffffbfbg23/ag35/ag10/efefffefffffffeg19/bfffbg67/bffbffffeffffbfffffe",
  "ffffffffeg20/bffbfffffbffaffeffffffffbg14/eg43/eg14/effffffffeg83/effeffeg54/efeg70/ef",
  "fffeeffffefeg25/bfeg31/eg35/eg44/bffafbg72/efeg124/bfbfffffbfffffbfffffffffefefffffbbf",
  "fffeg21/bffag11/eg43/efeg10/efag21/bffbbfffffffbfbbbg54/abffffbffffbg24/eg24/bffag11/a",
  "fffffffeffbg32/abfbg488/eg51/ag11/afffffffeg41/bfffbfffffeffeg32/effeffeffeg70/eg32/bg",
  "28/efffffffffeffafbg33/affffeffbg33/bbffffbbg34/bg45/bfbffffeffffbffeg10/efffffbfffffb",
  "affbffbfffeeg23/eg36/bfbfefffffeg21/effffffbffffabg70/eg120/bfbg128/efefeffefbg14/effe",
  "fffbffbffbffaffbg31/bg33/bg10/"]

/-- Packed bitset 71 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask71 : Nat := sunMask% [
  "feffef7ff77ff6g23/7eg10/7ef7fffffffffefeg43/6ff7f767ff7fefef6f6f6ffffffb6fffffffff7f7f",
  "ffffff3fff3g49/3ffbg14/3ffb7f6ffb3ffafffffeffbfffff6g11/7ffbfff3fbffbbffffb7fbff2fffff",
  "fff3ffa7g46/2ff6ff3beafbffeeg16/eeg10/affbffbbfbfffafbfffffffffbffbg25/bffffbg12/effff",
  "faffbg33/3f3f3f7f3fffff3f7f6g41/7g17/afff7f6fffbf26f3ffeeffffff77g20/3ff33fag47/2f7f3g",
  "13/ef7g10/6g21/777ffff7fffb37ebfbe77ffff36bfbg36/6g17/3g13/efffbg22/7ff7ff73ffff3bf7ff",
  "fff6ffbffffffff6g27/7ffff7g18/bffffbebffbf2f7b7ffefb7ffffffffefffffffb7b7g24/bffbg25/a",
  "afbfbg12/2aff3fffffffef6fffeeeffffefbg20/3bff33fffffffb7b3bg36/aag16/2afff73fff3bg24/e",
  "ffffffbffbffffffffbfbfffbfbaffffffffbffag25/aefbg14/aafbfffeg484/eeg50/ag11/ag26/eg20/",
  "bfbfffbfffffeffe77fff6f76g14/777ffffff6ff6776ff67f7ffffffff77g28/ef7g24/7feffbbg27/733",
  "3ffffffff73b7ff7b3fffffffff6g27/effbf3g15/77ffff33bg13/bg12/777ff7733ff7fb3ffb7f7ff37g",
  "10/7g55/3fff3fbffffff7ff3g10/77fffffffbf737fb3ff3fb37f3fbg13/7g45/bb737fbg123/7ff7ffff",
  "ffff7f77fffffff77ff7g13/b3fff7g13/7fff7g24/3ffbf3g13/3ff77ffffffefffff7f6g15/667ffff7f",
  "ffbe7efffef7ffff6g12/7g45/eefffffefffbe26b2f6e63g14/66ff7ff37f3bf3effbf2732g43/73fbg14",
  "/62f3afffffff"]

/-- Packed bitset 72 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask72 : Nat := sunMask% [
  "fffffffff7fff7g23/7eg23/eg45/efffffe7ffffefefef6f6ffffffb6g11/7fffffff3fff3g52/bg14/3f",
  "fb7f6ffb3ffffffffeffffffff6g11/7ffbfff3fbffbbffffb7ffffeffffffffbffag47/7ff6ff7beafbff",
  "feg16/eeg10/bffbfffbfffffbg11/bffbg43/efffffaffbg33/3f3f3f7f3fffffff7feg59/bfff7f6fffb",
  "f26ffffeefffffff7g26/ag47/2f7f7g26/6g21/77fffff7fffb37fbfbf77ffffbeffbg186/ebffff2ffbf",
  "ffefbfffffffffefffffffbfb7g54/efbg14/3bg10/ef6g33/3fff33g10/bbg54/2ffff73fff3bg24/efff",
  "fffbffbffffffffbfffffbffag11/ag26/eg16/affffffeg484/eeg50/ag11/ag26/eg22/bfffbfffffeff",
  "efffff6f7eg14/7f7ffffffeff6ffeffeg11/7g29/eg28/effbg28/7333ffffffff7ff7ffffbfffffffff6",
  "g30/bf7g15/77ffffffbg13/bg13/77ff7f3bff7fbfffffffffbg11/7g55/3fff3fbffffff7ff7g10/77ff",
  "fffffbf777fffffbffbg18/7g46/b737fbg135/7f77g30/7g45/bf7g13/bff77g126/ee6fef6e67g14/6ff",
  "f7ff77f7ff7effff67f6g44/7g16/7g11/"]

/-- Packed bitset 73 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask73 : Nat := sunMask% [
  "fffffffff7fff7g23/7eg10/7eg11/eg48/7f7e7ffffefefefffefffffff6fffffffff7f7fffffff7fff7g",
  "67/3fff7f6fff3ffffffffeffffffff6g11/7ffbfff3g10/b7ffffeffffffffbffbg47/3ff7ff3beefbfff",
  "eg16/eeg23/eg14/bg30/bg18/affbg33/7f3f3f7f7fffffff7f6g59/efff7fffffbf66ffffeefffffff7g",
  "74/6f7f3g13/eg12/6g21/7f7fffffffff7fffffff7fffffeg71/eg26/7ff7ff77ffff7ff7fffffeg11/eg",
  "32/7g23/beg12/eg11/eg10/7g54/afbfbg12/3bg12/6g33/7ffff7g66/3ffff73g29/effffffbffbg14/b",
  "ffaffffffffbffag26/eg16/bg491/eeg50/ag11/ag26/eg22/bfffbfffffeffefffff6ff6g14/7f7fffff",
  "f7ff6ff6ff6g11/7g29/ef7g26/effbg29/333g11/7ffffbfffffffffeg32/3g15/77fffff3bg13/bg12/7",
  "f7ff7733ff7ffffff7ffffbg11/7g55/3fff3fbffffff7g13/77fffffffbf77fff7ffbffbg67/37fbg135/",
  "7f77fffffff77ff7g66/3g13/bff77g31/77ffff7fffbf7ffffff7g74/bg120/"]

/-- Packed bitset 74 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask74 : Nat := sunMask% [
  "ffffefffff7ff6g36/eg64/7ff7fffef6fff6ffffffb6g11/7g61/3ffbg14/bffbff7ffbfffbfffffeffff",
  "ffff6g18/3g11/7fbffaffffffff3g50/6ff7ff7bebfbg39/bfffffbfbfffffffffbg28/bg23/affbg49/7",
  "feg59/bfff7f6fffbf76f3ffeeffffff77g76/7f7g26/6g21/77fffff7fffbfffffff7ffffffebg38/6g17",
  "/bg132/bfffffffbfffffb7ffffffffefffffffb7g26/bffbg25/befbg18/7fffffffef6g10/eg35/bffbg",
  "37/aag16/bbfff73ffffbg24/eg24/bffag11/ag25/aefbg14/bbfbfffeg484/eg51/ag11/ag26/eg22/bf",
  "ffbfffffeffe77g21/777fffffffff67feffeg11/7g29/ef7g26/effbbg27/7333g15/bbfffffffffeg30/",
  "bf7g15/77ffffffbg27/77ff7f3bg26/7g55/3fff3fbffffff7ff3g10/77fffffffbf7fffffff3ff37g17/",
  "7g46/bf37g125/7ff7ffffffff7ff7fffffff77ff7g61/3ffff7g13/3ff77g126/ef6f6ffff3g14/6fff7f",
  "f37f3ffffffff27g45/73fbg15/3g10/"]

/-- Packed bitset 75 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask75 : Nat := sunMask% [
  "g13/6g35/7eg11/eg50/7e7ffffffefffff6ffffffbg74/3ffbg14/bffbff6ffbfffafffffeffffffff6g1",
  "8/3g11/7ffffeffffffffbffbg47/2ff7ff3bfafffffeg34/bbfbfffag11/bg28/bffffbg18/affbg47/7f",
  "7f6g41/7g23/efffbf66f3ffeeffffff77g76/7f3g173/7ff7ff7ffffffff7fffffeg39/7ffff7g23/bfff",
  "fffff7bfffeg11/efffffffbg56/bafbfbg12/bbg12/6g87/ag17/bffff73g29/effffffbffbg14/bffag1",
  "1/ag25/aefbg14/bffbfffeg485/eg50/ag11/ag26/eg20/bfbfffbffffffffe77g23/7fffffffff6777ff",
  "7g11/7g29/ef7g30/bg27/7333g16/bg42/3g15/77fffff3bg32/773fffffffff7g72/3fff3ffffffff7g1",
  "3/77fffffffbf7fffffffbfbbff7g15/7g45/bbf37g137/7ff7fffffff77ff7g13/bg47/3ffff3g13/3ff7",
  "7g41/bffffffff7g74/bf77f7ffff3g14/77ff7ff37f3ffffffff373g44/73fbg15/3f3bfffffff"]

/-- Packed bitset 76 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask76 : Nat := sunMask% [
  "g13/ag11/bffbffffffffbfafffffafffbfbbg22/ag34/eaffffffbfffefffffeg12/efffffeffffffffbf",
  "fffffffafffffbg56/bffbffffeffffbfffffbfeeg10/eeg11/bffbfbbffffafffafbfffffffffbfbg11/e",
  "eg34/effffffffeffffffffeffeg35/effeg59/effeg125/ebebfffaeafffeffeg20/bffffeafaeg25/eff",
  "aeg33/eg10/bebfffafaffbeg11/bfffffbfbffbffaffebfaffeeeeg62/efeg124/bfbeffafbeg14/bffff",
  "fffbbffffffffeffeffafbfffffffffbfaag11/eg68/bffbffffffffbffbg20/bfbg44/bbfbbfbg29/effe",
  "affeefffeffeefeffffffbeeag10/aafffffffeffag32/bbeaffffffbg13/efffffefffffeg17/efffffef",
  "eg59/efffefeg123/eg11/afffefefffefeffeffffefffaffeefeffeffefeaeg10/ag44/bfeag128/efffe",
  "g44/efeag11/afffffffeffeg32/bffeffbfffbfffffeffefeeg10/efffeg14/effefeeg28/eg44/efffag",
  "15/eeefffffffffebffffffffeg19/eeefffffffeffaeg33/eabfffeg16/bg11/bffbffffbbffbfbbfffff",
  "fffbg11/bfbg11/bg45/bfffffbfaefbbffefffeefffbffaffbfbfffbfbaffbfaafffeeg10/eeg11/eg35/",
  "bbfbfefbfffefffffefffffffffefefffebfefffbfbffabfag22/eag44/bbfag20/bbg11/bffbfffffffbb",
  "fbbg22/bbg44/bfbbg127/efefeffefaffffffffefeeefeffeaffbebbffbffaffbfbffffeeeg22/bg33/be",
  "fffffffff"]

/-- Packed bitset 77 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask77 : Nat := sunMask% [
  "g25/bffbg22/bbg22/ag34/eaffffffbfffefffffeg27/bg14/bg59/bffffeffffbfffffbfeg12/eg11/bf",
  "fffbbg10/bfffffffffbfbg11/eeg43/effffffffeg101/effeg125/ebeffffaeeg33/ag28/effeg34/eg1",
  "0/bfbfffffbg26/bffafffbg70/efeg124/bfbfffafbg15/bffffffffbg11/effffbfffffffffbfaag11/e",
  "g68/bffbg11/bg20/bfbg45/bfbbfbg29/efffbg23/ag10/bafffffffeffbg33/bfbffffffbg241/eg15/e",
  "fffffefeffeffffffffaffeefffffffefeaeg10/ag47/eg128/efffeg46/eag11/afffffffeffeg35/effb",
  "fffffffffeffefeg30/effeffeg28/eg48/ag27/eg29/eeeg10/ag34/eabfffeg28/bg13/bg35/bg53/eff",
  "bfffeg11/bg10/bafffffafffeeg60/bfffffffffefffffefffffffffefffffebg10/ag72/bg250/efefff",
  "fefaffffffffefffffeffefffbeg17/eeg57/befffffffff"]

/-- Packed bitset 78 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask78 : Nat := sunMask% [
  "g13/ag25/efffffafffbfbg23/ag35/ag10/efffffeg27/bg71/bffbfffffffffbfffffbg29/bg11/eg11/",
  "bg58/effffffffeffeg35/effeg59/effeg127/effffeeefffeg29/efeg29/eg53/eg26/bffaffeffeg68/",
  "efeg124/bfbfffffbg23/bbg26/bfaag11/eg80/bffbg20/bfbg44/bbffbfbg29/eg24/bffag10/bafffff",
  "ffeffbg32/bbfbg488/eg48/effag11/afffffffeg35/bfffffbfffbfffffeffefeg30/effeffeg73/eg32",
  "/bg28/eeffffffffeffag35/affffeg36/bbffffbbg34/bg45/bfffffffefffbffeg16/bfffffbaffbfbbf",
  "ffeeg23/eg36/bfbfefffffeg21/effffffbffffabg118/bffbg23/bg45/bfbg128/efefeffefag14/effe",
  "fffbffbffbffaffbfbg29/bg33/bg10/"]

/-- Packed bitset 79 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask79 : Nat := sunMask% [
  "g39/bfffffafffffbbg22/ag35/affffffbg22/eg14/bffffffffafffffbg59/bfffffffffbfffffbfeg11",
  "/eg17/bfffffbfffffbfffffffffbfbg11/eg53/eg38/effeg59/effeg132/efeffffffeg25/eefeeg25/e",
  "ffeeg44/bfbfffffag26/bffaffebfag68/eg132/eg55/eg12/eg215/ag10/bag10/bg33/bfbg26/efffff",
  "eg17/efffffeg65/eg161/bg14/bg59/bg179/eag11/afffffffeffeg38/bg12/efeg11/eg21/eg31/eg65",
  "/eg41/eg11/ag35/ag47/bg21/bfbg11/bg53/effbfffeffffeffffffeg10/bfffffbbffffeg59/bbg43/b",
  "ffbg69/bfbg255/efaffffffffeffeffeffefffbg19/eg23/bg33/bg10/"]

/-- Packed bitset 80 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask80 : Nat := sunMask% [
  "g13/eg25/afffffafffffbbg22/ag35/affffffbfffefffffeg12/eg14/bg14/bg59/bfffffffffbfffffb",
  "g41/eg11/bg67/effeg35/effeg59/effeg127/effffeeefffeg61/eg46/effffafafffeg22/bffbffebfa",
  "ffefeeg62/efeg130/eg55/eeg11/eg83/bg22/bg45/bffbfbg41/efffefffffffffefag10/bafffffffef",
  "fbg35/bg26/efffffeg17/efffffeg65/eg414/effag11/afffffffeg41/bfffbffffffffefeg11/efffeg",
  "17/eg97/eg10/eg29/eeg11/ag35/affffeg37/bffffbbg22/bg11/bg53/effffffefffeg18/baffffbbff",
  "feeg59/bbg43/bffbg116/bffbbg23/bg44/bfbbg129/efeffefaffffffffefeeefeffefffbefbg15/eeeg",
  "22/bg33/bg10/"]

/-- Packed bitset 81 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask81 : Nat := sunMask% [
  "f2ff27fbfb7ff2g31/bfff3eb3fffffag33/eff7g15/bf7f6ff3fffe7f7ff6fffeg16/7g60/3ff3f7g12/b",
  "ff3f76ff3f7f2fffffa7ffffeff6g15/7ff3g14/6f6ffffffff3fff7g43/bff2ff7ff33fafffffffeffeg3",
  "0/bfbffaafaffaffffbfbg28/affffbg15/effeffbfffbfffffeg41/6fffffffff7g31/2fffbg13/bfffff",
  "efff3f66f7ffeeefffeff7bg27/eg12/73g33/7f3g13/7f7g10/effffbfag21/bfbfbffffffebfaffefeef",
  "fafffffffeg27/efeg21/efeg124/bffbfff7b7ff3ff7bg15/b3g24/7f3ffb7g24/bafbfbg13/7ff77ffff",
  "ffff6ff7fffffffefffbfffffffeff7g19/3b7b3fffff77g30/aaeg15/bbfe373f7ff3g24/6ff77ffff7g1",
  "5/bef2fafff2fffefag25/aee3g14/bbfbfffe7fffff7fffffffffe6g10/6g17/6f7fff666g10/7g47/7ff",
  "ffe66g301/77g31/7f7f7g13/7ff77f7f77ffefffffeg44/afefffefffffag49/bfffbffff7effe76g21/7",
  "77ffffffff667f6f777f7fffff7ff7g29/ef7g20/6f77fffff737g26/73b3g12/bf6affeffff3ffeg27/ef",
  "e3f3g15/23fffe3g33/7733fffffffff7ffff77bfffffffff7ffbg50/773fff27ff7fefe7ff2ffefffffff",
  "77fffffbfbf7ffffff73fb3ff66e7fbfffaffffff7g45/bbf3e6fbg122/77f77fffffff3ff7bffffff77ff",
  "7g19/bbfbfffffffbf7fff7g24/37fff3g13/3fb77g127/66f6ffef2g14/66fe7ff37f3ffffffff27aff66",
  "6eefffff2g31/73fbg15/3f2afffffff"]

/-- Packed bitset 82 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask82 : Nat := sunMask% [
  "ffffeffffffffeg36/eg41/eg29/efffffeg81/bffbg14/bffbfffffbfffbfffffbg44/effffffffbg59/b",
  "g10/eg30/bfbfffafbfffffffffbg28/bg23/effbg51/eg41/bg17/bfffffeffffffeffffeeffffeg108/e",
  "g28/bfbffffffffefffffffeg11/eg27/eg23/efeg124/bfffffffbg23/bg27/bffbg25/bafbg28/eg10/e",
  "g35/bfbbg37/aaeg15/bbffffbg29/eg27/ag11/ag25/affbg14/bffbg495/eg44/ag11/ag49/bfffbffff",
  "feffeg35/effeg44/eg32/bg28/bg28/eg30/bg22/ebg35/bbg86/bg11/bffeg16/bfffffffffbfbbfffeg",
  "60/bbfbfeg213/bg18/bfbg137/bg21/bffbffffffffbfbg45/bfbg15/bg10/"]

/-- Packed bitset 83 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask83 : Nat := sunMask% [
  "ffffefffff7ff6g35/7eg41/eff7g17/7f6ff7fffefffff6g81/3ff3g14/bff3ff6ff3fffbfffffaffffff",
  "ff6g18/3g16/effffffffbg50/6ff7ff3bfbg41/bfbfffafbfffffffffbg28/bffffbg18/effbg51/6g41/",
  "7g23/efffbffeffffeefffffff7bg75/7f3g15/7g256/7bg23/bg56/bafbfbg26/eg14/bg34/bg37/afeg1",
  "5/bfffffbffffbg24/eg27/ag11/ag25/affbg14/bffbg10/7g10/6g10/6g17/eg66/7fffff6g371/eg44/",
  "ag11/ag49/bfffbffffffffe77g22/77fffffffff6ff7ff7g11/7g29/ef7g30/b7g26/73b3g15/bg43/3g1",
  "6/7ffff3g34/773g29/bg52/3fffbfff7ffff7g13/77fffffffbf7fffffff3fb3ff7g15/7g45/bbf3g126/",
  "7ff77fffffff3ff7bffffff77ff7g61/37fff3g13/3ff77g127/77f7ffff3g14/77ff7ff37f3ffffffff3f",
  "bg44/73fbg15/3f3bfffffff"]

/-- Packed bitset 84 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask84 : Nat := sunMask% [
  "fbffaffffffffag35/bffbg39/eg25/bfffefffffeg81/bffbg14/bffbfffffffffbfffffbg42/eg10/bg6",
  "7/effeg35/eefeg38/eg20/effeg127/effffeeefffeg108/effffbfag32/ebfaffeffeg10/eg27/eg23/e",
  "feg124/bfffffffbg24/bg56/afbg116/bbg16/bbffbfbg55/efafffffffffefag25/afebg14/bffbg21/e",
  "g10/eg23/eeg64/eg372/eg44/ag11/ag49/bfffbfffffeffefeg33/effeg44/eg121/bg18/bg41/bg16/b",
  "g69/bfffffffefffbg29/bfbbffffeg59/bbfbfefbg134/bg76/bg18/bfbg132/effeg16/eefffffbffbg1",
  "7/eg38/bg17/bg10/"]

/-- Packed bitset 85 in the quad geo5r08pos z certificate. -/
noncomputable def certificateQuadGeo5R08PosZMask85 : Nat := sunMask% [
  "ffffe7ffff7ff6g35/7efffffffeg33/eff7g17/7f6ff7fffeff7ffffffeg16/7g60/3ff3f7g12/bff3f7f",
  "ff3f7fbfffffbg42/eg10/3fff7g49/7fff7fbg43/bffbbfbfffffffffbg28/bg26/bg124/effffeefffff",
  "ff7g76/7f7g272/7bfffbg19/bg56/bafbg28/eg87/aaeg15/bbffbfbg38/7g18/afefffafffffag25/aff",
  "3g14/bffbg10/7g10/6g10/6g23/66g65/6g359/7f7fffffffffeg44/afefffefffffag49/bfffbfffffef",
  "ff77g22/77g12/6g46/7g23/7fffffff7g26/77g59/3f7g21/3g34/77bg29/bg57/7ff7ffff7g13/77g17/",
  "7ff7ff7ffffffffeffffff7g49/eg128/77fffffff3ff7fffffff77ff7g19/bbfbfffffffff7fff7g24/3f",
  "fff7g13/3fff7g150/77fffff3ffbffffffff3g46/7bg17/3ffbfffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R08PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R08PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R08PosZMask2
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R08PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo5R08PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo5R08PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo5R08PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo5R08PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo5R08PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo5R08PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo5R08PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo5R08PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo5R08PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo5R08PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo5R08PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo5R08PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo5R08PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo5R08PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo5R08PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo5R08PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo5R08PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo5R08PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo5R08PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo5R08PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo5R08PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo5R08PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo5R08PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo5R08PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo5R08PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo5R08PosZMask29
private noncomputable def m30 : Nat := (sunMask% ["g2880/"])
private noncomputable def m31 : Nat := certificateQuadGeo5R08PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo5R08PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo5R08PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo5R08PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo5R08PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo5R08PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo5R08PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo5R08PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo5R08PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo5R08PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo5R08PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo5R08PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo5R08PosZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo5R08PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo5R08PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo5R08PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo5R08PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo5R08PosZMask47
private noncomputable def m48 : Nat := certificateQuadGeo5R08PosZMask48
private noncomputable def m49 : Nat := certificateQuadGeo5R08PosZMask49
private noncomputable def m50 : Nat := certificateQuadGeo5R08PosZMask50
private noncomputable def m51 : Nat := certificateQuadGeo5R08PosZMask51
private noncomputable def m52 : Nat := certificateQuadGeo5R08PosZMask52
private noncomputable def m53 : Nat := certificateQuadGeo5R08PosZMask53
private noncomputable def m54 : Nat := certificateQuadGeo5R08PosZMask54
private noncomputable def m55 : Nat := certificateQuadGeo5R08PosZMask55
private noncomputable def m56 : Nat := certificateQuadGeo5R08PosZMask56
private noncomputable def m57 : Nat := certificateQuadGeo5R08PosZMask57
private noncomputable def m58 : Nat := certificateQuadGeo5R08PosZMask58
private noncomputable def m59 : Nat := certificateQuadGeo5R08PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo5R08PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo5R08PosZMask61
private noncomputable def m62 : Nat := certificateQuadGeo5R08PosZMask62
private noncomputable def m63 : Nat := certificateQuadGeo5R08PosZMask63
private noncomputable def m64 : Nat := certificateQuadGeo5R08PosZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo5R08PosZMask65
private noncomputable def m65 : Nat := certificateQuadGeo5R08PosZMask66
private noncomputable def m66 : Nat := certificateQuadGeo5R08PosZMask67
private noncomputable def m67 : Nat := certificateQuadGeo5R08PosZMask68
private noncomputable def m68 : Nat := certificateQuadGeo5R08PosZMask69
private noncomputable def m69 : Nat := certificateQuadGeo5R08PosZMask70
private noncomputable def m70 : Nat := certificateQuadGeo5R08PosZMask71
private noncomputable def m71 : Nat := certificateQuadGeo5R08PosZMask72
private noncomputable def m72 : Nat := certificateQuadGeo5R08PosZMask73
private noncomputable def m73 : Nat := certificateQuadGeo5R08PosZMask74
private noncomputable def m74 : Nat := certificateQuadGeo5R08PosZMask75
private noncomputable def m75 : Nat := certificateQuadGeo5R08PosZMask76
private noncomputable def m76 : Nat := certificateQuadGeo5R08PosZMask77
private noncomputable def m77 : Nat := certificateQuadGeo5R08PosZMask78
private noncomputable def m78 : Nat := certificateQuadGeo5R08PosZMask79
private noncomputable def m79 : Nat := certificateQuadGeo5R08PosZMask80
private noncomputable def m80 : Nat := certificateQuadGeo5R08PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo5R08PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo5R08PosZMask83
private noncomputable def m83 : Nat := certificateQuadGeo5R08PosZMask84
private noncomputable def m84 : Nat := certificateQuadGeo5R08PosZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [68784, 63820, 47242, 23891, 23910, 24019, 132545, 70621, 68753, 214877, 204263, 7390, 35894,
    43527, 74835, 68898, 71494, 18489, 23989, 41291, 209, 24505, 107675, 134781, 45443, 120561,
    134888, 134907, 106055, 68853, 29686, 30286, 43077, 78747, 64072, 47905, 68933, 71663, 1006,
    48091, 30528, 71912, 220020, 54294, 113489, 1261, 24412, 71722, 87197, 76586, 64959, 176397,
    111912, 47656, 215090, 139972, 19012, 47925, 47582, 119335, 24582, 69184, 70725, 193988,
    69072, 54122, 100293, 176475, 70703, 100861, 47752, 120811, 83942, 25031, 78833, 135160,
    24433, 128050, 1118, 64918, 128533, 139867, 92630, 54352, 180344, 47955, 30378, 99749, 54668,
    77018, 54969, 135195, 24629, 160881, 71836, 36235, 182973, 54848, 27664, 126856, 24233, 78905,
    64789, 55155, 71960, 77218, 21307, 126717, 74429, 48935, 1756, 24762, 36703, 161556, 173385,
    24533, 219026, 165274, 161490, 56553, 76244, 49794, 71052, 127509, 119731, 128851, 119980,
    109506, 21414, 33687, 173392, 88932, 71861, 171478, 28325, 55365, 200472, 1575, 260955,
    114579, 30886, 36609, 197597, 74185, 69705, 106593, 55527, 36557, 180477, 230861, 34185,
    168378, 56184, 164822, 204705, 65274, 95003, 155390, 122077, 184616, 258113, 129213, 171987,
    66767, 72493, 122663, 162071, 95192, 31929, 34667, 247419, 72214, 72619, 50859, 172904, 72234,
    69241, 89060, 30906, 83998, 9238, 277745, 56741, 65693, 9803, 101629, 176644, 225599, 109212,
    12001, 205800, 28495, 69516, 227026, 45562, 86080, 169824, 86324, 42561, 72537, 20139, 50804,
    10345, 49677, 200862, 58118, 11357, 20917, 160712, 3713, 25411, 37470, 120675, 75376, 25483,
    76880, 120122, 57529, 127948, 72803, 94983, 232980, 50590, 199007, 34211, 214462, 145131,
    259883, 65762, 154621, 122245, 25311, 129222, 56370, 209917, 31894, 12197, 102785, 69901,
    122268, 45863, 109731, 168614, 231521, 49632, 58026, 173510, 58088, 133190, 46147, 126042,
    47056, 77705, 127281, 85013, 41837, 66100, 58436, 72282, 85033, 12692, 12717, 107024, 56498,
    77781, 89822, 35739, 98876, 75062, 41871, 133773, 69471, 28010, 173164, 114402, 86398, 99859,
    34714, 204474, 57518, 35720, 87768, 175047, 223744, 87776, 235322, 160120, 72840, 170278,
    94196, 242493, 173545, 59167, 80892, 195240, 289017, 173599, 173615, 229673, 173625, 93385,
    259890, 285297, 231249, 162330, 173238, 173679, 59426, 43325, 252077, 31013, 228642, 115445,
    211282, 196148, 13841, 278968, 235975, 75568, 100013, 219899, 288935, 38556, 273192, 173718,
    207504, 170624, 206098, 173728, 289053, 173750, 172618, 175128, 256264, 218556, 254479,
    222621, 271037, 71331, 45038, 95556, 185186, 42037, 262894, 254099, 91244, 73017, 129924,
    172038, 123489, 171846, 271530, 46730, 178130, 170688, 81319, 207755, 60098, 172806, 217175,
    173800, 103113, 128645, 60312, 60334, 224155, 81536, 155048, 248311, 234191, 103239, 38958,
    185447, 263877, 111181, 266333, 51390, 248369, 118736, 167117, 119529, 14800, 215305, 5522,
    204961, 187775, 280286, 243564, 5594, 187779, 236187, 275673, 39176, 39202, 141221, 208119,
    60895, 276685, 60992, 196554, 289794, 15167, 249401, 120224, 141266, 237537, 103655, 78629,
    255586, 61263, 61279, 103724, 196674, 174032, 84410, 174053, 232039, 215859, 82070, 174111,
    78212, 275256, 61462, 6183, 249501, 174150, 70307, 124442, 61568, 238422, 284260, 237624,
    260493, 116677, 186244, 174169, 174195, 252416, 178882, 193870, 232196, 45114, 39722, 39748,
    165345, 68041, 272254, 32313, 257256, 287873]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [52451, 174249, 284168, 249677, 284770, 251614, 61893, 232304, 23206, 259845, 108833, 16465,
    174323, 158834, 40083, 70438, 62042, 75941, 247240, 239435, 120769, 104845, 118945, 68185,
    202768, 73365, 237873, 68226, 189058, 291565, 217796, 282900, 174336, 264775, 42098, 211165,
    213684, 174381, 195154, 245901, 7041, 287512, 16938, 289762, 127440, 286074, 214743, 230641,
    75993, 174426, 174447, 258666, 273978, 198105, 257988, 76044, 70506, 290008, 174483, 93540,
    35127, 174521, 221704, 84470, 254158, 285603, 205125, 225474, 159273, 234849, 117643, 86927,
    225173, 171267, 209304, 168179, 62928, 248792, 174598, 63082, 221800, 236659, 17353, 168854,
    174624, 141582, 171834, 83270, 94568, 174652, 168895, 218046, 93689, 250969, 218901, 17581,
    108940, 250902, 159485, 277564, 274500, 174725, 174751, 174783, 125633, 288481, 17724, 179787,
    174787, 174805]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [7307, 210823, 78312, 30245, 35865, 35449, 27181, 31124, 68825, 63914, 41211, 69545, 180269,
    43562, 68806, 64016, 53801, 128592, 149140, 30257, 76468, 182290, 45678, 47356, 189633, 64038,
    31342, 180216, 7559, 188539, 7452, 281, 307, 73551, 69173, 7570, 68954, 214244, 45639, 36033,
    27337, 64108, 24572, 36475, 94327, 121871, 7861, 100952, 48289, 47560, 7796, 30313, 65419,
    134978, 121893, 30405, 68832, 64764, 54028, 72092, 154519, 121441, 121824, 75002, 1163, 54956,
    27631, 30392, 54629, 31206, 53942, 106292, 19060, 77038, 71605, 68972, 24177, 47524, 30574,
    64560, 35621, 160679, 47471, 905, 100981, 258962, 100650, 47762, 180308, 216068, 183266,
    64441, 55664, 53967, 63980, 54484, 48066, 64630, 166297, 85172, 70977, 149261, 70766, 100726,
    211867, 215953, 87569, 118424, 27387, 8238, 71674, 71935, 131816, 54723, 150402, 26408, 85730,
    114142, 41639, 44040, 65084, 76291, 109661, 56678, 20778, 182589, 72243, 64721, 204404, 27536,
    262519, 64803, 55846, 1560, 114156, 190516, 131870, 233694, 66364, 55619, 56645, 235275,
    182338, 101506, 182445, 176889, 66441, 85889, 129029, 174974, 50218, 152055, 212632, 20801,
    122277, 72193, 37842, 122348, 183038, 170003, 12448, 169851, 122701, 42678, 184349, 12561,
    66015, 89741, 58448, 41571, 72828, 25657, 135623, 26723, 33637, 78390, 128117, 69689, 156609,
    69356, 106638, 56095, 65017, 55299, 200429, 141949, 220280, 27984, 258235, 107757, 49244,
    180569, 181734, 198322, 111356, 21596, 248034, 77373, 192712, 57849, 56348, 108633, 189278,
    56902, 80361, 166456, 152312, 80377, 12977, 11194, 80443, 84852, 74461, 140259, 56977, 57008,
    3454, 41494, 58109, 20932, 92784, 89672, 69978, 28832, 216744, 58380, 126056, 74230, 72794,
    111716, 142951, 102601, 76627, 154914, 271476, 122979, 166739, 293115, 254926, 218955, 217065,
    268891, 241214, 81089, 91177, 75647, 78041, 74268, 173858, 126164, 75807, 175596, 278685,
    120199, 60900, 5935, 15432, 187851, 186190, 75903, 61795, 196878, 220158, 156126, 110550,
    226665, 117247, 62416, 249732, 105052, 193518, 16972, 105109, 117525, 117561, 159201, 93623,
    125337, 223182, 53460, 187080, 189793, 117860, 117872]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [7266]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [20, 26139, 53763, 23982, 45774, 64176, 53782, 53813, 111879, 53916, 76495, 64138, 69644,
    109479, 69050, 74408, 259751, 187526, 43952, 78925, 84975, 64316, 8079, 222098, 100840,
    216619, 184445, 38076, 89150, 54701, 64451, 106145, 209791, 54469, 47876, 72113, 66252,
    140513, 127594, 56719, 135906, 96725, 49573, 181528, 34373, 58357, 233362, 58569, 164420,
    267298, 224683, 52320]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [7, 23861, 23951, 7290, 27167, 72, 69644, 25053, 47420, 7602, 74762, 19046, 190404, 30367, 7623,
    35581, 8079, 222098, 7783, 7633, 43678, 27301, 55584, 194219, 74153, 132713, 74707, 108196,
    85820, 209791, 100840, 168518, 79581, 222045, 9609, 37354, 12646, 14317, 146514, 252395]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [7290, 26139, 53763, 23982, 19046, 190404, 53782, 25053, 54032, 18579, 53813, 64138, 33875,
    64175, 7633, 85593, 76495, 43678, 168518, 154497, 108196, 30367, 84975, 64451, 968, 8079,
    222098, 100840, 126872, 20883, 102493, 132705, 54703, 209791, 121914, 210561, 70780, 47876,
    79581, 21368, 127594, 56719, 135906, 99820, 49626, 167969, 12646, 22262, 280986, 252395,
    74617, 224683, 117472]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [7307, 26139, 210823, 111627, 35449, 42341, 53763, 30245, 32793, 23982, 31124, 63914, 70630,
    53801, 63985, 53782, 180269, 30257, 45678, 43562, 64038, 45774, 30405, 85593, 69050, 18579,
    64175, 36033, 74408, 307, 35470, 27416, 205921, 69173, 48066, 73547, 76495, 7559, 27337,
    83740, 64764, 47560, 1163, 43952, 78814, 29820, 54956, 54701, 215729, 76188, 53967, 259751,
    154519, 68968, 27631, 29965, 211867, 27301, 70977, 54629, 30589, 183266, 55180, 214244, 64940,
    75002, 175493, 19251, 113657, 212529, 905, 204404, 84975, 106145, 8238, 71605, 71935, 78979,
    194817, 76556, 1182, 69249, 54134, 54239, 74899, 85734, 70780, 83763, 72113, 35489, 64693,
    44040, 1560, 34292, 127594, 176889, 83845, 56719, 49511, 80208, 67088, 27697, 54484, 64451,
    189159, 258962, 26408, 47876, 66252, 233694, 57706, 55619, 69375, 135906, 27984, 49326,
    129029, 75327, 190644, 80361, 96725, 76570, 76499, 49573, 172115, 20801, 80116, 170003, 57306,
    58357, 161927, 89741, 41571, 72828, 58569, 114156, 79628, 66281, 57689, 169574, 198305,
    136407, 56095, 28141, 26769, 89240, 57782, 152231, 57814, 92867, 87461, 149294, 145329, 28541,
    74512, 152312, 80377, 177057, 99045, 140259, 50420, 90054, 57008, 281675, 41494, 218402,
    12448, 194462, 20932, 122701, 216728, 181528, 30976, 69978, 140795, 36791, 66001, 216744,
    180662, 66140, 76623, 110904, 142951, 112372, 37584, 286008, 172187, 254926, 207403, 115468,
    146322, 268891, 222226, 220826, 267298, 271398, 238916, 269638, 133909, 137764, 173365, 5271,
    172565, 115925, 202027, 76921, 176071, 244989, 173858, 75807, 245032, 120199, 39348, 61107,
    255096, 15432, 286046, 249464, 39482, 15480, 147182, 116469, 226255, 187851, 227740, 237647,
    73292, 75903, 208657, 34979, 156126, 68208, 226515, 226665, 253398, 62416, 248586, 105052,
    225047, 291352, 84495, 221729, 85093, 175482, 277537, 217953, 139122, 198411, 174689, 187080,
    189793]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 70595, 105886, 35865, 41211, 53813, 27181, 18555, 69545, 68825, 64016, 68806, 111879,
    233213, 73738, 89150, 76468, 180216, 64138, 134978, 54212, 24177, 7861, 7796, 78407, 30313,
    53916, 121441, 54723, 76799, 30574, 35623, 63980, 21190, 78925, 27387, 26485, 46523, 70766,
    64560, 215953, 184445, 38076, 64176, 7672, 77038, 54469, 54906, 114142, 65226, 109661, 141949,
    20008, 84852, 24814, 184349, 225995, 12561, 28832, 66052, 233362, 154914, 164420, 78041,
    73905, 60755, 278675, 73962, 52320, 73418, 16972, 175660, 53306, 98191, 125337]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [70595, 18385, 105886, 35865, 74669, 111879, 53813, 70890, 69203, 18555, 53916, 76268, 233213,
    70896, 89150, 78407, 7672, 21190, 33577, 49120, 53824, 54723, 26485, 76799, 70766, 30574,
    73749, 181476, 25000, 135243, 54212, 7796, 200270, 113575, 54034, 226724, 46523, 261028,
    48577, 55323, 20008, 66574, 184445, 66052, 38076, 64176, 1094, 77038, 47680, 54469, 36269,
    26601, 65226, 87229, 169562, 75139, 126895, 169791, 145650, 277142, 190663, 118604, 24814,
    225995, 169894, 21080, 154914, 146141, 229876, 164420, 78041, 268157, 75690, 60755, 238158,
    61157, 61358, 61567, 126317, 104248, 73962, 52320, 6402, 82736, 186622, 217912, 125337,
    110790, 287099, 218089]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [35865, 41211, 27181, 68825, 53813, 64016, 76468, 189633, 68806, 180216, 53916, 43847, 73738,
    7796, 30574, 7452, 53942, 36122, 33577, 134978, 121441, 30313, 63980, 27387, 222098, 54034,
    54723, 35621, 71800, 76799, 70766, 64560, 215967, 8857, 174974, 114109, 12561, 190404, 64721,
    65419, 77038, 33637, 54833, 210561, 71708, 114142, 26601, 109661, 87229, 66441, 189549, 50205,
    56977, 24814, 184349, 28832, 66052, 74230, 144177, 25657, 76627, 288563, 169141, 78041,
    268157, 252996, 74268, 278675, 137956, 224683, 126317, 110550, 16972, 105109, 159201, 175660,
    53306, 125337, 117872]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [70595, 18385, 105886, 111879, 74669, 68825, 41211, 27181, 18956, 87177, 70890, 180216, 18555,
    53916, 53942, 233213, 70896, 100440, 43847, 20258, 33577, 121441, 25000, 54034, 76799, 35621,
    30313, 76468, 36122, 43775, 135733, 187578, 20008, 66574, 50205, 174974, 26220, 88743, 77038,
    36269, 73774, 26601, 169551, 160390, 65226, 145650, 166456, 122649, 118604, 236917, 225995,
    12575, 83897, 169894, 21080, 145511, 269195, 146487, 252996, 75690, 126317, 104248, 110530,
    186622, 250803]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 210823, 7290, 78312, 23951, 27159, 30245, 32795, 63914, 41211, 134865, 69545, 27181,
    180269, 7498, 64016, 68825, 30821, 281, 182290, 190404, 76468, 118310, 31342, 180216, 30313,
    64038, 36475, 74934, 68832, 189633, 7637, 121871, 166297, 30392, 19046, 73551, 134978, 121441,
    30367, 63980, 222098, 64251, 54032, 113634, 108196, 43678, 99738, 68954, 48289, 8079, 200055,
    64630, 100981, 54629, 65419, 47524, 64560, 100952, 72092, 258962, 47762, 219012, 168518,
    183266, 64745, 48066, 24572, 64451, 100726, 64803, 85730, 53942, 69593, 27347, 27697, 27536,
    85820, 77036, 121914, 210561, 19242, 1560, 79581, 118524, 135774, 127548, 87569, 154497,
    27301, 125825, 118424, 71674, 114156, 76291, 233694, 109661, 119133, 56153, 194219, 27980,
    101510, 99820, 50295, 161658, 72243, 66015, 152343, 94962, 41571, 132705, 102601, 72828,
    25657, 22262, 27337, 33637, 32963, 69356, 106638, 235275, 219524, 114192, 182338, 127594,
    21596, 248034, 50126, 77373, 12170, 94392, 166456, 212224, 65914, 56401, 11192, 12218, 177057,
    31673, 56977, 57008, 94421, 100306, 37842, 190853, 12448, 57132, 122701, 37354, 231537,
    184349, 215665, 41779, 28832, 167969, 66052, 12646, 195669, 131741, 142951, 231579, 72293,
    76627, 162179, 154914, 97223, 80898, 271476, 288563, 196075, 157511, 115501, 123328, 175408,
    155735, 75633, 78041, 25791, 130203, 175690, 14732, 38924, 173858, 252395, 86837, 126164,
    75812, 175596, 5815, 39324, 61099, 267049, 254134, 70322, 186096, 208578, 169042, 175775,
    124927, 110550, 226665, 230523, 155254, 68291, 126669, 193926, 75968, 134320, 7234]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7307, 105887, 72, 68806, 30257, 7623, 47560, 47356, 30405, 69644, 71605, 176318, 45639, 27631,
    69173, 7602, 18579, 25053, 87382, 64108, 94327, 74762, 100650, 70977, 187527, 2216, 139768,
    7570, 307, 48199, 8238, 35581, 968, 100840, 30574, 55584, 55619, 84852, 47471, 7559, 113475,
    54484, 8127, 25061, 48242, 262519, 150402, 36431, 131870, 66364, 113365, 56095, 120859,
    192712, 11162, 80377, 122649, 120970, 20801, 120058, 22003, 216744, 77735, 34752, 217065,
    14317, 60900, 186190, 116703, 117270]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [7307, 35449, 111627, 23982, 30257, 47356, 127063, 85593, 30405, 71605, 47560, 68806, 69173,
    18579, 134468, 25053, 33577, 215729, 154519, 76495, 7559, 307, 27631, 100650, 70977, 30574,
    126872, 54484, 27387, 8238, 968, 149261, 75002, 98898, 55619, 90365, 36033, 7570, 262519,
    33228, 70766, 26408, 211867, 190516, 66364, 20464, 56095, 192712, 129029, 152312, 84852,
    134006, 20801, 41494, 102493, 216744, 95326, 77735, 110904, 112372, 280986, 255096, 187851]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [70594, 105887, 68806, 35952, 105912, 193261, 7623, 30405, 47560, 43584, 120553, 100650, 176318,
    95970, 24949, 24314, 181426, 7602, 26706, 69112, 187527, 139768, 7570, 113475, 8871, 27424,
    48199, 35581, 968, 262519, 27562, 36462, 200302, 89048, 55584, 175862, 120859, 44078, 84852,
    70964, 8127, 25061, 48242, 27401, 211527, 36431, 64685, 19887, 109638, 37644, 200797, 122649,
    120970, 86299, 98811, 21685, 114709, 22003, 37508, 216796, 199357, 34752, 80577, 119462,
    14317, 115641, 60900, 119545, 116703, 117270, 31319, 167594]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [70594, 111627, 23982, 7621, 24165, 127063, 30405, 71605, 47560, 205921, 134468, 176318, 120553,
    27631, 181426, 18579, 26706, 100997, 33228, 254433, 95970, 27424, 8238, 33577, 35581, 215729,
    27401, 36462, 100842, 200302, 36431, 126872, 187527, 89048, 55584, 20464, 56124, 36033, 76495,
    84975, 24646, 8127, 25061, 48242, 76268, 113580, 8625, 75002, 26408, 44078, 211067, 37644,
    200797, 28582, 122649, 120970, 44557, 21685, 20801, 102493, 216744, 166400, 37508, 95326,
    77735, 34752, 112372, 58562, 115200, 38707, 60900, 119545, 284743]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [210823, 111627, 32793, 27181, 23982, 68825, 31124, 63914, 41211, 109097, 100440, 63999, 30821,
    180216, 76468, 85502, 26220, 18956, 7498, 85593, 205921, 190404, 18579, 154497, 47400, 43678,
    30405, 73551, 69173, 127063, 76495, 307, 36033, 30367, 43847, 53942, 64630, 53967, 68978,
    47560, 30394, 189362, 64940, 33577, 215729, 96095, 139984, 27631, 33228, 75002, 36122, 64721,
    78867, 131816, 126872, 34412, 43952, 24646, 77038, 8238, 54034, 169462, 144254, 79002, 19532,
    54412, 259751, 71605, 27644, 8625, 168518, 254433, 27301, 84975, 106349, 68954, 92417, 36462,
    29965, 210561, 74899, 8857, 64451, 121914, 73774, 35621, 172090, 69361, 44394, 127594, 76556,
    24568, 8902, 26408, 70780, 140513, 87569, 1927, 85889, 94813, 66574, 50205, 174960, 3454,
    161830, 145422, 114109, 12575, 72828, 71800, 85820, 33637, 54876, 26601, 98898, 169551,
    118524, 55619, 197607, 28141, 119133, 187578, 135906, 27984, 87461, 79894, 77373, 174953,
    166456, 122649, 161658, 99045, 80116, 10326, 175039, 100306, 281675, 41494, 170003, 118604,
    231537, 30976, 102493, 152343, 90260, 169894, 94962, 66140, 72768, 132713, 114732, 25657,
    85961, 1810, 141949, 92922, 134569, 75327, 120047, 37358, 36791, 28832, 216744, 223533,
    162120, 161927, 76623, 112372, 144177, 72293, 93226, 76627, 115200, 162179, 151554, 13753,
    207403, 229982, 170617, 236042, 265666, 169141, 59937, 238916, 170677, 277385, 240139, 243396,
    252996, 60116, 287537, 196340, 119490, 198555, 150606, 224255, 282382, 39074, 175196, 185649,
    224312, 277791, 147182, 254136, 39556, 84420, 103972, 52001, 153651, 235204, 291725, 165804,
    141338, 124613, 126410, 229517, 227933, 165852, 34979, 27103, 226665, 155254, 276922, 52660,
    249732, 105052, 16904, 268788, 168794, 62536, 117563, 203138, 97974, 256929, 165878, 139122,
    292109, 171321, 245587, 91961, 239766, 117872, 265486, 182831, 148845]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [7307, 7290, 78312, 30245, 35449, 42341, 64016, 30257, 69050, 70630, 180269, 53801, 68806,
    30313, 189633, 19046, 7796, 100952, 8111, 64038, 7559, 7621, 64764, 48066, 222098, 121441,
    281, 65419, 134978, 180299, 121893, 54629, 113634, 113657, 72092, 154519, 211867, 45678,
    27337, 70977, 47762, 64803, 215967, 101506, 20592, 214244, 204404, 36475, 36432, 166297,
    100726, 183266, 44040, 76291, 151793, 66441, 198322, 111356, 80361, 20801, 20883, 22262,
    63980, 125825, 54992, 258962, 68972, 71708, 85730, 64560, 1560, 114156, 190516, 20383, 69356,
    20464, 55664, 37644, 83845, 55299, 113222, 248034, 11192, 3362, 76570, 90054, 57008, 10420,
    122701, 42678, 66001, 41571, 37584, 281050, 146514, 152762, 133909, 14732, 173858, 252395,
    175596, 255096, 51767, 116469, 187851, 164025, 75903, 110550, 31324, 117525, 175482, 234823,
    217953, 93623]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [7307, 70594, 35449, 30245, 42341, 87177, 69050, 53782, 30257, 70630, 180269, 35930, 96074,
    43562, 30313, 53801, 84608, 64175, 64038, 7559, 64764, 48066, 222098, 134978, 78979, 211867,
    113657, 45774, 27337, 905, 76822, 154519, 19251, 35489, 55180, 45678, 20258, 54484, 70977,
    183266, 215967, 44040, 80361, 204404, 54314, 127468, 151793, 49326, 111356, 106836, 96725,
    49511, 131976, 49573, 50420, 20801, 67088, 88743, 45684, 258962, 68968, 114156, 233694,
    136407, 109661, 83845, 248034, 50091, 76568, 99849, 57306, 236917, 58357, 83897, 66001, 58448,
    58807, 80208, 41571, 37584, 201405, 166783, 172187, 133909, 191443, 75690, 51150, 172565,
    202027, 176071, 245032, 39482, 15480, 116469, 237647, 104248, 73292, 75903, 257077, 110530,
    226515, 253398, 248586, 31324, 84495, 175482, 217953, 93622, 187080]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [32767, 15, 7306, 30245, 78312, 23951, 27167, 7290, 70594, 30313, 222098, 19046, 64038, 118311,
    258962, 113634, 18650, 7621, 26706, 176318, 28074, 95970, 65419, 36475, 167939, 200055, 27697,
    27536, 100952, 27401, 70977, 114156, 76291, 89048, 27980, 101506, 28582, 27337, 125825, 25061,
    54992, 36432, 35581, 183266, 44078, 109661, 219524, 114192, 37644, 248034, 200797, 212224,
    131976, 120970, 20801, 42605, 183437, 37508, 41571, 22262, 204780, 196075, 166783, 175408,
    38707, 166249, 237647, 169042, 284156, 62279]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [32767, 7, 7306, 23943, 27167, 70594, 33509, 69050, 7521, 135019, 74861, 113545, 113634, 7621,
    26706, 154519, 222098, 28074, 96074, 18705, 118311, 18650, 165948, 48564, 95970, 47507, 27711,
    20258, 54992, 35581, 44022, 9038, 219524, 37644, 28582, 63952, 43637, 73738, 54484, 19836,
    45684, 25061, 36432, 64844, 161389, 65115, 69689, 44078, 9609, 30912, 119164, 248034, 50091,
    66590, 131976, 235105, 21685, 13053, 3677, 172150, 66001, 94957, 37508, 37584, 191089, 192881,
    191229, 196075, 90908, 166783, 204802, 290173, 38707, 129979, 257733, 104248, 73293, 116789,
    284156, 16251, 168745, 254017, 138615, 62281, 31324]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [31124, 63810, 23901, 210823, 111627, 42341, 23982, 87177, 45749, 32793, 63999, 63946, 85502,
    78703, 69050, 41291, 119118, 18956, 100440, 33509, 74835, 181421, 63930, 36027, 85593, 68853,
    43132, 18579, 76495, 120561, 35470, 64291, 112801, 96074, 83740, 27301, 83942, 84961, 25031,
    33619, 45684, 71904, 31175, 8017, 77038, 47963, 64940, 33643, 33577, 87197, 76268, 54425,
    27461, 109481, 100293, 54314, 46800, 69249, 169462, 78867, 150747, 43952, 109857, 54484,
    215729, 154519, 71674, 54034, 19012, 29820, 45529, 85139, 71663, 1006, 71605, 71788, 43093,
    68954, 76822, 189159, 54707, 160881, 47870, 54412, 200196, 76578, 160866, 76211, 29965, 64497,
    161336, 24482, 100097, 128533, 227048, 83763, 8857, 205748, 118388, 64876, 106349, 27693,
    35489, 131655, 85973, 163863, 113981, 169562, 76556, 55323, 92696, 164822, 161416, 34495,
    176121, 48145, 200472, 42458, 20344, 41415, 181662, 65115, 169551, 89060, 44394, 1810, 242445,
    127594, 27984, 55731, 183368, 161389, 85961, 66252, 98898, 79628, 57706, 204651, 21307,
    127468, 169625, 55619, 48564, 112180, 65226, 127509, 136407, 34292, 164841, 168531, 79454,
    36949, 49147, 79466, 87229, 83845, 200429, 88537, 169977, 201026, 114265, 74508, 111362,
    74512, 96725, 102793, 169663, 122647, 76509, 169699, 58630, 89433, 90054, 164883, 93955,
    21870, 114562, 192686, 169574, 1713, 133753, 69356, 48953, 169952, 88115, 65604, 173392,
    89240, 87703, 84812, 85257, 79942, 72443, 129029, 110973, 11207, 169824, 86324, 259005, 49632,
    37792, 93949, 75219, 95238, 136521, 46096, 72642, 110081, 37358, 99849, 101848, 93850, 65991,
    90260, 169894, 154688, 25599, 156747, 142712, 66123, 112372, 194315, 144177, 142467, 160390,
    212379, 101230, 49326, 80347, 79892, 50091, 66574, 71225, 114398, 100138, 131976, 72485,
    76568, 80057, 42561, 92768, 86338, 173495, 120047, 140279, 100316, 233358, 170003, 2724,
    46124, 170038, 31751, 206917, 83897, 12578, 229748, 85268, 57411, 90289, 226062, 70104,
    169907, 129463, 180662, 38033, 67088, 136708, 4297, 37584, 95392, 248034, 169690, 161686,
    118604, 58215, 20146, 150456, 169879, 70069, 145511, 93194, 266510, 170108, 22282, 184647,
    210049, 197713, 170117, 80769, 177506, 282990, 93308, 170214, 58993, 30076, 205442, 76896,
    80850, 72842, 170278, 94196, 170313, 80901, 269991, 170339, 146141, 293229, 181852, 201389,
    227228, 287323, 170437, 170454, 170474, 42985, 276465, 172187, 262731, 47134, 99968, 261272,
    78565, 268891, 170572, 13945, 252305, 170581, 170601, 170617, 84218, 14089, 143109, 91145,
    265666, 287349, 137455, 286162, 97748, 185128, 81146, 42016, 84282, 59930, 59937, 170677,
    22557, 129924, 164949, 277385, 84304, 170688, 170714, 170735, 137764, 103000, 243419, 282540,
    287652, 269464, 248269, 103120, 51012, 272137, 132280, 287537, 87900, 81500, 185335, 196340,
    51058, 60314, 289255, 272424, 75690, 103200, 234191, 256177, 5254, 115838, 167035, 283281,
    5271, 232556, 153044, 238251, 202027, 76921, 176071, 60654, 188863, 118769, 285406, 261451,
    231805, 289852, 170874, 214830, 253064, 170908, 285422, 170943, 15051, 224343, 178546, 172359,
    127360, 213256, 247709, 171082, 236325, 230169, 130600, 289794, 193803, 39356, 158625, 232785,
    51946, 279056, 124378, 133548, 164972, 52044, 104101, 234364, 134717, 153651, 250623, 73270,
    162735, 104248, 70381, 216281, 252416, 178892, 193870, 165004, 188900, 202514, 162783, 199724,
    257085, 291725, 165804, 246215, 141338, 6477, 124613, 179037, 273892]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [291742, 280645, 238375, 132510, 174282, 265895, 271973, 272258, 219614, 110530, 202768, 156126,
    245277, 280120, 228763, 16664, 269711, 226515, 217796, 226602, 26010, 271418, 186622, 124998,
    111598, 247305, 82818, 287060, 248586, 249732, 105044, 31324, 16904, 233447, 29384, 254060,
    241836, 40409, 255959, 117382, 229152, 270521, 263986, 171130, 94234, 280136, 53001, 95639,
    153981, 258391, 70506, 203026, 172420, 110765, 171183, 225474, 84522, 85093, 175482, 221761,
    230692, 171190, 171231, 91654, 171257, 256929, 83168, 84953, 163162, 276525, 105300, 292109,
    164697, 63132, 93622, 87047, 83341, 91811, 287099, 117751, 171321, 125400, 63260, 284858,
    23585, 245677, 98398, 179785, 263307, 17766, 139268, 68603, 179940, 230926, 225264, 203431,
    171375, 17998, 83515, 100400, 187349, 171407, 31119, 42789, 187437, 93770, 35843, 203614,
    53732, 88007]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [70595, 53763, 47242, 24019, 74669, 132545, 26139, 18385, 70621, 23910, 68784, 111879, 45678,
    180269, 7376, 105886, 53801, 64053, 70630, 18555, 45774, 64038, 205921, 134781, 68898, 134907,
    69173, 7559, 53916, 73547, 78812, 29686, 30405, 36033, 70890, 106055, 64175, 307, 233213,
    64072, 25000, 76188, 193988, 69203, 27414, 47752, 905, 7672, 69072, 47560, 88743, 259751,
    27631, 70703, 85717, 78979, 54969, 47905, 70985, 79114, 30581, 187489, 20008, 53824, 113489,
    36269, 189362, 8571, 75089, 49120, 68935, 70896, 54701, 64451, 79196, 78837, 205767, 211867,
    64693, 71960, 1094, 47925, 200270, 113575, 194817, 64789, 36235, 121925, 26408, 42830, 8315,
    71861, 161490, 78407, 106593, 101949, 161529, 79417, 75327, 127281, 175668, 43845, 69184,
    64918, 8238, 43775, 688, 70780, 165938, 172090, 76244, 180477, 65654, 95003, 155390, 65762,
    145650, 184616, 106836, 49511, 80000, 122258, 49573, 99045, 108642, 20801, 31931, 46147, 3713,
    225995, 89741, 21080, 89745, 25647, 58569, 41639, 26601, 171478, 247509, 48577, 120605, 56184,
    212717, 83998, 49260, 161789, 75139, 49347, 84828, 197541, 107868, 112964, 122492, 258113,
    66669, 50284, 92997, 74128, 216194, 80116, 87245, 247419, 282270, 96531, 190663, 65946, 20917,
    169851, 231537, 94459, 122361, 58742, 120661, 69978, 203858, 236917, 75376, 216744, 58436,
    66140, 67077, 11663, 93162, 142951, 89822, 283127, 13336, 256464, 97496, 168302, 207512,
    206098, 59830, 262894, 238916, 172038, 129979, 5101, 142033, 133915, 231616, 120156, 275573,
    60227, 224155, 155048, 173045, 51207, 172565, 115925, 249311, 247925, 234307, 61567, 124442,
    126317, 174195, 120346, 165852, 68208, 208955, 27103, 253400, 62315, 174336, 167523, 285266,
    271173, 62639, 290000, 62852, 86927, 171267, 277537, 217953, 209304, 289625, 171834, 197162,
    223182, 293294, 154276, 156351, 164185, 285564, 40802, 197379, 221966, 53692, 18214, 274060]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [7307, 30245, 53782, 7341, 35449, 63914, 182401, 48066, 1163, 43562, 74408, 1261, 27337, 21190,
    204404, 56719, 89150, 54956, 220020, 212529, 214244, 76785, 70870, 73751, 8529, 69035, 100246,
    64176, 48323, 64764, 54122, 54134, 54239, 47696, 85669, 55027, 64560, 114156, 55155, 55180,
    66457, 129222, 184445, 38076, 49744, 181476, 1182, 64959, 71588, 31425, 113657, 1575, 77218,
    69705, 28141, 57814, 169791, 133773, 195639, 110878, 24814, 194462, 57306, 41571, 72828,
    50590, 154914, 80892, 122943, 229876, 254926, 115468, 268157, 172806, 161021, 187779, 289341,
    51630, 124108, 252773, 73962, 52320, 68041, 82736, 228120, 291595, 117643, 83430, 63635,
    87144]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47216, 7307, 53782, 7341, 35930, 182401, 68825, 43562, 68813, 27181, 33972, 69550, 63914,
    27337, 21190, 27538, 26220, 84608, 24034, 47696, 47631, 85669, 206244, 78892, 56719, 74408,
    7437, 32956, 8639, 73751, 69035, 100246, 70712, 65401, 89150, 48294, 226724, 85829, 70870,
    55027, 8529, 184445, 38076, 181476, 54956, 64959, 31425, 141842, 83801, 1575, 55180, 86041,
    79270, 169791, 96713, 50288, 10483, 136692, 58805, 41571, 49744, 154914, 229876, 175410,
    137501, 213095, 173282, 257597, 289341, 252773, 73962, 228120, 52958, 291595, 91632]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [7307, 30245, 53782, 63914, 35449, 27181, 35930, 68825, 23989, 214877, 48066, 26220, 43562,
    74408, 43678, 27337, 204404, 18489, 36122, 27711, 220020, 32956, 64764, 54122, 8625, 73751,
    7437, 84608, 20258, 258962, 98754, 55180, 151793, 50195, 174960, 129222, 180216, 53967, 64959,
    8902, 113657, 1575, 28141, 33687, 214462, 133773, 174953, 66765, 57306, 34714, 12717, 58807,
    110904, 41571, 72828, 50590, 80892, 115468, 269195, 46730, 172806, 23295, 62281, 250803,
    117643]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [7341, 35930, 68825, 27181, 182401, 33972, 84608, 64368, 69550, 26220, 74408, 27711, 27538,
    85669, 100246, 69064, 43678, 20258, 220020, 32956, 47631, 7437, 70712, 48294, 54122, 36163,
    8625, 69035, 19836, 226724, 182973, 85831, 70870, 73751, 10969, 50195, 58805, 63952, 64723,
    65413, 54296, 64959, 176517, 100680, 31621, 83801, 1661, 69705, 79270, 28141, 169791, 96713,
    174960, 96761, 96844, 76880, 94957, 85307, 136692, 49744, 3950, 115468, 137501, 45102, 123645,
    173282, 257597, 289341, 29089, 213269, 141371, 138632, 62281, 82736, 228120, 52958, 70520,
    160374, 173312]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [70595, 47242, 43516, 18385, 7341, 74669, 68825, 68784, 27181, 111879, 35930, 68813, 53801,
    18555, 69550, 33972, 180269, 27204, 43568, 64053, 46506, 84608, 70630, 29672, 64368, 45774,
    26220, 83702, 64175, 160563, 69064, 180237, 73547, 311, 85610, 36033, 128050, 53824, 54095,
    69173, 64008, 233213, 85820, 48390, 19302, 150343, 206244, 88892, 27388, 76188, 85669, 7437,
    64723, 175880, 47631, 205921, 18772, 25000, 96024, 19384, 32956, 46772, 70703, 189362, 7672,
    69203, 259751, 32940, 190446, 187489, 43678, 66192, 64896, 64959, 78837, 85717, 43728, 78892,
    226724, 8625, 100246, 76207, 94119, 54701, 92500, 27367, 43775, 19408, 54749, 79114, 27744,
    43882, 2033, 88743, 70712, 69184, 70890, 192651, 18896, 149165, 78979, 85829, 204393, 30581,
    70870, 160622, 9845, 48294, 64451, 41625, 176475, 64844, 205767, 69035, 70780, 79178, 42826,
    83801, 247991, 211261, 79417, 56095, 79270, 36987, 69840, 12075, 220427, 73732, 70896, 65413,
    92426, 257355, 78433, 85939, 77306, 36506, 1661, 85861, 101949, 9977, 161529, 48577, 128843,
    49904, 215654, 65654, 155469, 155390, 161789, 57782, 65762, 220399, 102717, 84828, 108615,
    96713, 205415, 50195, 50250, 49573, 163924, 72521, 42602, 58069, 3713, 225995, 96580, 94957,
    121583, 21080, 67079, 58805, 58569, 34139, 54296, 41639, 111964, 76244, 74185, 86041, 206667,
    106573, 79369, 216552, 3094, 47101, 112027, 77508, 28157, 194981, 79475, 277745, 80652,
    197541, 66524, 242084, 174953, 106836, 120919, 96751, 89959, 66669, 65893, 50284, 50288,
    89331, 216194, 86377, 87245, 96844, 10358, 282270, 231501, 99859, 57160, 12494, 189306, 90184,
    235613, 65980, 77693, 102473, 69978, 58325, 144363, 57400, 85307, 66140, 136692, 142951,
    28293, 226769, 3950, 259011, 254067, 283127, 133323, 13862, 207512, 170624, 81062, 137501,
    172038, 38743, 5101, 45102, 142033, 81360, 123645, 231616, 120156, 280287, 289341, 75807,
    75813, 29089, 60929, 39309, 213269, 186067, 61567, 153613, 174195, 73962, 52297, 82499,
    104347, 265874, 25991, 228120, 272326, 167573, 265960, 52944, 151328, 62639, 268119, 197162,
    98208, 45357, 223182, 70520, 197379, 274060]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [47216, 53763, 26139, 23910, 64038, 181476, 105886, 182401, 63914, 74408, 106055, 24034, 74888,
    47654, 68898, 53916, 27631, 798, 68935, 65401, 193988, 193623, 188232, 36163, 32828, 56243,
    184445, 38076, 905, 21190, 8238, 79196, 131399, 121925, 688, 31425, 161490, 172090, 78407,
    180477, 75045, 107868, 184616, 20801, 10483, 89741, 89745, 99236, 229876, 252773, 27103,
    160374]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [7274]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [35362, 53763, 26139, 23910, 193383, 63952, 105886, 87353, 54116, 134907, 182401, 24034, 222139,
    53942, 106055, 134781, 70677, 7559, 144254, 43637, 43648, 118311, 68935, 36361, 8238, 193623,
    36163, 54876, 32828, 77531, 134569, 162112, 903, 131399, 688, 26408, 79026, 31621, 84725,
    161490, 172090, 78407, 2304, 211995, 211480, 145502, 171548, 12878, 213245, 291170, 194148,
    172451, 160374]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [32767, 18340, 27159, 35362, 23951, 23932, 87353, 74888, 27233, 92554, 73634, 193383, 63952,
    18719, 118311, 54992, 193623, 36163, 87327, 53942, 70677, 47905, 89043, 151949, 190637,
    162120, 43648, 18763, 24568, 131399, 144254, 32828, 122200, 2304, 194912, 28491, 12878,
    285929, 258362, 172451]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [47242, 24019, 70621, 68825, 23910, 27181, 68784, 111879, 35930, 105848, 18489, 7390, 7521,
    26220, 84608, 35894, 180216, 23985, 127063, 134781, 30405, 63952, 134907, 43637, 76764, 53942,
    205921, 36033, 311, 7498, 106055, 73547, 69173, 118311, 27711, 43678, 192651, 88743, 33562,
    32930, 76188, 75002, 220020, 113489, 69072, 259751, 74861, 111646, 246004, 189362, 65413,
    20258, 47582, 54876, 64844, 193988, 34120, 926, 64451, 64959, 54122, 119335, 46818, 168518,
    48856, 180344, 74369, 78833, 27631, 144254, 35621, 161589, 47905, 68935, 24233, 128050,
    262524, 182973, 54969, 19638, 31621, 8315, 8238, 8625, 8902, 79026, 219026, 165948, 161490,
    71960, 135906, 85820, 26408, 70780, 73774, 161519, 85861, 11888, 75045, 9845, 10969, 50205,
    174960, 129222, 10358, 161830, 145422, 21080, 58807, 19836, 24568, 54296, 126872, 26601,
    75290, 164633, 98754, 172090, 76244, 28141, 168378, 33687, 92648, 155390, 65762, 133773,
    87461, 112964, 134569, 174953, 166456, 66765, 28674, 99045, 80116, 56994, 86411, 282270,
    58090, 96531, 231537, 47070, 102473, 72724, 216744, 136189, 162120, 94957, 44314, 57529,
    93226, 50590, 165274, 86041, 230861, 28495, 49511, 45863, 183051, 102493, 203858, 75376,
    102920, 76880, 85307, 94962, 66140, 83929, 136692, 11663, 132713, 25647, 115200, 195240,
    289017, 259890, 285297, 149810, 177769, 13753, 286008, 173248, 273696, 219899, 38556, 207512,
    170624, 91088, 162441, 207602, 123449, 267298, 129979, 178103, 5101, 293410, 102974, 191443,
    123645, 212210, 286520, 119500, 199490, 172227, 275086, 150606, 118736, 249311, 119529, 39176,
    39299, 163990, 234307, 235204, 245195, 45151, 229517, 104845, 73365, 68208, 237873, 138632,
    45251, 62281, 224953, 265922, 287512, 16938, 284837, 278071, 261818, 154263, 165878, 83295,
    271240, 273286, 258805, 163337, 17724, 174805, 148835, 156351, 203440, 256332, 235065]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [70595, 7306, 74669, 18385, 132545, 214877, 68898, 105886, 64053, 45678, 41211, 53801, 78747,
    18555, 7437, 180269, 76468, 7559, 45774, 64175, 70890, 25000, 36163, 47631, 78979, 36269,
    211867, 64038, 233213, 54701, 1118, 70703, 64789, 8571, 20008, 70630, 36122, 69184, 79114,
    85831, 30581, 79417, 106836, 70896, 215090, 135733, 204705, 75327, 80361, 184616, 12197,
    74128, 49573, 20801, 46147, 57160, 127281, 53967, 30528, 43775, 85717, 83801, 171478, 106593,
    48577, 65654, 205800, 145650, 122268, 126042, 99859, 225995, 12575, 175668, 96580, 58436,
    67077, 89745, 12717, 110904, 223752, 283127, 13336, 80892, 168302, 273192, 206098, 262894,
    46730, 133915, 120156, 224155, 51207, 172565, 280286, 124442, 133577, 246391, 253400, 271173,
    225151, 117643, 171267, 217953, 171834, 265486, 154276, 285564, 40802]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [70595, 35362, 43516, 18385, 74669, 132545, 64053, 33972, 68898, 45678, 53801, 180269, 69550,
    7437, 64368, 193383, 85669, 88892, 70823, 45774, 64175, 18705, 70890, 25000, 32956, 36163,
    180237, 64723, 175880, 47631, 225939, 28074, 36269, 187489, 96024, 70703, 78979, 70630,
    233213, 85831, 30581, 257355, 43882, 36506, 55908, 53824, 70896, 48390, 94705, 149165, 79114,
    160622, 1661, 135733, 79417, 36987, 77531, 106836, 49573, 57160, 189306, 145502, 70712, 74389,
    35581, 43775, 85717, 226724, 100680, 42826, 2033, 184024, 267262, 206667, 106593, 161529,
    48577, 49904, 36943, 277745, 151956, 50624, 84828, 108615, 89957, 96362, 122258, 87245,
    247419, 99859, 225995, 58436, 67077, 283127, 160973, 273192, 45102, 172710, 224155, 172565,
    280287, 60929, 215586, 258362, 253400, 68299, 172451, 197162, 45357, 277569, 276822, 154276,
    197379, 53692]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 32767, 70594, 23943, 27167, 7306, 209, 68898, 30821, 7811, 33228, 54205, 28074, 18705,
    42858, 70703, 36163, 113634, 78747, 30367, 7621, 95970, 28325, 69361, 18650, 73579, 43847,
    36122, 54992, 35581, 161472, 184024, 44078, 9094, 66590, 190404, 154497, 69184, 71800, 27538,
    31393, 30528, 94705, 131816, 44022, 122200, 34185, 128851, 28157, 30912, 28582, 12197, 235105,
    21685, 165309, 109549, 3677, 126042, 99859, 58436, 67077, 67131, 25657, 10592, 191089, 192881,
    13337, 80892, 157293, 191229, 38371, 90908, 273192, 292666, 252996, 165770, 257733, 116789,
    168745, 246391, 45222, 254017, 34979, 126619, 6953]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 32759, 70594, 18385, 43516, 23951, 27159, 35362, 7306, 7437, 36163, 193383, 45774, 30367,
    43775, 28074, 95970, 18705, 42858, 163699, 113634, 18650, 64723, 48390, 135179, 303, 43845,
    73732, 88892, 125789, 30581, 65496, 36506, 48577, 194220, 36987, 66590, 233213, 31393, 74389,
    54992, 35581, 94705, 79114, 44022, 83801, 32977, 161472, 184024, 200756, 44409, 12197, 232690,
    49573, 37849, 99859, 225995, 145502, 77712, 10592, 162223, 157293, 168302, 253002, 217608,
    246391, 45222, 126619, 221549, 73412]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [32759, 47242, 35362, 43516, 27159, 23951, 18385, 70611, 111879, 35930, 78684, 68813, 68825,
    53801, 127063, 33972, 27181, 7521, 180237, 46506, 63952, 84608, 30366, 26220, 83702, 7437,
    45774, 48390, 33591, 18772, 64368, 70677, 32940, 150343, 149165, 193383, 311, 32956, 47631,
    70712, 118311, 54116, 43139, 36163, 28074, 53942, 43648, 28050, 128050, 27388, 193623, 303,
    192651, 92500, 187489, 64723, 43728, 226724, 96024, 88892, 43775, 19840, 144254, 79114, 43882,
    70890, 1981, 85820, 8238, 257355, 160622, 42826, 43678, 43845, 73732, 106219, 92573, 24568,
    64957, 79026, 31621, 92530, 161529, 2304, 92648, 182470, 9313, 9845, 43637, 47905, 74389,
    41625, 176475, 83801, 164633, 89043, 65496, 36510, 168573, 48577, 36987, 65654, 12075, 28674,
    84863, 211480, 225995, 57400, 162112, 94957, 145502, 21080, 67079, 44314, 93226, 233213,
    54296, 85939, 32977, 161472, 161490, 77306, 177275, 79475, 277745, 161789, 240753, 87461,
    84828, 71181, 28491, 89285, 95035, 96713, 174953, 37129, 254779, 200756, 194834, 89957, 44476,
    92997, 192722, 140248, 90040, 87245, 96844, 42602, 58090, 231501, 99859, 26886, 102473, 69978,
    37478, 177468, 102920, 85307, 136692, 171548, 67153, 49744, 12878, 162154, 162223, 38270,
    94522, 239869, 152653, 197819, 81081, 84250, 146452, 268994, 262234, 178103, 5101, 45102,
    152754, 29215, 278457, 73962, 245195, 52297, 61791, 165354, 141371, 45222, 264767, 25989,
    228120, 112708, 73412, 93503, 272531, 53064, 225768, 217976, 172451, 197162, 98208, 45357,
    53461, 274247, 277569, 262646, 203399, 256334, 214173]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [70595, 74669, 24019, 23910, 64053, 29672, 7498, 134781, 205921, 78837, 76188, 69550, 36033,
    134907, 128521, 87353, 220020, 69072, 70703, 73547, 106055, 64175, 259751, 27367, 54876,
    30581, 100246, 69184, 48294, 64451, 36361, 204393, 189362, 168378, 155390, 57372, 85610,
    69173, 74861, 92426, 78979, 70870, 70780, 41639, 49904, 155469, 151956, 134569, 50284, 50288,
    49573, 37787, 282270, 65980, 3713, 236917, 75376, 122390, 77407, 66140, 291170, 197379, 53692]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [70595, 53783, 23932, 69550, 64053, 18719, 76188, 29672, 205921, 74888, 78833, 259751, 163699,
    54095, 92554, 36033, 134907, 87353, 18638, 64008, 19302, 27367, 73634, 799, 30581, 37049,
    73547, 85610, 85580, 8751, 54992, 64451, 36361, 100246, 32828, 155390, 151949, 50288, 64175,
    94119, 74075, 69184, 26554, 31393, 176407, 92426, 64519, 79178, 41639, 65059, 200449, 215654,
    155469, 66669, 66765, 232690, 49573, 122167, 65980, 194946, 206077, 122390, 66140, 109851,
    13862, 244871, 81335, 153613, 285929, 151328]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [7306, 24019, 23910, 18705, 24369, 7498, 205921, 78833, 76188, 30405, 259751, 183709, 128521,
    163699, 47498, 134907, 42858, 47940, 74861, 161589, 18650, 73556, 54992, 220020, 64451, 69072,
    125789, 799, 54876, 19638, 64519, 8838, 32818, 114760, 194220, 151949, 151956, 106055, 69173,
    68935, 26554, 31393, 926, 176407, 1261, 54141, 70780, 189362, 35621, 44022, 66259, 184024,
    134569, 66590, 44409, 66765, 232690, 235105, 49573, 28688, 206077, 75376, 122390, 77407,
    89738, 66140, 57501, 10592, 235204, 126619, 151328, 234781, 18010]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [7306, 53783, 69550, 53893, 88753, 27273, 18719, 205921, 76188, 107684, 27367, 183709, 163699,
    18650, 353, 215714, 92554, 47498, 42858, 799, 33916, 85610, 85580, 74075, 8415, 8751, 73556,
    54992, 36361, 226946, 92426, 19638, 8838, 44022, 65059, 194220, 69819, 151949, 50288, 1280,
    26554, 31393, 176407, 125789, 131545, 168511, 64519, 1502, 184024, 181710, 220497, 44409,
    89315, 66765, 96451, 232690, 235105, 206077, 28805, 109851, 89801, 246136, 10592, 244871,
    273199, 152674, 81335, 272206, 285929, 245320, 151328, 234781]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [7, 70621, 32795, 7290, 23951, 68784, 27167, 7306, 64204, 41291, 18853, 180216, 30821, 107675,
    7498, 7510, 108196, 27414, 43648, 118311, 7621, 188545, 154497, 7637, 47479, 29686, 43678,
    42805, 27337, 29769, 47560, 74861, 94679, 222098, 18916, 225921, 139984, 161281, 18896, 88310,
    120553, 27360, 160866, 27401, 166297, 27461, 27631, 30378, 199261, 135019, 70703, 30392,
    54157, 27538, 220020, 36462, 88062, 377, 182993, 33532, 107741, 100930, 32915, 26291, 211527,
    19587, 135179, 210561, 200302, 19464, 36431, 189854, 26408, 27664, 26706, 1213, 1261, 118363,
    64745, 27697, 24233, 31175, 47981, 1407, 35581, 26387, 54961, 83740, 73738, 25061, 131428,
    76268, 215729, 64803, 20248, 27301, 30528, 113634, 68933, 25027, 176285, 36432, 27849, 71720,
    28074, 139931, 85730, 24582, 100798, 144254, 8871, 76244, 169588, 20424, 87569, 127583,
    188343, 20464, 142157, 83786, 10630, 85981, 76291, 30886, 79693, 133953, 55584, 254433, 34185,
    24773, 26754, 36935, 27962, 131613, 55447, 80292, 127548, 21322, 189534, 36557, 163872, 30906,
    181304, 24796, 219524, 2354, 108566, 256386, 55702, 127588, 1927, 26601, 32963, 1560, 20308,
    166364, 44345, 98898, 114006, 101271, 122215, 126709, 142196, 127910, 55608, 55652, 25178,
    28112, 44078, 9609, 114217, 111281, 10842, 9692, 37644, 200797, 30874, 156439, 12976, 37208,
    34622, 122649, 122268, 57978, 89381, 44557, 21635, 122277, 165305, 267291, 166393, 200862,
    42605, 58088, 21976, 28832, 66946, 166400, 43273, 165556, 247723, 11580, 70087, 31798, 22082,
    135585, 41447, 132713, 11728, 190874, 154878, 31974, 122582, 128658, 12860, 114748, 22262,
    85961, 36858, 20399, 127558, 30912, 69441, 12038, 92705, 12064, 149479, 99820, 77373, 66556,
    66590, 12170, 171985, 28582, 31894, 209931, 56401, 266145, 190811, 102785, 56956, 140248,
    21685, 31673, 56977, 57002, 13049, 25366, 12377, 37862, 145422, 95268, 136521, 12449, 3677,
    66838, 47056, 166441, 189890, 75363, 37418, 114659, 25411, 57288, 120661, 89709, 26898,
    140034, 25475, 25509, 152343, 102932, 211946, 166416, 31779, 21069, 26963, 94962, 180660,
    10547, 166158, 110917, 71109, 4301, 93205, 246136, 140388, 25657, 164857, 69832, 28451,
    106782, 12030, 114265, 65289, 21596, 50126, 134569, 21614, 56882, 11130, 127253, 161627,
    21811, 11418, 11429, 37354, 99859, 21922, 33341, 3741, 238496, 172859, 102473, 119196, 120675,
    28805, 122412, 126720, 226651, 37508, 121583, 216796, 28287, 89808, 20224, 293726, 97223,
    128234, 115331, 166716, 38330, 277254, 169012, 254702, 72896, 94000, 123033, 38412, 196075,
    137053, 162346, 42720, 137126, 166783, 41952, 129742, 260259, 229929, 166794, 119462, 184978,
    133045, 76671, 166816, 166860, 218893, 33394, 46247, 290163, 141057, 170667, 175408, 59809,
    260345, 178040, 14133, 165642, 166931, 271835, 155735, 293739, 166249, 210148, 5081, 240139,
    75633, 257522, 245857, 33123, 175142, 60116, 284700, 278347, 173800, 166992, 155902, 25791,
    178248, 218615, 248283, 14590, 194810, 243515, 119490, 115749, 32186, 30714, 14732, 222273,
    38860, 233259, 167033, 130268, 167082, 38963, 123807, 276168, 173829, 249252, 283519, 158078,
    118750, 167107, 119529, 171681, 5522, 121231, 280286, 123951, 243564, 126164, 51615, 175588,
    119807, 189599, 110315, 236226, 170985, 172307, 5714, 123973, 171933, 22938, 5815, 185741,
    124054, 32217, 167120, 158363, 119545, 15167, 39324, 39356, 29151, 153230, 167183, 282295,
    227652, 84357]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [167194, 167206, 124196, 119225, 121762, 119608, 150964, 39574, 282651, 74283, 263096, 271307,
    291041, 255177, 103972, 132430, 164001, 70322, 150641, 124475, 283831, 155210, 237626, 250623,
    52194, 186244, 73293, 116789, 52286, 61733, 108815, 52297, 45151, 169042, 167273, 274897,
    167290, 167308, 232226, 104386, 109309, 16251, 16270, 138308, 249677, 252687, 116948, 265895,
    165367, 254017, 292583, 167407, 167420, 142077, 269711, 29336, 25991, 127436, 104929, 68270,
    167457, 40304, 167475, 133659, 7041, 29348, 167536, 32501, 167573, 167594, 210491, 134320,
    167626, 118965, 73405, 139028]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [70594, 63820, 78312, 30245, 132545, 68825, 26174, 41211, 205342, 23910, 30313, 76468, 209,
    27181, 182290, 78747, 68832, 19046, 70677, 24165, 189633, 95970, 190404, 281, 120492, 78788,
    24131, 134907, 73522, 24949, 181426, 134888, 30367, 8079, 200055, 71674, 47524, 87197, 187512,
    30286, 73551, 24629, 176318, 168518, 48199, 128050, 54032, 24433, 182973, 120561, 113489,
    27562, 206020, 27347, 85820, 54294, 48289, 135147, 121914, 190461, 54921, 100952, 64451,
    46558, 100983, 76578, 100997, 215090, 100744, 64685, 187527, 64088, 65419, 27424, 36475,
    88368, 43908, 25072, 24412, 7772, 113580, 131816, 85139, 64789, 70843, 1506, 53942, 64395,
    8127, 71912, 113705, 77036, 24465, 219012, 55046, 28325, 79581, 211344, 89048, 168544, 36609,
    48935, 171514, 71052, 109638, 101256, 120970, 98811, 112372, 113343, 119766, 68954, 24572,
    29754, 211362, 33637, 100861, 114156, 165274, 3020, 114579, 89060, 163761, 258099, 36671,
    149390, 150468, 27980, 101506, 77544, 212224, 114378, 12197, 50295, 28214, 102200, 188653,
    127786, 177057, 267940, 214360, 122318, 42583, 10377, 183437, 12676, 204474, 131741, 12694,
    93226, 13146, 47762, 69689, 144980, 1675, 194882, 155518, 128851, 56694, 10176, 194219, 28495,
    95035, 69516, 71204, 166456, 11221, 161658, 12218, 99039, 56420, 86324, 21705, 211618, 72537,
    106900, 100306, 114799, 129405, 72586, 72619, 102347, 160699, 31720, 133188, 160712, 126042,
    131716, 28790, 114709, 145476, 66976, 142734, 195669, 34752, 165571, 67131, 36827, 80577,
    35720, 66152, 127948, 222916, 232980, 76627, 58562, 162179, 195969, 201261, 169120, 278952,
    71322, 191179, 137092, 22399, 75568, 269092, 45596, 266543, 123328, 262176, 220832, 38707,
    14319, 214536, 29019, 178174, 277404, 269638, 252996, 97892, 128645, 88418, 130203, 51246,
    51314, 115904, 123808, 285381, 263593, 32192, 205522, 211131, 208029, 171944, 255586, 188878,
    116501, 169318, 174111, 6107, 6148, 61462, 284743, 169347, 68041, 158903, 117222, 62295,
    131243, 33442, 239470, 7024, 287512, 126669]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [31139, 69545, 43077, 7422, 36007, 78782, 45443, 63980, 113475, 121871, 181501, 134781, 7602,
    121441, 78766, 68853, 139768, 54629, 27221, 64630, 7754, 262519, 215085, 47582, 29784, 55294,
    53967, 83942, 125825, 72092, 54122, 69112, 100726, 126856, 64560, 19887, 69356, 34667, 41571,
    72828, 12840, 78905, 34058, 19555, 48242, 199821, 118424, 258962, 78963, 176467, 211341, 1575,
    37607, 169508, 232948, 169421, 211960, 127210, 56088, 230861, 235275, 3229, 56153, 182338,
    201054, 152324, 114604, 72493, 21666, 80103, 168614, 37842, 215748, 114812, 142836, 12470,
    57256, 22003, 58425, 142951, 67177, 11792, 106508, 99266, 285297, 59404, 115641, 132347,
    252151, 130608, 187970, 74339, 232475]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [24019, 111627, 64038, 35894, 43077, 78782, 63980, 45443, 64630, 121871, 134468, 33228, 68853,
    134781, 47582, 75002, 18650, 78766, 64959, 126856, 56553, 55294, 53967, 83942, 72092, 54122,
    78963, 8625, 64560, 19887, 69356, 168277, 56153, 44457, 72493, 34667, 72828, 12840, 10592,
    31389, 125825, 199821, 118424, 258962, 176475, 1575, 260955, 37607, 161952, 194231, 230861,
    235275, 1810, 168378, 182338, 152324, 114604, 168614, 41707, 37842, 66052, 41571, 10589,
    115200, 192881, 285297, 281060, 170796, 170804, 290405, 170874, 132345, 199371, 84420]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [188514, 7312, 30256, 36007, 7422, 31198, 45443, 63980, 118281, 24117, 8213, 134781, 150747,
    20287, 121871, 181501, 109459, 121441, 118297, 7602, 7754, 33228, 18650, 215085, 29784, 55294,
    7436, 27221, 72092, 118424, 33297, 94705, 8342, 658, 29851, 19887, 184024, 69356, 9507, 50344,
    34667, 144151, 12840, 69179, 34058, 106130, 19555, 85202, 199821, 258962, 92493, 211341,
    54878, 69112, 8640, 9356, 37607, 113939, 232948, 169421, 176705, 255742, 127210, 113808,
    10102, 56088, 9145, 3229, 76605, 125863, 114307, 152324, 21666, 80103, 11283, 215748, 12470,
    57256, 22003, 41571, 10589, 67177, 133864, 267521, 173653, 115641, 121205, 221098, 130608,
    234270, 15540, 286683]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [188514, 24019, 35894, 111627, 78768, 36007, 8213, 109459, 121441, 33228, 176432, 150747,
    134468, 54496, 18650, 20287, 29784, 168227, 180523, 184024, 50344, 27221, 78766, 18719, 8729,
    72092, 85202, 94705, 7754, 71836, 8625, 75002, 662, 167939, 8640, 9356, 128962, 76605, 156775,
    189982, 44457, 87490, 131976, 34667, 41707, 144151, 10592, 31389, 69179, 33297, 258962, 54878,
    194231, 10102, 56088, 1810, 10166, 162061, 33206, 152324, 21666, 11283, 12470, 57256, 145526,
    10589, 106494, 95389, 133864, 115200, 192881, 13337, 38245, 267521, 285297, 212859, 281060,
    231747, 170796, 121205, 221098, 199371, 60895, 84420, 272292, 245384]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32767, 70594, 31124, 63820, 68825, 24019, 111627, 26220, 68898, 78768, 78747, 78752, 73579,
    134781, 85593, 113545, 18517, 95970, 134907, 190404, 30367, 33228, 176432, 18705, 54122,
    176318, 54034, 46818, 54296, 121914, 19638, 253801, 131816, 8640, 53942, 76495, 45684, 24631,
    128050, 29754, 24412, 33577, 168511, 31389, 110850, 43910, 29957, 167939, 168518, 113981,
    71800, 926, 71912, 76578, 100861, 3020, 33687, 33562, 85820, 64451, 113489, 77038, 69072,
    33637, 54739, 79002, 210904, 28325, 165274, 36609, 76532, 168277, 1810, 168531, 24646, 100111,
    54992, 47955, 169551, 216766, 142161, 161952, 230861, 128851, 69770, 33206, 131976, 11221,
    99039, 50804, 129405, 10377, 10592, 31500, 54496, 9038, 89068, 161519, 168544, 42870, 28141,
    2400, 9667, 173400, 119164, 88169, 85257, 66519, 77386, 189982, 92763, 166456, 87490, 12197,
    102200, 56420, 76568, 232642, 120047, 166041, 41707, 100316, 114441, 145737, 33096, 75376,
    25602, 142712, 112372, 80577, 10589, 222916, 11835, 76627, 115200, 192881, 13337, 195240,
    168659, 13478, 181243, 285297, 191229, 286008, 90976, 204802, 229982, 275540, 41990, 252968,
    38707, 162538, 168684, 214536, 115609, 279007, 281098, 71393, 39722, 284156, 238107, 178996,
    82515, 29236, 168745, 193501, 45222, 16722, 7024, 272350, 248596, 250929]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [30245, 78312, 41211, 210823, 23910, 127063, 30313, 205921, 45443, 209, 30405, 281, 26174,
    78784, 68853, 43637, 27562, 71836, 106055, 134888, 18579, 99749, 8796, 120492, 64088, 65419,
    36475, 113580, 71788, 89048, 200055, 181426, 36033, 53967, 83942, 84975, 27424, 8127, 100952,
    113705, 46558, 87197, 71605, 24433, 64443, 211344, 114579, 184016, 163761, 56553, 34714,
    48199, 1118, 8238, 126872, 114156, 260955, 69689, 134759, 168378, 10176, 101256, 101506,
    79858, 212224, 120970, 12218, 34667, 267940, 114799, 72586, 31720, 126042, 119766, 72828,
    58562, 169120, 229918, 123328, 173750, 277394, 252996, 52001, 68041]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [23982, 23910, 210823, 41211, 69050, 23901, 7521, 127063, 205921, 30405, 183198, 63952, 100520,
    100293, 64940, 106055, 68853, 47507, 128533, 69361, 43637, 71605, 160881, 135160, 24433,
    56553, 127509, 36033, 65413, 34425, 83942, 84961, 19548, 24568, 8238, 87197, 71788, 200472,
    65115, 161490, 184024, 9094, 125814, 135829, 161658, 277822, 18579, 1006, 1118, 100952, 43204,
    8017, 1307, 126872, 44394, 168378, 79892, 120970, 42561, 126042, 99849, 58562, 191089, 236955,
    162223, 157293, 38371, 90908, 273696, 168303, 97676, 169141, 252996, 68041, 124613, 246391,
    258327]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [41211, 23910, 7521, 281, 36007, 24949, 26174, 73522, 209, 111948, 85646, 8079, 63953, 100520,
    48199, 113705, 258962, 71674, 134888, 27566, 8796, 92407, 43700, 69179, 24131, 113580, 92518,
    70843, 64088, 181426, 24012, 100952, 85202, 87197, 29784, 24433, 168227, 128533, 180523,
    128962, 200055, 27424, 8729, 8127, 150747, 33297, 36409, 18965, 100653, 8614, 192760, 9356,
    114579, 184016, 163761, 10166, 21425, 88486, 120492, 71663, 211362, 25072, 8239, 45917, 20357,
    72129, 89048, 69361, 109638, 168378, 10176, 10831, 27980, 101506, 79858, 76605, 102064, 89285,
    156775, 212224, 114378, 120970, 50344, 188653, 12287, 106900, 114799, 42583, 58120, 12419,
    35720, 106494, 127948, 119766, 13146, 133864, 58562, 191179, 212859, 90908, 235889, 123328,
    262176, 292724, 100372, 29019, 277404, 97892, 197963, 68041, 243746, 117222]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [69050, 7521, 26174, 209, 127063, 205921, 183198, 33177, 7811, 100520, 43637, 8079, 133667,
    92407, 100653, 27562, 64646, 70843, 43700, 69567, 36035, 24012, 18579, 45703, 226946, 19321,
    64088, 69179, 47507, 34425, 87189, 24447, 180523, 260955, 57674, 181426, 24572, 8127, 106542,
    36409, 65115, 184024, 163761, 163782, 135829, 9189, 13007, 88486, 277822, 11794, 133864,
    58562, 85121, 71659, 84975, 25072, 8238, 19283, 94705, 64959, 64443, 45917, 9356, 20357, 9094,
    168378, 125814, 21425, 101506, 79858, 89285, 12912, 114338, 156775, 168648, 248050, 120970,
    173178, 188653, 12287, 89416, 49691, 86435, 3571, 58120, 12419, 21951, 21050, 145502, 121064,
    191089, 260201, 242767, 212859, 44934, 173636, 196080, 229918, 90908, 97676, 100372, 277394,
    258295, 124613, 32373, 208722, 82595, 52482, 247124, 23187]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [188514, 63820, 78312, 132545, 26174, 24019, 111627, 41211, 23910, 205342, 265, 88753, 209, 281,
    36007, 7484, 328, 19046, 107684, 76764, 31198, 73522, 24165, 18719, 190404, 24131, 134907,
    24949, 24012, 33297, 7754, 181426, 134888, 48199, 33228, 200055, 69179, 134979, 47524, 18650,
    118281, 27347, 24629, 20287, 258962, 8079, 183709, 121793, 7717, 19003, 121441, 176318,
    176455, 24433, 85202, 113489, 25072, 100997, 29784, 54921, 168518, 27221, 7584, 8213, 18965,
    109459, 7776, 131816, 187512, 175493, 8796, 64088, 8729, 48289, 150747, 113580, 54032, 168227,
    70843, 169748, 100871, 69249, 27424, 100952, 211362, 24412, 100983, 161296, 121914, 92518,
    662, 187527, 1506, 9356, 149390, 71052, 109884, 113705, 29754, 43908, 8342, 8614, 92493,
    54878, 29957, 47762, 24465, 219012, 19634, 128533, 8648, 180523, 114160, 1592, 128962, 26614,
    28361, 106239, 10831, 120970, 247394, 50344, 223556, 24572, 43204, 94705, 100861, 28325,
    79581, 9331, 89048, 134759, 184024, 161952, 176705, 2216, 159931, 79720, 87597, 56088, 9584,
    9145, 3229, 212581, 9621, 20566, 222427, 21564, 76605, 198886, 189982, 44457, 114378, 2565,
    11221, 28222, 188318, 102204, 188653, 21666, 99079, 100306, 89489, 42583, 50834, 57256, 21998,
    144151, 131741, 127948, 93227, 13146, 129318, 12838, 133864, 8127, 169525, 45917, 206530,
    114187, 114579, 163761, 144980, 10102, 21388, 150468, 109638, 28141, 20522, 10166, 69746,
    210641, 121999, 101506, 12005, 79858, 85257, 95035, 211438, 200951, 69516, 12912, 131976,
    152324, 56420, 21705, 211618, 11283, 166041, 218377, 214360, 25399, 31720, 12470, 183051,
    72677, 119423, 34714, 111451, 12671, 22165, 34752, 67131, 10589, 66152, 106494, 76627, 58562,
    13337, 4370, 195241, 191179, 212859, 266543, 201653, 123328, 292724, 164333, 272726, 155366,
    14275, 241297, 29019, 130154, 115715, 187757, 115769, 157970, 5255, 60470, 51246, 201993,
    185408, 51314, 290626, 285381, 118726, 198928, 32192, 170884, 128568, 208029, 116121, 112481,
    15466, 15494, 126754, 51780, 113025, 15514, 76933, 51869, 252772, 116677, 220107, 45729,
    247124, 43001, 243746, 221561, 236551, 121396, 245384]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [70594, 7312, 30256, 30245, 30313, 134957, 27181, 78747, 182290, 76468, 45443, 181501, 189633,
    63980, 176432, 119912, 7436, 203662, 30367, 18537, 24117, 215085, 118297, 78788, 73551,
    168480, 19555, 69112, 27587, 49835, 171514, 85820, 72092, 215090, 135147, 190461, 29851,
    114156, 69356, 80103, 128050, 71912, 64789, 206020, 100744, 55046, 37607, 169421, 28377,
    127210, 155518, 166456, 212224, 267940, 49633, 106900, 136167, 112372, 113343, 119766, 222916,
    192881, 217017, 173653, 275540, 214536, 115641, 115904, 116501, 147261, 15540, 158903, 33442]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [32767, 70594, 30245, 63844, 30256, 30313, 68825, 78747, 176432, 18537, 253801, 53942, 30367,
    85820, 36475, 106542, 167939, 114156, 168544, 73551, 20258, 71904, 77038, 100653, 20357,
    165274, 3020, 128851, 128780, 20703, 166456, 212224, 87490, 12270, 41707, 106900, 11482,
    112372, 222916, 115200, 192881, 38245, 71322, 214536, 165721, 158903, 33443, 7024, 133097]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [7312, 63844, 30256, 18748, 134957, 30313, 72, 30245, 105848, 400, 189633, 24358, 45443, 30303,
    181501, 18752, 7883, 7436, 30367, 176432, 203662, 18537, 24117, 968, 215085, 10646, 118297,
    18517, 8191, 19555, 7849, 203667, 27587, 18885, 20258, 19365, 128016, 233597, 216542, 135147,
    190461, 114156, 20357, 21274, 36632, 211239, 49835, 111675, 10809, 200742, 193688, 106542,
    64789, 131525, 100744, 9862, 2067, 106620, 28377, 79377, 127210, 25184, 28011, 267940, 49633,
    106900, 12581, 136167, 72803, 113343, 33368, 57653, 173653, 115641, 60334, 277005, 170796,
    16737, 16789, 133097]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [32767, 70594, 63844, 7521, 18752, 72, 33177, 7436, 176432, 45624, 400, 43700, 53985, 10646,
    100520, 18537, 85820, 253801, 30367, 127191, 71763, 167939, 20357, 260944, 87490, 85121,
    106542, 968, 9862, 169508, 9397, 21274, 168378, 10809, 20558, 28011, 193688, 49633, 187735,
    100280, 195963, 38245, 91307, 214536, 165721, 156087, 150634, 116591, 258482, 16789, 133097]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32767, 63844, 70594, 31124, 72, 26174, 24019, 7349, 111627, 7521, 209, 7484, 328, 33177, 64072,
    36009, 31198, 134907, 18705, 63953, 7811, 100520, 85121, 258962, 121441, 176432, 92407, 33228,
    27566, 24447, 8796, 30367, 32940, 161296, 19321, 64646, 69179, 253801, 85646, 64088, 24629,
    926, 8729, 100653, 168511, 43700, 69072, 70843, 31389, 233213, 29754, 110850, 8614, 167939,
    128851, 31393, 85820, 24646, 934, 106542, 48365, 54496, 24408, 33577, 31641, 9862, 9356,
    184024, 163761, 161952, 128962, 79450, 128994, 21425, 20566, 33562, 54992, 85202, 150747,
    25072, 19283, 180523, 1592, 9331, 20357, 169551, 114187, 161519, 161754, 163782, 150468,
    28141, 79284, 10166, 9621, 101506, 13007, 131976, 11221, 120970, 247394, 99039, 127787, 76568,
    12287, 41705, 50804, 3530, 10377, 11794, 133864, 58562, 10592, 71659, 48103, 176407, 43204,
    8239, 94705, 45917, 94146, 235453, 216766, 142161, 89068, 260814, 42870, 168378, 20522,
    212581, 9667, 79858, 87705, 88169, 98937, 76605, 198886, 12912, 226756, 75342, 189982, 44457,
    87490, 248050, 28647, 28222, 50344, 114606, 188653, 12270, 232642, 166041, 176914, 101781,
    100316, 11321, 37294, 102347, 4157, 12581, 30058, 21050, 25602, 80577, 100280, 10589, 24917,
    13146, 115200, 13337, 195241, 216973, 241096, 195963, 38245, 201261, 242767, 212859, 44934,
    173636, 229918, 90908, 288706, 292724, 252968, 100372, 241297, 170708, 214536, 29011, 277394,
    252772, 162598, 71393, 284260, 234420, 274871, 6292, 39791, 258295, 178996, 247071, 220107,
    32373, 208722, 82595, 247124, 6690, 193501, 45222, 23187, 258482, 196969, 198044, 168140,
    133097, 167601, 7230, 250929]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [23910, 63820, 41211, 68825, 24949, 73579, 19638, 19046, 85593, 73522, 400, 45684, 121914,
    29784, 168227, 134888, 48199, 128050, 18965, 113580, 54032, 131816, 100861, 128533, 211362,
    36409, 33637, 798, 79002, 168518, 192760, 72129, 89048, 114579, 168544, 57674, 10831, 127948,
    53942, 71800, 27424, 100111, 33297, 20287, 28325, 165274, 3020, 200372, 173400, 21564, 85257,
    102064, 89285, 166456, 188318, 75220, 42583, 222916, 11835, 191179, 285297, 223038, 97892,
    197963, 43001]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [78768, 23932, 68825, 127063, 26205, 43637, 73579, 85780, 45624, 183198, 154519, 19638, 78752,
    18579, 53886, 126672, 53942, 69567, 36035, 34425, 45684, 121914, 33637, 54034, 43791, 165274,
    1810, 199608, 100097, 127191, 36409, 79002, 168518, 57674, 76532, 48603, 230861, 31845, 69770,
    173400, 212434, 85257, 89285, 44418, 151506, 173178, 89416, 75220, 95410, 191089, 181243,
    285297, 196080, 178022, 162538, 52482, 52564, 104925, 16722, 272350]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [23910, 41211, 201, 18575, 26205, 24949, 193271, 19046, 45624, 19634, 118281, 400, 18579,
    154519, 390, 187527, 20558, 18537, 34425, 18965, 54034, 168227, 128533, 53886, 211362, 127191,
    48385, 131495, 100861, 43791, 192760, 114579, 10831, 134888, 71800, 48199, 100097, 33297,
    36409, 19081, 968, 89048, 200372, 48603, 31845, 21564, 28011, 85257, 12107, 94392, 37184,
    173178, 188318, 193688, 75220, 136036, 187735, 145526, 136722, 140934, 95410, 191179, 220704,
    223038, 156087, 250657, 43005, 6739]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [18352, 237, 41211, 23932, 201, 35930, 86, 193271, 29638, 127063, 18575, 45624, 183198, 26205,
    19638, 154519, 53886, 43637, 18579, 43095, 400, 187527, 34425, 45684, 211362, 127191, 43791,
    10831, 36035, 390, 8751, 100097, 26352, 36409, 19081, 968, 168518, 48603, 230861, 109634,
    10178, 31845, 173400, 94392, 37184, 193688, 75220, 98819, 199608, 95410, 191089, 196080,
    162538, 234519, 43005, 52564, 16722]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [32767, 70611, 32793, 31124, 23951, 27159, 35362, 70594, 107768, 26220, 7521, 121793, 74835,
    63930, 127063, 183198, 108196, 78814, 43648, 18705, 30367, 18517, 69567, 70673, 43637, 53942,
    35470, 85121, 233213, 54333, 76188, 33228, 176432, 41354, 36163, 33660, 246004, 113534,
    183709, 126672, 85172, 100653, 30378, 125789, 149165, 111912, 259751, 160866, 43692, 7811,
    154519, 32940, 161296, 73738, 33577, 19638, 161318, 31389, 48210, 31500, 41395, 48365, 54496,
    168511, 70843, 118363, 167939, 70780, 92470, 118388, 64519, 26588, 8838, 31621, 41609, 42858,
    76268, 19587, 43845, 1981, 106349, 79148, 54992, 110850, 71722, 29957, 79131, 64072, 27538,
    31393, 69072, 1261, 36409, 257355, 47905, 19548, 45684, 28074, 71659, 84961, 31173, 43204,
    25072, 94705, 113634, 8659, 42826, 150747, 19283, 168518, 8415, 32997, 27984, 37033, 108471,
    161471, 151956, 9845, 26352, 128731, 161389, 44367, 254216, 94146, 20383, 48638, 161564,
    79454, 36987, 161404, 151949, 161589, 89221, 114562, 45917, 85989, 161472, 220264, 156366,
    161450, 161488, 161519, 161754, 94878, 161760, 3264, 45999, 20615, 9313, 42550, 169981, 44022,
    64980, 45546, 31641, 122200, 142161, 184212, 3020, 24727, 184024, 161529, 177275, 28141,
    168378, 1848, 161968, 49096, 212190, 43226, 92696, 76342, 84741, 176638, 56752, 44409, 44418,
    96351, 65892, 151506, 193553, 161676, 88486, 66765, 76568, 163924, 28688, 50414, 13053,
    100316, 37849, 95238, 129405, 86435, 21951, 41536, 162120, 97005, 161914, 97038, 41806,
    142216, 199608, 145502, 56470, 25602, 42922, 136692, 57501, 3852, 173332, 10589, 20218, 24917,
    11790, 37962, 11839, 246610, 230861, 24594, 11950, 161788, 30912, 79892, 49422, 72443, 145329,
    75196, 96282, 50141, 195723, 28027, 114338, 111360, 254779, 66590, 28582, 237096, 44476,
    161638, 114398, 145800, 96387, 31909, 72485, 235105, 140248, 31673, 175031, 96844, 165309,
    96494, 49677, 72592, 161830, 145725, 37294, 161840, 38023, 3677, 72244, 161861, 99167, 211480,
    102473, 129272, 96611, 277822, 21012, 126720, 94957, 181361, 41833, 216796, 66123, 69530,
    121064, 29930, 12745, 44314, 50539, 99257, 89808, 93226, 31808, 11812, 78555, 131762, 254237,
    75127, 86196, 248034, 28491, 94164, 98937, 69496, 12115, 77373, 96298, 34537, 44483, 28715,
    41519, 172904, 149694, 33075, 2789, 231501, 72077, 161878, 114490, 72673, 69922, 26886,
    102493, 207038, 218436, 180660, 194315, 80577, 84865, 246136, 140388, 31587, 10592, 135623,
    75459, 192881, 13337, 216973, 212817, 115239, 151554, 162223, 271476, 86683, 99921, 235738,
    290437, 44934, 38371, 162266, 162316, 128250, 162330, 44954, 90908, 214809, 42720, 41943,
    42985, 270115, 273696, 32053, 94522, 218517, 78565, 162426, 166890, 13947, 41990, 219435,
    288935, 170581, 32069, 178004, 288385, 152674, 81089, 59799, 260345, 14129, 162485, 32086,
    146452, 185186, 162496, 230049, 205810, 38780, 75647, 213029, 162538, 241297, 76946, 152776,
    99580, 175142, 165698, 272206, 162548, 224734, 162598, 15730, 162634, 71393, 280307, 162671,
    52152, 276692, 162700, 197907, 61791, 248568, 239259, 287762, 16118, 43337, 39863, 220107,
    260900, 280324, 247124, 246391, 39966, 116948, 104536, 43005, 179074, 162921, 45222, 16611,
    221549, 264767, 45251, 25989, 250005, 256045, 16722, 68270, 40282, 196992, 6955, 243830,
    40444, 193942, 270510, 202956, 118965, 62498, 73405, 16949, 73412, 234657, 162954, 225067,
    243869, 125146, 251806, 287082]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [105214, 29417, 182194, 93503, 162985, 33475, 192244, 258391, 234781, 290008, 53064, 286302,
    203080, 83059, 204376, 174552, 285613, 163056, 243042, 86979, 159314, 256943, 273511, 148555,
    84540, 266697, 285512, 163162, 91703, 150197, 292109, 164699, 93622, 125351, 98208, 45349,
    281287, 125400, 63260, 190132, 35238, 163318, 218097, 163337, 99660, 163391, 274247, 163407,
    163418, 258055, 179730, 277569, 214119, 286356, 265322, 148835, 275485, 163440, 117978,
    266094, 17826, 163557, 27130, 93737, 23701, 92196, 98499, 286110, 32704, 285971, 141734,
    41007, 163632, 163649, 154471, 144086]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7, 7306, 68784, 23901, 27181, 111627, 24019, 180216, 69050, 85780, 96074, 85540, 47507, 134781,
    85593, 54205, 188545, 18650, 18579, 63952, 118311, 74861, 18916, 7621, 163699, 54034, 54122,
    79002, 33637, 36462, 70749, 79026, 708, 64844, 106055, 43678, 68954, 30528, 100111, 220020,
    8017, 45703, 211527, 377, 1307, 1407, 144254, 135179, 54961, 173385, 19836, 24646, 47955,
    87189, 45529, 169551, 111281, 68978, 24568, 54296, 8238, 64940, 64959, 215729, 46818, 64443,
    190497, 260955, 165274, 48564, 165420, 1810, 36949, 135829, 24631, 926, 35581, 76578, 85961,
    65115, 219847, 79284, 9667, 9692, 33687, 75342, 168648, 12197, 28647, 37792, 171533, 166393,
    37508, 182993, 107741, 79342, 26601, 216766, 89068, 77460, 9094, 189028, 1927, 173400, 243156,
    152280, 88169, 174953, 231514, 2495, 125962, 131976, 164384, 96380, 173178, 122268, 45863,
    145402, 89416, 58088, 109549, 160712, 33096, 129250, 89679, 28805, 75376, 11580, 70083,
    157024, 85307, 112372, 127948, 190874, 269991, 260201, 165594, 157293, 288693, 181243, 191229,
    196075, 196080, 133045, 273204, 97699, 165648, 14165, 33123, 163990, 165770, 283831, 61616,
    235204, 73293, 116789, 165804, 288299, 61854, 124613, 82515, 168745, 116964, 165852, 126619,
    199442, 232637, 62412, 138744, 133659, 245310, 246021]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [23910, 23982, 47242, 35930, 68898, 63820, 30821, 7498, 30405, 7510, 205921, 41260, 190404,
    19012, 113489, 73579, 76495, 120561, 160881, 165948, 154497, 78833, 71788, 128533, 43093,
    200472, 242445, 69173, 64605, 64721, 68933, 20248, 1006, 85820, 71912, 64451, 135160, 9038,
    173134, 76532, 127509, 128851, 127594, 37644, 28674, 10547, 134907, 83942, 88892, 76822,
    43910, 24412, 27849, 54876, 219026, 98898, 205800, 50091, 232690, 49632, 47056, 89738, 146141,
    285297, 262431, 166783, 103972, 237646, 39683, 257733, 169042, 284156, 16251, 254017, 138632,
    62281, 209064]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [18385, 43516, 35930, 47242, 23982, 7498, 7437, 30405, 36027, 33509, 205921, 180237, 86, 70644,
    154497, 120561, 226946, 227048, 76495, 134907, 43132, 54456, 64497, 100424, 24012, 64723,
    48390, 54141, 135164, 194220, 69173, 47498, 88743, 303, 68935, 1006, 88892, 176407, 73556,
    1439, 71904, 131796, 78833, 54739, 43093, 242445, 142580, 37636, 9189, 49147, 145511, 76822,
    8751, 64451, 54876, 98898, 94796, 36868, 36506, 48577, 168531, 163818, 28157, 56773, 50091,
    200756, 192722, 232690, 169699, 57989, 184407, 252194, 180611, 89738, 243230, 21080, 146141,
    173248, 269908, 23187, 62281, 228111, 111598, 112708]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [68898, 30821, 86, 33509, 7498, 30405, 7510, 42381, 135019, 41260, 154497, 193623, 54603, 41322,
    27360, 226946, 26291, 54926, 41225, 64088, 69179, 47479, 134907, 29754, 98669, 27562, 36035,
    73579, 24012, 64605, 71912, 43095, 163782, 168531, 128994, 47498, 85820, 176407, 131428,
    21219, 180523, 163761, 76532, 128851, 37644, 9189, 248050, 34622, 30058, 22044, 89738, 10547,
    42805, 68935, 25027, 100798, 64451, 176285, 77038, 36432, 54739, 9038, 98898, 121941, 36506,
    173134, 163872, 3229, 204596, 212434, 87705, 84070, 13007, 11221, 37753, 232642, 232690,
    166041, 102302, 267291, 49691, 3571, 180611, 37418, 30516, 215665, 25509, 41447, 95410, 22262,
    242767, 285297, 212859, 162275, 173636, 229918, 41952, 164762, 257733, 258295, 178996, 32373,
    16270, 82595, 193501, 254017, 23187, 228111, 209064, 133097]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [35930, 23982, 30821, 180237, 26207, 353, 86, 43551, 33509, 150376, 41267, 193623, 41260,
    190405, 8751, 131796, 43775, 176475, 43132, 226950, 54456, 41322, 41225, 36035, 68875, 54141,
    26291, 211886, 64088, 47498, 24012, 88892, 71904, 19759, 160881, 120443, 43093, 274492,
    163782, 2426, 303, 176407, 108253, 73556, 944, 131428, 24582, 27360, 211553, 209838, 121941,
    206558, 200693, 3229, 37636, 9189, 49147, 34622, 100424, 25031, 19699, 64450, 176285, 1502,
    165948, 98898, 140471, 36868, 65496, 36506, 163872, 204596, 194220, 1909, 212434, 87705,
    84070, 200756, 111415, 93900, 37753, 232690, 102302, 177136, 3519, 184407, 180611, 37449,
    257396, 215665, 70069, 44290, 22044, 89738, 243230, 142712, 22102, 146141, 13491, 164943,
    230043, 257013, 16099, 82595, 254017, 117257, 228097, 40299, 112708, 35024, 16852, 133097]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [7306, 23901, 43516, 18385, 42341, 27181, 86, 35930, 7462, 23982, 7437, 84608, 33509, 68825,
    46506, 96074, 18772, 193383, 7633, 24369, 18650, 64368, 63952, 100424, 180237, 70644, 68875,
    18579, 43551, 353, 47498, 118311, 43132, 193623, 303, 176475, 43728, 71904, 26508, 64291, 311,
    100097, 163699, 144254, 68954, 8751, 54116, 43093, 8857, 68853, 64940, 226946, 74432, 106219,
    24568, 27388, 33643, 45658, 64653, 79026, 36329, 88892, 1439, 47940, 47955, 92502, 8238,
    54314, 799, 131545, 87404, 24012, 64723, 73556, 48273, 8017, 1305, 176285, 48390, 54141,
    222376, 26291, 64844, 120811, 35489, 9562, 43678, 21203, 176407, 131796, 87197, 64957, 19840,
    31541, 1502, 94796, 48564, 2304, 128094, 189028, 36949, 194220, 142580, 183368, 34495, 274626,
    89315, 232690, 75376, 223543, 243230, 128050, 85816, 19699, 54296, 45703, 45529, 32832, 65496,
    36506, 48577, 1810, 111281, 9189, 49147, 173392, 45854, 140194, 37110, 200756, 131976, 111415,
    92997, 37730, 37753, 96380, 12270, 84863, 57989, 38012, 45510, 171533, 3519, 57276, 206919,
    177468, 44290, 94962, 77712, 93168, 93194, 43882, 46871, 65115, 36868, 89043, 28157, 122230,
    88985, 66474, 88150, 56773, 80345, 89827, 71189, 50091, 85257, 220497, 31886, 174953, 168648,
    28647, 169824, 164384, 28674, 192722, 259005, 89978, 216589, 177136, 89459, 164883, 166393,
    184407, 58090, 252194, 37358, 3700, 101848, 41779, 89694, 172150, 206077, 28805, 80547, 28857,
    70069, 154688, 157024, 89738, 85307, 142712, 3801, 12772, 89766, 67153, 90786, 146141, 273204,
    170617, 271519, 252915, 81081, 230043, 288538, 100042, 225610, 285042, 147437, 15865, 134717,
    245195, 165020, 269908, 197947, 52396, 252457, 16099, 227952, 126619, 285927, 117257, 62281,
    228097, 62315, 16783, 40291, 62412, 112708, 16852, 138846, 264813, 198393, 71468, 100054,
    292168, 166004, 87005, 93578, 95709, 272580, 214010, 46403, 23585, 289146, 262646, 167841,
    98422, 164579, 203431, 267915, 17998, 18010, 23753, 35843]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [111627, 24019, 45774, 85502, 112801, 85782, 70712, 36027, 192651, 150343, 74861, 128521, 85593,
    120561, 78867, 189362, 95970, 85542, 77038, 64876, 242445, 141958, 88743, 1006, 96024, 54034,
    54187, 226724, 35621, 190497, 168573, 181710, 277745, 125944, 102793, 169699, 86524, 37508,
    21080, 377, 74389, 76800, 41625, 71674, 43775, 85939, 85961, 165274, 98898, 77306, 65226,
    168531, 79284, 10218, 96202, 2576, 13016, 145402, 173495, 42602, 225995, 11580, 49744, 235204,
    116789, 124613, 40176, 234675, 154160, 234913, 63074, 139105, 83400, 235065]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [7323, 68813, 112801, 42406, 26207, 85782, 36027, 70712, 74075, 150343, 54348, 92554, 85593,
    32956, 85542, 85580, 120561, 187489, 181396, 192651, 154569, 78867, 220162, 92426, 274492,
    141958, 88743, 1006, 96024, 74389, 54034, 226724, 33916, 160622, 64876, 181710, 277745,
    169699, 225995, 86524, 21080, 27693, 26554, 85931, 106130, 76800, 41625, 71666, 43775, 54187,
    64489, 41644, 85939, 85961, 9356, 77306, 168573, 65226, 198224, 10218, 87616, 140185, 69804,
    206642, 50043, 163916, 65830, 2576, 13016, 102793, 173495, 44575, 4090, 95248, 21832, 89504,
    42602, 69978, 25560, 30052, 149341, 66042, 109851, 90413, 172799, 267539, 14443, 124613,
    158801, 245320, 31092, 17510, 83402]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [63, 111627, 85502, 24019, 85780, 26207, 19160, 74861, 18916, 32956, 71563, 24582, 128521,
    182993, 95970, 190254, 120443, 274492, 163782, 37644, 93900, 181396, 85542, 7623, 96024,
    108253, 36432, 19759, 220162, 708, 135179, 227048, 189362, 109022, 35621, 3229, 2426, 125944,
    2495, 84070, 125962, 12197, 169699, 145402, 37449, 37494, 37508, 36035, 377, 944, 43775,
    126870, 41644, 165274, 206558, 96202, 79502, 50043, 163916, 75342, 2576, 177083, 44575, 2889,
    11580, 97019, 22044, 90329, 22102, 91157, 97801, 235204, 73293, 116789, 6293, 224785, 124613,
    82595, 40176, 234675, 95639, 234913, 93563, 53249, 192443, 235065]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [63, 31140, 64052, 26207, 42406, 390, 36027, 70712, 212317, 33857, 19160, 85593, 190254, 24582,
    32956, 150343, 54348, 71563, 100461, 92554, 74861, 220162, 95970, 154569, 274492, 141958,
    30312, 181396, 96024, 944, 194023, 36432, 41625, 803, 109018, 181710, 37644, 277745, 149563,
    93900, 169699, 37494, 86524, 36035, 85931, 34058, 106130, 76800, 19759, 43775, 708, 126870,
    64489, 841, 33916, 41644, 9356, 85853, 3229, 3259, 10218, 87616, 140185, 163824, 248020,
    79502, 206642, 42470, 50043, 163916, 2576, 177083, 44575, 4090, 89504, 195659, 37449, 3791,
    225995, 11580, 149341, 22044, 109851, 99507, 6293, 227937, 245320, 31092, 53249, 192443,
    92176, 105542]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 18352, 7306, 68784, 23932, 86, 111627, 105825, 24019, 30821, 33509, 45624, 88732, 42381,
    83740, 26205, 390, 18579, 7621, 190405, 135019, 41260, 42805, 18916, 32956, 43775, 41322,
    74861, 226950, 54456, 43095, 118311, 98669, 30392, 54157, 54926, 36035, 70749, 41267, 24012,
    108253, 24646, 100097, 27360, 211527, 41225, 215729, 26291, 377, 27337, 1407, 45703, 135179,
    209838, 65115, 926, 24572, 25061, 182993, 33532, 220020, 8021, 127191, 21219, 121941, 260814,
    57674, 30882, 55652, 48603, 3229, 79284, 2426, 37644, 9189, 68978, 100798, 176285, 24582,
    19759, 35581, 26601, 32832, 180523, 36506, 161952, 206558, 134516, 163782, 149394, 204596,
    2345, 2354, 33687, 44163, 1927, 168648, 12197, 248050, 28647, 30938, 37731, 122268, 232690,
    145400, 102302, 37792, 176914, 171533, 30058, 22044, 37508, 89738, 8191, 25027, 8127, 64450,
    36432, 27849, 79342, 195483, 98898, 216766, 56529, 163872, 9667, 9692, 27962, 1897, 20566,
    173400, 125944, 2495, 125962, 33206, 37184, 13007, 93900, 13014, 37753, 28222, 173178, 99039,
    12270, 89416, 25366, 89459, 11321, 33265, 3530, 58088, 4157, 180611, 58120, 33096, 30516,
    3741, 37449, 29918, 28805, 165556, 11580, 71285, 44290, 72273, 190874, 11794, 95410, 4426,
    260201, 157255, 267520, 44894, 242767, 38330, 212859, 162275, 173636, 285331, 196075, 196080,
    229918, 41952, 164421, 129742, 99968, 133045, 97600, 38620, 178022, 165648, 100372, 262250,
    157837, 5197, 269053, 235204, 73293, 45126, 32261, 167273, 165805, 258295, 252457, 224785,
    32373, 16270, 82595, 32399, 254017, 23187, 228111, 40299, 62412, 42096, 40304, 35024, 133097,
    246021]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [85780, 72, 27181, 7498, 36009, 154497, 47507, 7484, 78768, 7510, 70703, 36462, 85540, 134907,
    29638, 161281, 69179, 47479, 43678, 64605, 30528, 79026, 54296, 54122, 131495, 165274, 1810,
    12860, 24629, 934, 131428, 46818, 144254, 85961, 9862, 219847, 220056, 89068, 128994, 135829,
    30874, 57978, 232642, 166041, 20128, 12419, 160712, 215665, 21050, 137033, 164762, 97699,
    130041, 33123, 257733, 124613, 82515, 193501, 133659, 7230]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [23982, 23901, 35930, 27181, 47507, 353, 36462, 193383, 134781, 43551, 29732, 30528, 79026,
    120443, 274492, 43132, 68954, 8751, 54116, 54141, 211553, 45529, 160881, 64844, 19699, 54296,
    131428, 46818, 144254, 187526, 140471, 200693, 189028, 128994, 194220, 1909, 49147, 142712,
    43678, 19836, 24631, 73556, 190254, 944, 89068, 48564, 1810, 164608, 111281, 174953, 89398,
    20128, 3519, 247533, 160712, 257396, 215665, 70083, 157024, 13491, 38408, 124613, 16099,
    202822, 117257]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [63844, 201, 35930, 72, 237, 41211, 26174, 18575, 53886, 7498, 193271, 7484, 36009, 7510, 36462,
    70703, 29638, 154497, 134907, 24447, 29732, 799, 64605, 30528, 934, 19699, 131495, 140471,
    69179, 31198, 24629, 48199, 131428, 36361, 1384, 142157, 144254, 1498, 85961, 9862, 36874,
    220056, 89068, 37129, 226756, 3388, 20128, 21050, 12860, 31003, 235711, 38412, 137033, 33123,
    257733, 193501, 133659]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [23982, 35930, 193271, 237, 36009, 353, 18575, 7484, 193383, 36458, 212317, 29732, 134907,
    70703, 31198, 799, 36598, 26269, 64605, 54122, 211553, 160881, 120443, 29638, 934, 19699,
    36476, 45529, 131495, 43791, 140471, 200693, 49147, 43132, 19836, 24629, 8751, 944, 131428,
    36361, 1384, 9862, 220056, 164608, 194220, 37129, 226756, 3388, 89398, 232642, 20128, 102320,
    247533, 160712, 20147, 89635, 33715, 97019, 21050, 41566, 21183, 38412, 38416, 207358, 4742,
    16099, 45729, 202822]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [63, 23901, 43516, 42341, 86, 111627, 24019, 35930, 23982, 7462, 71524, 35952, 33509, 180237,
    26207, 45624, 88732, 193383, 43584, 47400, 390, 43551, 24369, 7623, 63952, 68875, 18579, 353,
    64088, 944, 220162, 47498, 43132, 8751, 74861, 36035, 303, 47630, 43728, 95970, 212317,
    106219, 100097, 190254, 193623, 120553, 43775, 18853, 36067, 32956, 7889, 163699, 8006, 43093,
    176285, 47940, 64940, 19759, 64653, 144254, 274492, 181396, 95956, 19160, 211553, 71563,
    87316, 54456, 64844, 26508, 75089, 24012, 108253, 24582, 27388, 54116, 54141, 26291, 120443,
    37664, 26351, 88892, 47925, 73556, 19699, 8021, 92502, 54157, 799, 211886, 79026, 109022,
    9562, 3229, 183368, 37110, 1305, 194023, 45703, 131796, 32849, 160881, 36458, 19840, 716,
    126870, 54961, 209838, 841, 31541, 43882, 140471, 163782, 71060, 2345, 2426, 183021, 106734,
    44247, 93900, 30938, 232690, 229257, 85816, 36432, 27849, 45529, 41644, 9356, 2093, 85853,
    222195, 260814, 56529, 134516, 48564, 2304, 149394, 79284, 163818, 194220, 37644, 163824,
    206746, 37049, 34233, 26796, 163916, 125944, 2495, 168648, 111415, 127608, 37753, 96380,
    12270, 89398, 44575, 44597, 3519, 93978, 3567, 58090, 247533, 37449, 29918, 37494, 177468,
    86526, 57454, 44290, 22044, 142712, 94963, 46678, 176407, 26601, 1502, 32832, 98776, 195483,
    163749, 44055, 36506, 206558, 9427, 36916, 163872, 44163, 254458, 9189, 49147, 88985, 79502,
    205402, 50043, 56773, 92922, 127253, 233639, 12197, 2576, 164384, 177083, 89978, 216589,
    80472, 89416, 38012, 46100, 180611, 160712, 195734, 30516, 93135, 101848, 41779, 172150,
    206077, 20164, 28857, 11580, 89738, 85307, 22102, 145511, 214922, 33735, 38330, 220704, 38408,
    164943, 41952, 164421, 252305, 288864, 91157, 5133, 91350, 73293, 274895, 165805, 16099,
    82595, 221531, 224910, 40299, 40304, 138769, 112708, 35024, 138846, 120784, 7131, 271725,
    91397, 198393, 253454, 254159, 100054, 148477, 218804, 292168, 239565, 263515, 91690, 93578,
    17328, 272580, 179644, 229243, 32703, 274260, 23614, 98412, 40778, 221854, 94272, 42281,
    94108, 180023, 228552, 139634]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [7, 7306, 18385, 18352, 64052, 7437, 27181, 96074, 18916, 26269, 70749, 43678, 118311, 24568,
    21219, 48390, 135179, 48577, 189028, 311, 36122, 87197, 64959, 27360, 65115, 211416, 1810,
    204596, 111281, 174953, 125962, 200756, 28214, 145402, 177136, 121042, 75376, 157024, 42930,
    146260, 273204, 252914, 100372, 288538, 235204, 116789, 197947, 224785, 62412]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [7306, 31140, 64052, 18385, 7437, 18793, 68825, 96074, 46506, 84608, 36027, 54348, 64368, 70712,
    18916, 8828, 30312, 35942, 33857, 26269, 118311, 154569, 100461, 70640, 311, 85931, 54564,
    128699, 33916, 46947, 274626, 96024, 24568, 54314, 45658, 803, 36329, 48577, 277745, 4090,
    68954, 87197, 87404, 35489, 74432, 128094, 10218, 87616, 86180, 206642, 88150, 174953, 200756,
    57989, 42560, 177136, 75376, 157024, 223543, 243230, 2943, 252915, 288538, 61616, 116789,
    273917, 227937, 62412, 245320, 95709, 167841, 92176, 228528]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [7, 7306, 18352, 30821, 74708, 23932, 30312, 42381, 18916, 7484, 29732, 41225, 26229, 204455,
    41260, 26269, 24568, 70749, 118311, 934, 128043, 135179, 168532, 204596, 125962, 42805, 36361,
    21219, 98898, 36598, 220477, 48603, 45969, 190578, 198224, 3388, 42560, 20147, 71285, 21183,
    4742, 146260, 248178, 4903, 100372, 262250, 60017, 45126, 224785, 62412, 40330]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [31140, 18352, 64052, 47368, 18793, 7437, 23932, 18385, 109097, 29732, 64368, 30350, 36027,
    96007, 54348, 74708, 169478, 30312, 118311, 18916, 35942, 33857, 26269, 36361, 154569, 204455,
    188545, 100461, 48103, 85931, 26381, 128699, 255819, 183665, 36122, 77425, 78429, 92441,
    36278, 45658, 36329, 222003, 220477, 48577, 204596, 190578, 88965, 206015, 46947, 3388,
    102462, 21219, 87404, 189169, 35489, 76308, 48603, 195515, 122061, 86180, 206642, 145141,
    57989, 42560, 177136, 20147, 43308, 73825, 223543, 156747, 2943, 72273, 100372, 60017, 261392,
    227937, 245320, 234913, 98112, 98390]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (4,0,4) (7,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (4,0,4) (7,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (4,0,4) (5,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (4,0,4) (5,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (4,0,4) (7,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (4,0,4) (7,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (4,0,4) (5,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (4,0,4) (5,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (4,0,4) (7,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (4,0,4) (7,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (4,0,4) (5,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (4,0,4) (5,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (4,0,4) (7,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (4,0,4) (7,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (4,0,4) (5,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (4,0,4) (5,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo5.R08.PosZ
