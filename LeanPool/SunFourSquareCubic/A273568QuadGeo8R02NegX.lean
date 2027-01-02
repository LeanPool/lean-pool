/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R02Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R02.NegX
/-- Packed bitset 0 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask0 : Nat := sunMask% [
  "fa22a3f2a2a7f626bff48491f240f1f4fce5f3f191f31191f2f2a3fffffff19f9ffffffff02081f98889f9",
  "888ff00081f11f93f110cff8a889f840f1ff9dddfaaaabf100f1ff09896fa2f3e222fb222fef54f4c5f068",
  "f17555d502f8c11111d94230e1ffffff33bfffffffff1424c1af00c10180c90010c10f08c30210c998e8cf",
  "8040e1315ddfeafaeb0100f54ffcc52a62a3bf22e3f226ff3226a32a62f36f66f722f2a33f33b3e23aa3ff",
  "ffff77fff7666fe73222a3f3a2a323faa3f222a3323ab32233abbbbfbba262a3ffffffa222f33322fb2f2f",
  "abba62b3b222aba226afdf04838045f3e644c7f2f093b111f3c03f8ffffffff19fd7c445cf902183b9999b",
  "cdefc7a00083800983c454efc8a88bffffffb155dfaa22a3e32afb9f19932aa2f3baa6f32aa6ffffffff08",
  "c0f16efcff4ef4f5ff91f348b4f1ffffff19bff14cc5f718aff12b84f199c8f94fc4f52888f7ffffffd9bb",
  "f988c8f13995f12af2f34f8ff10f89f9fffffff773b33337bf999d9f1151f37555d713f193f11193513197",
  "ffffff55dfd75557d7133193b1199311f193115193511997111f9b99b99b9151b3b115d333f7b33333f33f",
  "3bb32fa6f7a222a3ffffff520c810241f16644d503f081131191623aa3ffffff539f914645f7ffffff6744",
  "c503888f8214818a888bfaf889aaaeab8f40a13f3ddf2222a303f0f10f1891g144/2eafa3aaafabaaafaff",
  "8ffa908cff1eccfed4affe1fd5ff5483fa1ffffff599ff14cfff719fff13b2fa3098fa3081fb90f0faffd5",
  "ffdf8afa988cfafffffff2a2fa3090ff1cf9fad2ee2a3a622a32e66af7627a70641f564c4c506f4819db99",
  "944f6c7ffffff15bf956c45df153191ffffff2fa2e30400818438f3049089ddf99fa440a1bd9dd9262fa30",
  "500f18f8a89fa26b7a226f77666ff100f954444ffef46d513f5f5111595f03595ffffff33bfb74745f7f0f",
  "4952504954fa6950004f5000c9700149d8aac9d8044f53115d5ff27b74104f50f0cb5ffaabbffa2b33fbfb",
  "f5fc4d5ffffff7fe6f71fff911f99d15fb191g12/7fc5d71fb1d13f80915f90913fc0911ff99bffffff9fa",
  "a999fcff13f95d13fa6b31f80f31f8cd1aaafbbaaafbbffffff9b9f999acff9eeefff8bff9bbb9f99cabfb",
  "9ffffff9b9ff9cfcfdf9eff99ef9f998b8f9b8a9f9f8e8f9baa9f9f8aaf99cecffdbbbfd9aaffbf8b8ff9c",
  "fcfddg144/2a26a7a226e7222faf1f24a50f44f5f444e593f5b511f7b5f13ca5ffffff139fbf4445e71f24",
  "a52904a5898cfd1304af004ca70014af88acada267a7311df5666fe7010ff50f0ca56e67e7a233a36667ef",
  "3295c102c9f17645e512f58f3b3bf3423181g12/4645cf9223836301834f818b2223a38f09934611898af9",
  "c9a241a33355d16f67e71309f10f2f812aa2a7a2a2a722ffaf109687ffffffe4c4c702f087119197f0b087",
  "ffffff119f9744c5eff8aa8fbb88cf89898f44dcc788889f15919f88bf8f91f1b7f7ddd77ee6e737b3f7ff",
  "ffffff2fa3ffffff2f2fafff0f812fffff6f4fc51fff899fff996fffa7ffffff1f9f91ff4fc7ffffff6f4f",
  "cf0f8f910fff81ffffff3f3fabffffff9f4fa13f1fd92f2ff30f0ff14fcfc5fff7f7e6f6f776f6efffffff",
  "46f4ffe6f4e557f5d557f7d5f6f4f5ffffff57ffd546f5c756f4d56ff4cfdffccd6ffcc5e6ffe746f4cdce",
  "fccfd7f5f5ffffff66f6e747f4f54ffccdffffffa323a3233faf1105810341f16f45c513ff9111f191g12/",
  "199f9f5547c7f121813111f111f191011191ffffff013389cba989c545e5fffffffbfbaf2121f10f2981ff",
  "ffffa2aaa366e6ef1195914fc4f7eccccd02f08111f1f140b081ffffff119f914cefc713b1f1218081ffff",
  "ff8080892188f300908ff8ac8b80dfa13195d1a3afa30180f14f88a16e76e7e666ff66ffef544fcf4646f5",
  "eccccd46f4c555d5dd44f5f5g12/4445f75c64c5edccddf7c4c7ffffff444fc7c456cdddfddde676e7fddd",
  "dd666ee74ff4f5ffffffaaaaabaaeaafaaaeeff98c89a8c8f9ecfccdbaf889b9d999e8b8abffffffbf9f99",
  "g12/a98989b99f89a8898da8888befdccfa8acc9b9d9b9b9fdf9faaaaba988f9efcccffa36abffbfabfab6",
  "aff415e9fffffff454edf6f6edfffffff135fdg13/45deff834a9f336abf5f4a9f2f6fbf0fcabf094a9faf",
  "fa9f8dfa9f11ff9fbbfbbf336fbff1cf97ffff7f7fff7ffffff5df5f555f5f5ffffff57fff5f7f5d775f5d",
  "5ffffff55ffd5fffffff5f5df75f5d755f5d555f5d555fdd7f5f5fdffffffd5f5f5fdfdddffffff55f7ff5",
  "ffddfaaaaabe667ef2226ff15f4890040f9fccccf06f08b1115994030a9ffffff119ff944fdcf10f08d231",
  "089018f89ffffff0f4f8b0010898aad898250a93115d96666ef0106f90f28892b22b7g12/110ce11140f16",
  "544e507f0a11f11b941f0a1ffffff119fb16565e733b2f3ffffff0190f1a1f0e1b3fbb34114a9ffffff81c",
  "4a33115f163b2a30188f14f4ce5g151/b22f3fa26aff82481f8e1f1ff66effaf8f1fdfdddf83081fffffff",
  "9bf91fc65cff93191f92081ffa285f82a81fa2af3f830f9f9bd99f979f1f93dd1faf2a3f920f1ff28812a2",
  "aa3ea2fa326affff2fea32f6af3666ee733fbb73b3bb3fa3aa3ffffff33bfb3666fe737faa3f72ae323aaa",
  "3222aa3333fb3ffffffbaeabba26aa3333ff3222ba3232af3ff2ea3"]

/-- Packed bitset 1 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask1 : Nat := sunMask% [
  "fa22a3f222a3f226aff00481f040f1f4f4c5f3f191f11191f232a3fffffff19f9ffffffff02081f98889f9",
  "888ff00081f11f93f0108ff8a889f040f1f99dd9faaaabf100f1ff08812a22e3a222e32226ef54f4c5f040",
  "f17555d502f0c11111d14030c1ffffff33bfffffffff1020c12f00c10180c10000c10f08c30010c988a8cf",
  "8040e13115dfaaaaeb0100f14ffcc52a22a3af22a3f226ff3226a32262f36666e722f2a33333b36232a3ff",
  "ffff77fff76667e73222a3f322a323a2a3f222a3222aa32232abbbbbbba262a3ffffff2222f32322f32f2f",
  "a3aa22a3a222a3a226af9f04838040f3e444c7f2f0839111f3c03f8fffffff919f93c445c7902083b9999b",
  "c5cfc7800083800883c454cf88a88bffffffb115dfa222a3a322f39f19932aa2f3aaa2f32aa6ffffffff08",
  "c0f16cc4ff4ef4f5f991f148b0f1ffffff199ff14cc5f718aff12980f18988f94cc4f50888f3ffffff99b9",
  "f988c0f13995f12aa2f3098ff10f88f1ffffffb333b33337bf999d9b1151f37555d713f193f11193513193",
  "ffffff55dfd75555d7113193311193119193111193111993111f9b99b99b9151b33115d33333b33333f33f",
  "3bb32a22f3a222a3ffffff1204810240f16644c502f0811311916232a3ffffff139f914645f7ffffff6744",
  "c503808f0200818a888bfa9889aaaaab8f40a13315df2222a303f0f10f0881g144/2a2fa3aaafab2a2faff",
  "8ffa1084ff1eccfed0affa15d5ff5483fa1ffffff199fb14cffe718fff12b2fa3098fa1080fa10f0faf5d5",
  "ffdf8afa9884fafffffff2a2fa3090ff18f8fa92e22a3a622a32626af3626a30440f16444c506f0819d999",
  "94474c5ffffff159f914445c7153191ffffff27a2a30400810408f30410899db99f8440a1bd9dd9262fa30",
  "500f18f8889fa26b7a226b76666ff100f954444ff6f44d513f5f5111595f03495ffffff33bfb74445d7f0f",
  "4952104950f84950004f5000c9700149d88ac9d8044b53115d5ff26b70104f50f0c95bfaabbbfa2b33fb7b",
  "f5fc4d5ffffff7fe6f71fff911f91915fb091g12/5fc5d71fb1913f80911f80911f80911ff893ffffff9fa",
  "8999fcfb13f95d13fa2b31f80f11f8891aaafbbaaafbbffffff9b9f998acff9eeefff8aff999b9f99cabf9",
  "9ffffff9b9ff9cecfdf9aaf99ab8f998b8f998a8f9f8a8f9b8a9f9f8aaf99cecffdbb9fd9aaafbb8b8ff9c",
  "fcfddg144/2a26a7a226a72226af1f04a50f44f56444e513f5b511f5b5f034a5ffffff119fbf4445e71f24",
  "a52104a5898cfd0004af000ca70014ad88acada266a73115f5666fe7010ff50f0ca56e67e7a223a36667ef",
  "1205810241f16645c502f18f3333b3423181g12/4645c71221812301810381812223a30f09830211898aa9",
  "898241a13315d16667e70301f10f0f812aa2a7a2a2a722a6af108487ffffff64c4c702f087119197f0b087",
  "ffffff119f9744c5c798a88fa9888f89888f44c4c788888f11919f88af8f91d1b775d5d766e6e733b3f7ff",
  "ffffff2fa3ffffff2f2fafff0f810fffff6f4fc50fff819f9f996f3fa3ffffff1f9f91ff4fc7ffffff6f4f",
  "cf0f8f810fff81ffffff2f3fabffffff8f4fa13f1fd12f2fa30f0ff14f4fc57ff7f7e6f6e766f6efffffff",
  "46f4ff66f4c557f5d557f5d5f6f4f5ffffff57ffd546f5c756f4c567f4cfcffccd46f4c566fee746f4cdce",
  "fccdd7f5f5ffffff66f6e747f4f54ffcc5ffffffa323a32327af1105810141f16545c513ff9111f191g12/",
  "119f9f4545c7f121812101f1119191010181ffffff01118989a989c545e5ffffffababab0101f10f0981ff",
  "ffffa2a2a366e6ef1195914fc4f5eccccd02f0811191f140b081ffffff119f9144cfc711b1f1218081ffff",
  "ff0080810088f300908ff8a88980cfa13195d122afa30180f10f88816e66e7e666e76666ef544fcf4444f5",
  "eccccd46f4c55555d54474f5g12/4445f75464c5edcccdf5c4c5ffffff444fc74454cdddfddde666e7fddd",
  "dd6666e745f4f5ffffffaaaaabaaaaabaaaeafb88c89a8c8f9eccccdaaf889b99999e8b889ffffffb99f99",
  "g12/a98889a98f89a88889a8888becdccda8a889b9d9b9b99dd9aaaaaba988f9efcccdfa36abfabeabf236",
  "aff014a9fffffff454edf6f4edfffffff135b9g13/455eff034a9f336abf194a9f236fbf0fcabf014a9f8b",
  "fa9f05fa9f115f9fbbfbbf336fbff1cf97ff7f7f7f7f7ffffff55f5d555f5f5ffffff57ffd555f5d555f5d",
  "5ffffff55ffd5ffffff55f5df75f5d555f5d555f5d555fdd755f5ddffffffd5f5f5fdfdddffffff55f5f55",
  "ffddfaaaaabe666ef2226ff10f4890040f9eccccd02f089111199403089ffffff119ff944f5cf10f089210",
  "089018f89ffffff0f0f8b00108988a8898040a93115d96666ef0100f90f08892b22a3g12/1104a10140f16",
  "544e503f0a11f11b14130a1ffffff119fb14545e73322f3ffffff0180f101f0a1333bb30110a9ffffff814",
  "0a13115f12322a30100f14f4ce5g151/a22f3fa26aff82481f860f1fe66e7faf0f1fdfdddf83081fffffff",
  "9bf91fc65c7f93191f92081f9a081f82081fa2af3f830f9f9b999f971b1f935d1faf2a3f920f1ff28812a2",
  "aa3a22aa3222eff32fea32f6af3666ee733fbb3333bb3623aa3ffffff33bfb3666fe732faa3f32aa323aaa",
  "3222aa3333bb3ffffffaaaaaba26aa3333ff3222aa3232af3ff2aa3"]

/-- Packed bitset 2 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask2 : Nat := sunMask% [
  "fa22a3f222a7f626bff40491f240f1f4f4e5f3f191f31191f2f2a3fffffff19f9ffffffff02081f98889f9",
  "888ff00081f11f93f110cff8a889f040f1ff9dddfaaaabf100f1ff09812f22f3a222f3222fef54f4c5f060",
  "f17555d502f0c11111d14230e1ffffff33bfffffffff1424c12f00c10180c10010c10f08c30210c998e8cf",
  "8040e13155dfeafaeb0100f54ffcc52a62a3bf22e3f226ff3226a32262f36f66f722f2a33f33b36232a3ff",
  "ffff77fff7666fe73222a3f322a323f2a3f222a3323ab32233abbbbfbba262a3ffffff2222f33322f32f2f",
  "a3ba62b3b222a3a226af9f04838045f3e644c7f2f093b111f3c03f8ffffffff19fd7c445c7902183b9999b",
  "c5efc7a00083800983c454efc8a88bffffffb155dfa222a3e322f39f19932aa2f3baa6f32aa6ffffffff08",
  "c0f16ef4ff4ef4f5ff91f348b4f1ffffff19bff14cc5f718aff12b84f199c8f94fc4f52888f7ffffffd9bb",
  "f988c0f13995f12af2f34f8ff10f89f1fffffff773b33337bf999d9f1151f37555d713f193f11193513197",
  "ffffff55dfd75557d713319331119311f193115193511997111f9b99b99b9151b33115d333f7b33333f33f",
  "3bb32f26f7a222a3ffffff1204810241f16644d503f0811311916232a3ffffff539f914645f7ffffff6744",
  "c503808f0214818a888bfaf889aaaeab8f40a13f35df2222a303f0f10f1891g144/2e2fa3aaafab2a2faff",
  "8ffa9084ff1eccfed0affe1fd5ff5483fa1ffffff599ff14cfff719fff13b2fa3098fa3081fb10f0faffd5",
  "ffdf8afa988cfafffffff2a2fa3090ff1cf9fad2e62a3a622a32666af3627a70641f56444c506f4819db99",
  "94476c7ffffff15bf956445d7153191ffffff27a2e30400810438f3041089ddf99fa440a1bd9dd9262fa30",
  "500f18f8a89fa26b7a226f77666ff100f954444ff6f46d513f5f5111595f03595ffffff33bfb74745f7f0f",
  "4952504954fa6950004f5000c9700149d8aac9d8044f53115d5ff27b74104f50f0cb5ffaabbffa2b33fbfb",
  "f5fc4d5ffffff7fe6f71fff911f91d15fb191g12/7fc5d71fb1d13f80915f90913fc0911ff993ffffff9fa",
  "a999fcff13f95d13fa6b31f80f31f8cd1aaafbbaaafbbffffff9b9f999acff9eeefff8bff9bbb9f99cabfb",
  "9ffffff9b9ff9cfcfdf9eff99ef9f998b8f9b8a9f9f8e8f9baa9f9f8aaf99cecffdbbbfd9aaffbf8b8ff9c",
  "fcfddg144/2a26a7a226e7222faf1f24a50f44f5f444e513f5b511f7b5f134a5ffffff139fbf4445e71f24",
  "a52104a5898cfd1304af004ca70014af88acada267a73115f5666fe7010ff50f0ca56e67e7a233a36667ef",
  "3215c10241f17645e512f58f3333f3423181g12/4645cf1223836301834f81832223a30f09934611898af9",
  "c9a241a33355d16f67e71301f10f2f812aa2a7a2a2a722ffaf109687ffffff64c4c702f087119197f0b087",
  "ffffff119f9744c5e7f8aa8fbb88cf89898f44d4c788889f15919f88bf8f91f1b7f7d5d776e6e737b3f7ff",
  "ffffff2fa3ffffff2f2fafff0f812fffff6f4fc51fff819fff996fffa7ffffff1f9f91ff4fc7ffffff6f4f",
  "cf0f8f910fff81ffffff3f3fabffffff9f4fa13f1fd12f2ff30f0ff14f4fc57ff7f7e6f6f776f6efffffff",
  "46f4ff66f4e557f5d557f7d5f6f4f5ffffff57ffd546f5c756f4d567f4cfdffccd6ff4c566ffe746f4cdce",
  "fccfd7f5f5ffffff66f6e747f4f54ffcc5ffffffa323a3233faf1105810341f16f45c513ff9111f191g12/",
  "119f9f5547c7f121813111f111f191011191ffffff013389cba989c545e5fffffffbfbaf2121f10f2981ff",
  "ffffa2a2a366e6ef1195914fc4f7eccccd02f08111f1f140b081ffffff119f9144efc713b1f1218081ffff",
  "ff0080812188f300908ff8ac8b80dfa13195d123afa30180f14f88a16e76e7e666f766ffef544fcf4646f5",
  "eccccd46f4c55555d544f5f5g12/4445f75464c5edccddf7c4c7ffffff444fc74456cdddfddde676e7fddd",
  "dd6666e74ff4f5ffffffaaaaabaaeaafaaaeeff98c89a8c8f9ecfccdbaf889b9d999e8b8abffffffbf9f99",
  "g12/a98989b99f89a8898da8888befdccfa8acc9b9d9b9b9fdf9faaaaba988f9efcccffa36abffbfabf236",
  "aff415e9fffffff454edf6f6edfffffff135fdg13/455eff034a9f336abf5f4a9f2f6fbf0fcabf014a9faf",
  "fa9f05fa9f117f9fbbfbbf336fbff1cf97ff7f7f7fff7ffffff55f5f555f5f5ffffff57fff5f7f5d775f5d",
  "5ffffff55ffd5fffffff5f5df75f5d755f5d555f5d555fdd7f5f5fdffffffd5f5f5fdfdddffffff55f7f75",
  "ffddfaaaaabe667ef2226ff15f4890040f9fccccf06f08b1115994030a9ffffff119ff944f5cf10f08d231",
  "089018f89ffffff0f4f8b0010898aad898250a93115d96666ef0106f90f28892b22b7g12/1104e11140f16",
  "544e507f0a11f11b141f0a1ffffff119fb16565e73332f3ffffff0190f121f0e133fbb34114a9ffffff814",
  "4a33115f16332a30100f14f4ce5g151/b22f3fa26aff82481f861f1ff66e7faf0f1fdfdddf83081fffffff",
  "9bf91fc65cff93191f92081ffa285f82281fa2af3f830f9f9bd99f971f1f935d1faf2a3f920f1ff28812a2",
  "aa3a22fa3262ffff2fea32f6af3666ee733fbb7333bb3f23aa3ffffff33bfb3666fe737faa3f72ae323aaa",
  "3222aa3333fb3ffffffbaeabba26aa3333ff3222ba3232af3ff2ea3"]

/-- Packed bitset 3 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask3 : Nat := sunMask% [
  "fffffffbfff7g19/dfff5fffff5fb5fbg14/ddg19/bdffffffff5g10/ddffff9fffdfffffdffdg11/dffff",
  "f5fbg14/77g11/7ff7f7fff7fffff7f7g17/7g11/77ff7fffff7g17/7g13/7fff7f7g30/7ff3f3g26/b3ff",
  "7fbfff7fb3fffffff7fffff7fff7f7fff7ffffb3fffffbff7ff3fffff3fffffffbfffbg26/7fbffffffbfb",
  "fffbfbffbg26/bg17/9g20/bbg11/bfffffffdfffff9fffbfffffff9g11/bg15/bfbfff7fbg12/dff1g35/",
  "bfdfff7fdfff5fffff3ffdffdfffffffbfff7fffffff9fff9fdfff5f9dg11/dffdg13/7fffbg17/3f5fff7",
  "fffff3g19/5fffffdfff7f7fffffffff3fffff3fffff3fffffffbfffbfbfffbfdfff7g317/3g10/bffffff",
  "fffdff9fffffdfffff1ff7fffff7ff9ffffffffdg17/7fb3fffff7ff7ffbg17/9g28/bffffffbf77fffff7",
  "g14/5f7fff5fffffdg11/7fffffff7g12/7g14/3ffdffff7fff7fffffbfffffff7g18/dfffffdg10/77ff7",
  "g14/5ffffffff5fffff5fffffffdfff5g13/7fff7f5fff5fffff5fffff5ff5g22/5fff5ffdg10/ddfffff7",
  "g43/b9g10/bg29/b9g11/bg17/9g56/dffdg10/bfffdg16/bfffdg17/dg25/bfffdfffffffbg11/bfffdff",
  "dg152/7g23/7fffff7fffff7g11/7g29/7g17/7g17/7g34/b3g17/3fffffdffffbg11/bbg23/7fffff7fff",
  "ffbfffff3fffff7fffff9fffff9fffff7g17/dg11/7g25/7fff7ffffb7fddfbffffff7fffffff5ffbff5g1",
  "8/dfffffdff7ffffffffdfbffffffff7fff7f7g24/7ff3ffffffff7fbg18/7fffffdffffbfffffb7ffffff",
  "ffdfb9fffff7ffffffff7fffffdff1fffff7g10/bg12/5ffdg11/dffdg47/dg19/7fffdf7fffff7g15/dff",
  "fffff7g21/dg17/dg20/7g14/dg32/dg11/7fffff7ffdfffffdff5g20/dfffffdg181/7g15/5fdffffffff",
  "f7f5g23/5fffffdfff5g25/dfffdfdfffdf7fff7g17/dg152/7g28/dfffdg38/7fffff7fbbfffffbffffff",
  "f7g11/bfff9fdfffff3g11/bffffffdffffffff7g23/7g11/5f7fffffffff5fffffff5fffdfffffff5ffff",
  "fffff7fffff7fffffff7fff7fffffdg25/dg198/dfbfffffbfffffffffdfbg21/dg17/dg35/5g160/b7g26",
  "/bffffffff7g14/bg17/bffffffff7ffffbfffbfffffbfbfffbfffffffbg18/7g16/7g15/3g23/3fffffff",
  "7fffbg17/7g60/"]

/-- Packed bitset 4 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask4 : Nat := sunMask% [
  "fffffffbg27/dfffffffbg48/dg11/dg14/dffdg11/dfffffdg199/bg29/bg59/bffffffbfbfffffbffbg2",
  "6/bg17/bg41/dg17/9g11/bg17/bfffffbg12/dffdg37/dfffffdg12/dg10/bg17/dfffdg14/dg38/bfdg3",
  "5/dg27/bfffffffbg333/bg20/dff9fffffdg59/bg46/bg30/dg62/dg14/bg26/dfffffdg199/bg29/bdg8",
  "6/dffdg31/bg21/dg37/bg11/bffffffdg344/bg41/bg11/9g79/dg20/bffdg18/dfffffdg13/bg42/bg10",
  "/bg35/bg11/bbg68/dg182/dg53/dffffffffdg26/dg211/dg23/dg35/dfffdg211/dfffdg85/bg18/dg13",
  "6/dg218/bg21/dg17/dg196/bg51/bg31/bfffbfffffbg13/bg87/bg78/"]

/-- Packed bitset 5 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask5 : Nat := sunMask% [
  "fffffffbg35/b5fbg45/5g10/ddffffdg12/dg17/7fbg156/7g28/b7ff7fbfff7ff7fffffff7fffff7fff7",
  "g10/b7ffffffff7ff7g44/7fbg152/bfff7g14/dff7g35/bfdfff7fdfffffffff3ffdg10/bg11/dfff9fdf",
  "ffdg31/7fffbg17/7f5fff7fffff3g19/7fffffdfff7f7fffffffffbg11/bg19/dg321/7g20/dg14/1ff7f",
  "ffff7ff9g26/7fb3ffffffff7ffbg17/bg28/bg30/7f7fff5fffffdg11/7g53/bg32/dg10/7g59/7g47/dg",
  "68/bbg40/b9g11/bg17/9g56/dg13/bfffdg16/bg21/dg29/dfffffffbg18/dg152/7g23/7g11/7g11/7g2",
  "9/7g70/b3g28/bg11/bbg41/3g11/9g76/bffddfbg14/7fffff5g18/dfffffdg11/dfbg14/7g24/7ff3g10",
  "/bg18/7fffffdffffbfffffb7g10/bbg14/7fffffdffffffff7g23/dg85/7g57/dg38/7g65/7ffdfffffff",
  "f7g20/dfffffdg209/7f7g29/dg29/dfffdfdfffdg209/dg77/9g26/dffffffff7g23/7g11/5f7ffffffff",
  "f7fffffff7g11/5fffffffff7g250/bfffffbg11/bg21/dg17/dg35/5g188/bg23/bg17/bg17/bfffffbff",
  "fffbg91/7fffbg17/7g60/"]

/-- Packed bitset 6 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask6 : Nat := sunMask% [
  "fffffffbg35/b7g47/5g11/dffffbg12/dg17/7fbg153/7ff7g32/7g16/7fffff7fffffffff7ffffb7ffff",
  "ffff7ff7fffff7fffffffbg30/7fbffffffbfbffffffffbg26/bg17/bg20/bbg19/dfffffbfffbfffffff9",
  "g29/bg18/dffdg37/dfffffdfffdfffffbffdg10/bg11/9fff9fdfffdg55/7fff7g25/7fffffdfffff7fff",
  "ffffff3g11/3g13/bfffbfdfff7g317/3g10/bfffffffffdffdfffffdffffffff7fffff7g29/7fb3ffffff",
  "ff7ffbg17/bg28/bfffffffff7fffff7g14/5f7fff7g17/7g43/7fffffffffbg32/dg229/b9g11/bg17/9g",
  "56/dffdg31/bg21/dg25/bfffdfffffffbg18/dg301/b7g23/dg16/bbg23/7g17/3fffff7fffff9g11/7g5",
  "9/7fffffffdfffffffff7fffffff7ffbff5g18/dfffffdff7g10/bg14/7g24/7ff3g10/bg18/7g17/7g10/",
  "bbfffff7ffffffff7g14/7g23/5g85/7fffff7g29/7g21/dg341/5g13/7g23/7g35/dfffdfdfffdf7fff7g",
  "203/dg38/7fffff7fbbg13/7g11/bfff9fdfffff3g18/dffffffff7g23/7g13/7g17/7g11/5fffffffff7g",
  "17/7g238/bg11/bg21/dg53/5g160/bg51/bg17/bg13/bfffbfffffbfbfffbfffffffbg51/7g35/bg17/7g",
  "60/"]

/-- Packed bitset 7 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask7 : Nat := sunMask% [
  "fffffffbg35/bg255/bfbg26/bbg10/bbg28/bbfffffbfffffbfffffbg40/bffffffbfbfffffbg29/bg17/",
  "bg21/bg11/bg25/bg27/bfbfffffbg51/bg17/bg13/bg135/bfffffbg341/bg35/bg11/bg28/bbg11/bg46",
  "/bffffffbg83/bg17/bg220/bbg10/bg29/bbg11/bg88/bg20/bg59/bg11/bg308/bg29/bg11/bbg41/bg1",
  "1/bg76/bg23/bg41/bg42/bg10/bg35/bg11/bbg23/bg16/bg846/bg671/bg23/bg17/bg13/bfffbg19/bg",
  "166/"]

/-- Packed bitset 8 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask8 : Nat := sunMask% [
  "fb3ffbfbffbffffffffd9fffff7ffffdfffdfbfffffb7fb9g13/9ffbg14/99fb9ffffffff5g10/99ffff9b",
  "fbff9fff9ffdffdfffffbff5fffff3fbg145/7ffff7fffff3fbffff7f7g14/773ffb37f3fb7ff7ff7fffff",
  "ff7fff7777ff7fffffff3bfb3fffffff77ff7ffffbbffbfbbfbffbbf3ffb3fffffff3bff37f7fff7f3fbff",
  "ff7g10/77ffdfffffdfdfffff7ffffff7f7ff5ff7g17/7df55g10/ddfffffff7ff57f7ffffffffddffdffd",
  "g10/7ffffff7f7ff7fffdf5dff7bf7fbfbbff77fb7g10/ddffffffff5ff7f5ff9g15/dbfff15dd7f7fffff",
  "ffb9df1dfddf95fd7f7fbg10/d9fff9fbfff3fddff5fff7ff5fdff57f9dfffffffff7fff37bffbfdfffff7",
  "7fff7fdfff753ffb3f3ffb37fffb7ffffffd5ffff5dfff7fffffff5ffb35fffbbfffffffbffbg14/9ffb3f",
  "1g10/7fffff7fffbffffffff3bfffffffff735fffffffff7f5ff57ffff5735ff17f3ff3fffffff3fff17f7",
  "ff7fffffff75ff57ffffff7fff7fbfffbfbfff9fbbffbfffff1fffffffbbff7fffff57f1g147/7fbff7fff",
  "ffffbbfbfffffffdfdfffffffff5bfff1fd7ff55f3fb9ffffffdffff57ffff7ffffffff3fb35fdfb35f7ff",
  "fffffbffddffdffffbbddffbffffffffbbff35d5ff5dfdfbffff3f3ffbfbfff77bff77ffff75ffffff5f5f",
  "7f7f5dfbfb9fff7f7ffffffd7fff5ff55g17/3f3df57fffffbfbfff9b9dff9bffff9b9ff9ff9f7bffbd757",
  "f7df9bbffffffff3bff77f77ff531fff7755ffff57f5g30/57fff7fffffff51db5fff7b55f57fffbffbfff",
  "ddffdffffdd1f5f7ff5ff5ffffff7755ff5f5fbfffbffbffffff7fbg21/5fffb1ff9ff15fbg15/7fdff7g1",
  "0/bf5fdfb1g11/bffffffdfbfb9dffff1ff9ff1g12/5f9ffffbfffbg18/dg11/dbffbbffbfb9ffbfbg13/d",
  "g13/bfb9dffffbdfffffffffbbfffffffbbfb9dffffdfbfffdfbffffdfffffdg149/7bbfffffbfff7bbfff",
  "7fbfff5fd5ffffd5ffd3f7ff57ffffffbdffffffffd3ffff57dg10/b9dffdfddff77d7fffffffffbbdfffb",
  "bg10/b9ffff7fffff7dfffffddg147/bfff7f3bfb7fbffbff39g11/dffff3ffb7fbffbfffbff7fffffff7f",
  "ff7f7dg17/dfbff7dff7fbffbfff9fbffffffff3ffb7f7dff7g11/7ffffffff3ff7ffffff7f3fffff3fff7",
  "fffff7f7ff75ffffbdfffff7ffff7g11/3ff7ff7ffffffff5fff5fdff3g17/bffffffdffff3ffbffbfffff",
  "f7f5ff75fdg10/7ffff7ff7g17/5ff77f7fddffffdfff5fdffffffd7fffd57f5g11/dffdffffd7g16/dfff",
  "dfff7f5fdfffffff7f7ffd7f5fd5g16/37f3fff7fbfff5f7fff7f7ff75ffff95ffff1g18/5f7ff7fffffff",
  "f3ff55fffff5f7ff7ffffffffbffbdffff9dffffdg14/7ff75f3g10/bbfbb7ff7ff7bbfff7ff7f7ffffff7",
  "bf3b3g19/bffb37g16/7fffffffff7fffffbfbfbbfffffffbbfbffb3fbbffffffff77ff7f77ffbbfff77g1",
  "5/57ffff77ff7fdfffdf7f7f7fdfffdg20/77f7g15/7f7g13/dfffffdfffdf7f7f7fffffdf7fff7g13/bbb",
  "fbfffffffbbffff99fffffdffffdfdfdfbfbb9f9ffbffff9bbg10/b9g13/9f9b9ffffb9ffdffffbfbbbffd",
  "dfff9bdf9f9f9b9fbfffbfbbbfbfdddfdffddfffffffbffffffffbfbfff1g18/7g28/5dg17/5b9g10/bbff",
  "9dffffffb9ffffb9ff1ffbffbffbff77ffff1dff7ffff7fffff7fffffffdfffff7f7f7ffffff57fff5f7ff",
  "f77ff5f5ffffffddfff5g13/5fdf75ff5f557f7g20/d5fff5fdg10/77ffff5ffdffffbffbffffff7b37fff",
  "5g11/dddff57f3bfffbffb5f75fdffffffd1fff955fdfffffffffb99b95fdfb9g10/bfffffffdbbdb9d3ff",
  "b9ff1ff9f7ffff7d57ff5f39bg19/df1fffdf77ffff57ffdffbbfdfffbfdff3bfffffffdfffbfff77g14/d",
  "fd3fffff7fffffbbfff9fbg15/1ffffff7ffdfdfffdf5g167/bg18/bfbg11/bg10/bbg14/bfbbfffbbg15/",
  "bffbffbfbbfffbfbfffffbfffbg10/bbff7ffbf3ffffff7ffffff7ffff7fffff7ffff777fbf77ffff3g13/",
  "7fff3g13/7fff77ffbf3g35/3fffff3f7fff7ffffff"]

/-- Packed bitset 9 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask9 : Nat := sunMask% [
  "fb3ffbfbffbffffffffd9fffff7ffffdfffdfbfffffb7fb9g13/9ffbg14/99fb9ffffffff5g10/99ffff9b",
  "fbff9fff9ffdffdfffffbff5fffff3fbg145/7ffff7fffff3fbffff7f7g14/773ffb37f3fb7ff7ff7fffff",
  "ff7fff7777ff7fffffff3bfb3fffffff77ff7ffffbbffbfbbfbffbbf3ffb3fffffff3bff37f7fff7f3fbff",
  "ff7g10/77ffdfffffdfdfffff7ffffff7f7ff5ff7g17/7df55g10/ddfffffff7ff57f7ffffffffddffdffd",
  "g10/7ffffff7f7ff7fffdf5dff7bf7fbfbbff77fb7g10/ddffffffff5ff7f5ff9g15/dbfff15dd7f7fffff",
  "ffb9df1dfddf95fd7f7fbg10/d9fff9fbfff3fddff5fff7ff5fdff57f9dfffffffff7fff37bffbfdfffff7",
  "7fff7fdfff753ffb3f3ffb37fffb7ffffffd5ffff5dfff7fffffff5ffb35fffbbfffffffbffbg14/9ffb3f",
  "1g10/7fffff7fffbffffffff3bfffffffff735fffffffff7f5ff57ffff5735ff17f3ff3fffffff3fff17f7",
  "ff7fffffff75ff57ffffff7fff7fbfffbfbfff9fbbffbfffff1fffffffbbff7fffff57f1g147/7fbff7fff",
  "ffffbbfbfffffffdfdfffffffff5bfff1fd7ff55f3fb9ffffffdffff57ffff7ffffffff3fb35fdfb35f7ff",
  "fffffbffddffdffffbbddffbffffffffbbff35d5ff5dfdfbffff3f3ffbfbfff77bff77ffff75ffffff5f5f",
  "7f7f5dfbfb9fff7f7ffffffd7fff5ff55g17/3f3df57fffffbfbfff9b9dff9bffff9b9ff9ff9f7bffbd757",
  "f7df9bbffffffff3bff77f77ff531fff7755ffff57f5g30/57fff7fffffff51db5fff7b55f57fffbffbfff",
  "ddffdffffdd1f5f7ff5ff5ffffff7755ff5f5fbfffbffbffffff7fbg21/5fffb1ff9ff15fbg15/7fdff7g1",
  "0/bf5fdfb1g11/bffffffdfbfb9dffff1ff9ff1g12/5f9ffffbfffbg18/dg11/dbffbbffbfb9ffbfbg13/d",
  "g13/bfb9dffffbdfffffffffbbfffffffbbfb9dffffdfbfffdfbffffdfffffdg149/7bbfffffbfff7bbfff",
  "7fbfff5fd5ffffd5ffd3f7ff57ffffffbdffffffffd3ffff57dg10/b9dffdfddff77d7fffffffffbbdfffb",
  "bg10/b9ffff7fffff7dfffffddg147/bfff7f3bfb7fbffbff39g11/dffff3ffb7fbffbfffbff7fffffff7f",
  "ff7f7dg17/dfbff7dff7fbffbfff9fbffffffff3ffb7f7dff7g11/7ffffffff3ff7ffffff7f3fffff3fff7",
  "fffff7f7ff75ffffbdfffff7ffff7g11/3ff7ff7ffffffff5fff5fdff3g17/bffffffdffff3ffbffbfffff",
  "f7f5ff75fdg10/7ffff7ff7g17/5ff77f7fddffffdfff5fdffffffd7fffd57f5g11/dffdffffd7g16/dfff",
  "dfff7f5fdfffffff7f7ffd7f5fd5g16/37f3fff7fbfff5f7fff7f7ff75ffff95ffff1g18/5f7ff7fffffff",
  "f3ff55fffff5f7ff7ffffffffbffbdffff9dffffdg14/7ff75f3g10/bbfbb7ff7ff7bbfff7ff7f7ffffff7",
  "bf3b3g19/bffb37g16/7fffffffff7fffffbfbfbbfffffffbbfbffb3fbbffffffff77ff7f77ffbbfff77g1",
  "5/57ffff77ff7fdfffdf7f7f7fdfffdg20/77f7g15/7f7g13/dfffffdfffdf7f7f7fffffdf7fff7g13/bbb",
  "fbfffffffbbffff99fffffdffffdfdfdfbfbb9f9ffbffff9bbg10/b9g13/9f9b9ffffb9ffdffffbfbbbffd",
  "dfff9bdf9f9f9b9fbfffbfbbbfbfdddfdffddfffffffbffffffffbfbfff1g18/7g28/5dg17/5b9g10/bbff",
  "9dffffffb9ffffb9ff1ffbffbffbff77ffff1dff7ffff7fffff7fffffffdffff77f7f7ffffff57fff5f7ff",
  "f77ff5f5ffffffddfff5g13/5fdf75ff5f557f7g20/d5fff5fdg10/77ffff5ffdffffbffbffffff7b37ff7",
  "5g11/dddff57f3bfffbffb5f75fdffffffd1fff955fdfffffffffb99b95fdfb9g10/bfffffffdbbdb9d3ff",
  "b9ff1ff9f7ffff7d57ff5f39bg19/df1fffdf77ffff57ffdffbbfdfffbfdff3bfffffffdfffbfff77g14/d",
  "fd3fffff7fffffbbfff9fbg15/1ffffff7ffdfdfffdf5g167/bg18/bfbg11/bg10/bbg14/bfbbfffbbg15/",
  "bffbffbfbbfffbfbfffffbfffbg10/bbff7ffbf3ffffff7ffffff7ffff7fffff7ffff777fbf77ffff3g13/",
  "7fff3g13/7fff77ffbf3g35/3fffff3f7fff7ffffff"]

/-- Packed bitset 10 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask10 : Nat := sunMask% [
  "fb7ffffbg23/dfffffbfffffb7fbg14/dffbg14/9ffbfffffffff5g10/ddffffdfffffdffffffdg17/7fbg",
  "156/3g25/bffb3ff7fbfff7ff7fffffff7fff7f77ff7fffffff3ffb3ffffffff7ff7fffffbffffbbfffffb",
  "f7fff7g20/7fbg70/dg35/dfffffdg29/dfffffffffbfff7fff7g10/ddg13/7ffdg20/3fdfff7fffffffbf",
  "ff3ffdg10/bg11/dfff9g26/ddfffffffff7fff3g19/dfff7fbffb3g10/bffffffff5fffffdfff7fffffff",
  "5ffb3g31/dfff7f1g315/7g10/bfffffffffdg14/1ff7ff5ff7ff9g11/7g14/7fb3ffffffff7g20/bg26/d",
  "fbg11/bffff7bfffffffffdffffffdf5fffff5fffffffff7f7fffffff7fffffff5g17/7g17/9bbfff9ffff",
  "fdffffdffdg14/dg29/55ffff77f5g31/7fff7fffffff5fff5fff7ffff5g22/5f5f7ffdff5g14/7g43/b9f",
  "ffffbg34/bg30/9fffffdfffff9g19/bfffbg34/bbfffffdffffbg30/9g29/9fffffffbg199/7fffbg23/3",
  "g17/bg23/bg17/bg171/7g34/b7ffffbffffff7fffffff7g24/dfffffdff7ffffffffdfbffffffff7fff7f",
  "7g24/7g32/7g17/7g11/3g14/7fffffdg20/bg11/7fffffbg79/7fffffffdg41/dfff7f5g40/7g11/7ffff",
  "f7g14/9g20/7g11/7ffdffffffff7g14/bfffff9fffffdg170/7g23/7ff7g11/7fffffdg20/7ff7g15/7g1",
  "5/dfffffdfffdf7f7f7fffffdg19/bfbfffffffffbg17/dfdfdfbffb9fffffffff9bbg10/b9g13/9ffb9g1",
  "3/bfbfbg13/dfdfdfbg18/ddg89/7g25/9fffffdfffffbg15/dfffffff7g21/7f7g11/5f7fff7fff5f5fff",
  "ffffdfff5g13/7fff7g35/7g21/dg71/dg13/dffdg24/dfdfffffdffdffdg64/bfffffbg11/bg39/dg17/d",
  "g17/dg188/bg23/bg17/bg29/bg11/bg21/bfbg41/3g13/7fff3g13/7g64/"]

/-- Packed bitset 11 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask11 : Nat := sunMask% [
  "fbfffffbg29/bfffffbg17/9g17/bg12/dg10/ddffffdfffff9ffffffdg176/bfbg23/3ffbg20/7g17/3ff",
  "bg18/bfffffffbffbffbffbffffffff3fffbg10/bffff7g11/7ffffffffdg14/7fffffff7g17/7fffdg35/",
  "dffdg22/7ffffffdffdfffffffffbg18/dg17/dg15/dbffffdddg21/dfdg15/d9fffdfbfff7fffff7g180/",
  "77g10/7f5ff7fffffff35ff9fffffbfffffff3fff1g13/77g10/7fffffbfffbfffffdfbg17/bfff7g172/b",
  "fffffffdg22/ddfffbbg28/bfffffffdg21/bg18/bffffffdfffbffffffbg13/7ffffffdffffffffdf7f7f",
  "ffffff9g17/5ffddg29/bfbfffdffffffbffff9bdfffff9f7fffbfffffffffbg28/5fffff5ffdg30/dg13/",
  "7fbfffffffdf5g11/dfffdffffdg11/5g16/bg41/bfffdffbg20/dg13/bg25/dffffdfffffdg18/dg10/bg",
  "18/dg15/bffffff9ffffbg13/dg15/bfffffffdg10/bg10/bdfffffdg18/dg150/bg10/7bg10/7ff7fffff",
  "ffff3f7fff7g17/3g17/bg10/77g29/bfffff7g161/bfff7fbfffffbfffff3g12/dg10/bg17/7fff7ffdg3",
  "5/dg14/7fffff7g48/7f7ff7ffffffdg22/bg59/bg12/dg42/7ffffdg18/7g28/7g36/7g10/dg16/bg35/9",
  "g18/dg23/dg17/dffffdfffffdg34/bbffffff7bffff7ff7f7fffffffbf3bg20/bffb3g33/bfbg13/bffb7",
  "fbfffffffff7fffffffffbbffff7g15/7ffffff7g12/7fffffffdg55/dfffffdfffdfff7fffffffdg19/bf",
  "bfbfffffffbfffffbffffffdg10/bfbbff9fffffffbfbg10/bbg26/dffffbfffbfffffffdfffff9f9bffff",
  "ffffbfbfbfffffffffdfffffffbg63/dg31/bfffdffffffbdffffbg12/bfffffffffdff7g26/7fffffffff",
  "7fffff7g17/dg17/7g10/57g29/dg16/dffdg14/7bf7fff7g19/3fffffffbg13/3g17/bfbbg26/bffbffbf",
  "fbffffffbf7g13/bbg41/bfdfffffdffbbg11/bg34/bffffdg17/dg15/dg202/bg10/bbg46/bg12/bfffbg",
  "11/bfffffbf3g29/7f7fbfffffff3g31/7g45/bfffff3g12/"]

/-- Packed bitset 12 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask12 : Nat := sunMask% [
  "fb3ffffbg29/bfffffb7fbg14/9ffbg14/9bfbfffffffff5g10/ddffff9bfbffdffffffdg17/3fbg156/7g",
  "23/7f3ffbfffbfbg14/7fff7g13/3bfb7fffffff77ff7ffffbfffbfbffbffbg27/3fbg70/dg35/dg35/dff",
  "fffffffbbff7fff7g10/ddg11/7ffff9g16/bfffffddg10/bbffdffffffffd7f7fbg11/9fffdfffff7g20/",
  "9dg18/bg18/7f3ffbff3fff3ffffbg14/dg11/dffbg32/dfff7g22/bg291/bff7g10/bg27/7ff5ffbffbg1",
  "1/7g14/7fb7ffffffff7g14/dffffbg29/bg27/5ffffffdfdf7f7g25/5ffddg36/bbfff9bffffdfdff9ff9",
  "g14/9g29/5fffff5ffdg47/7ffffffff5g11/dg10/dfff7fffff5g14/7ffffffffbg34/bffffffbg34/bg2",
  "9/bdg31/bfffbg31/bffbfffffb9ffffbg29/bdg25/bffbdfffffdfffffdg195/7fff7f7g21/7g29/7f7g1",
  "95/bfff7f7fff7g20/dffff3ffbffbffbfffbg17/dg22/7dff7fbffbfff9fbg12/7g26/3g29/7ff7g29/3g",
  "41/bg17/bg51/5fff7f7fffffffdfffffdfffffff7fffffffdg41/dfffff5fdg314/77g22/7g20/dg55/df",
  "ffffdfffdfff7fffffffdg19/bbbfffffffffbg21/dg15/bfbg10/bg14/9ffbfffffffffdffffbfffbg13/",
  "dfdfdfbg18/ddg102/bbg10/bdffffffffbffbg14/3dfffffff7g31/7fffff7fffffffffdfffffffdfff5g",
  "13/7fff7fffffff7f7g25/5fdg19/dg34/ddfffffbg13/dfffffffbfffbg13/bbfbdg16/bg10/dfffffffd",
  "fffff9g14/bfbg27/77ffff77g12/bfffffbg11/bg35/bg21/9g17/5g200/bg10/bbg16/bg21/bffbffbg1",
  "4/bg21/bf3g31/7fbfffffff3g17/bg13/7fff7g60/"]

/-- Packed bitset 13 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask13 : Nat := sunMask% [
  "fb7ffbfbg18/7ffffffffdfbfffffbffb9g13/dffbg14/9ffbdffffffffdg10/9dffffdffbff9fffdffdff",
  "dg14/7fbg156/3fbffff7f7g16/bffb3ff7fb7g13/7fff7g13/3ffbfffffffff7ffffffffbffffbbffffff",
  "fbffbbg20/7fbffff7g10/77ffffffffdfffffff7g11/5ff7g17/7fffdg11/dfffffff7ff5g12/dffdg13/",
  "7g17/5dg591/bffbfffffffdfdg10/bfff9fdfffddfffbbg11/dg16/bffffffbdg21/bbg26/dfbffff3fbf",
  "fffbffffffff7ffffffdffffffdfdfff7f5fffffffff7f7fffffff7fff5fffdg17/7f3dfdffffffbfbfff9",
  "fbffffbffff9f9fffff9g14/dg10/7fff7fffffff7ffffffd5ffffd7f7g45/dfffff7f7dg13/ddg19/7g14",
  "/dffffffffbffffff7g27/b3ffdff15g33/bg25/dffff9fffff9ffdff1g19/bfffbg18/dg12/bffbbffffb",
  "9ffffbg29/bdfffffbdg10/bg10/b9g175/bg35/bfffff7g17/3g17/bg23/bg17/bg171/7f7fff7g20/dff",
  "ffffff7g11/7fffffff7g60/dff7g30/7f7fffff7fff7fffff7f7ff7fffffbffffff7g16/3g14/7fff7fff",
  "f3g17/bg17/bg14/dg42/7ffdg18/7ffffdffdg11/dffffffff7g64/3ff7fffffffff5f7fff7f7ff7fffff",
  "f7ffff1g18/dg13/7ffd7fffffdg16/bdffff9fffffdg171/7g15/77fffff7ff7fffffffff7f7fdfffdg39",
  "/7f7g13/dfffffdfffdg11/dg19/bfbfffffffffbg12/dffffffdfffbfbbbfffffffff9fbg10/bbg13/9f9",
  "bffffffbffdffffbfbfbfffffffdfffff9f9bbfffffbg14/ddg22/7g68/bg15/dffffffb9ffffbg21/ddg2",
  "9/7g15/7fffffff5fffffffffdg17/5fdfffff7g53/dg16/77fff7g19/7g21/7fffffdfdg43/dfffffdffd",
  "ffdg42/dfffffffdfffffffbfdfffbfdffbbg46/bffffdfbg15/dg17/dg186/bfbg23/bg47/bfffbffffff",
  "fbg21/bf3g29/7fffbf7fffff3g17/bg13/7fffffffff3g35/bg18/"]

/-- Packed bitset 14 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask14 : Nat := sunMask% [
  "ff3ffff3bg16/7fffff5fffff3fffff33fbfffffbffffffff5dg16/9bfbffffffffd1fbffffffffddffff9",
  "fffffd5fffffdg17/3fbg150/7ff7ff7g23/7f3ffb7ff3fbfff7ff7fffffff7fffff77ffffffff7f3bfb7f",
  "fffffff3fb7fbffb7fffffffbg30/3fbffffbfbfffbfbffffbg10/dfffffdg13/bg21/dg12/bbg15/bbbff",
  "fdfffff9g29/dbffffffffbb7f7fff7g10/d5f5fffdfffff7f7ffbffbg17/bfddff7fdfff5fbbff1ffffff",
  "ffd7f7fbfff7fffffff9bff9fdddf5g20/bg11/7bb3ff7fbffffffff77df7f7fff7f7fbb3fffffffffbbff",
  "ffffff5fffff5fff7f77ffff13fb3g13/7g17/d7df7g20/3fbg291/bff7g10/bfffffffffdffdffdffdfff",
  "ff7ff7ffdff3ff9g26/7fb3ffffffff3fbbffffffffdffdffbffbg26/9fbfffffffff7fffff77fffffffff",
  "7fffdf7ddf5f7f7f7fffffffff7f7fffffff7fffdff55fff775g21/7fff7fffffbfff9ffffddg22/9g10/7",
  "77f7g14/55ffff57f5f7f7f7ffffffff77f5g21/5f5f5fff5ffffffff5ffff7fff7fffffffffdfdfdddfdf",
  "fdff5g14/7ffffffffbg34/bbfffffbg34/b9g10/bbg17/9fffffdfffff9g20/bffbg23/dfffffffbffbbf",
  "fbfb9ffbfb9g26/bfb9ffffffffbfbfffffbffffffffbbff9fffffdfbfff9g315/3b3g13/7ddfdffddfff3",
  "f7bffbbffbffbbbbg19/7f7f7fbbffbffffffffb3b3ffffffff9ff9fbfdf9f7ddf7f3fff1g14/bfbfffb3f",
  "7g25/7d5fff3f3b7fbffbfffb1b7fffffff7fffff7d5g22/dff7fbfbbfff99bffffffff7fdf7f7g24/3ff3",
  "g10/bg15/7ff7ffffbbffffbdfffff7g10/b9ff7ff7ffffffff7g13/b3g10/bbffffffff5ff5fffff9g33/",
  "7g17/dfdf7f7fffffffdfffffdfffffff7fffff7f5fffff7g21/7fffffffdfdfffdfffffdfdg314/77f7f7",
  "77g16/77f5fffffff7f7f7f7fffdg19/777f7fd77g27/dfffdfdfffdf77ff7fffffdg20/bbfffffffffbg1",
  "5/dfffdfdg14/b9bbg10/bg14/9ffbg14/bfbfbffddfffbbdfffdddfdfbg18/ddg35/dfdf7g12/35fdg20/",
  "75fff33fbbg13/3ffbbfffffffbfff9fdfffff1bff9g14/3dfffffff7g19/7f7f7fffffff7fff7f7fff7ff",
  "f5f5fffffff5fffdfffffff5f5fff7fff7fffffffdf7f7fffff7g17/5g21/dg41/bfbfffffffff9b9fffff",
  "ffbfffbfffdfffdfdfdfbbfb9g16/bffb99bdfffdfdffddfdff9ff9g15/dffff37f7g20/75fdff55fdffff",
  "f3ffffbffff5b1ffffffffdfb9fffdfffffff7g15/7f7ffffb7g20/9ff1g14/5dg154/bbfbg15/dfdfffff",
  "ffffbfbfffffdg16/b9fffdg10/bfb9ffffffffbbbffffbfbffbff9ffbdf9fffdfffffff9g15/dbffffbg2",
  "7/7g15/3fffbfffffffff7fffbf7g11/7fff7g60/"]

/-- Packed bitset 15 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask15 : Nat := sunMask% [
  "fffffffbbg34/b7fbg35/bfffffffff1g11/dffffbg12/dg17/7fbg153/7g35/7fbg14/7fffff7g14/bfff",
  "ffffff3g16/bg30/7fbg17/bg65/bg68/bbg17/dg40/dfffffdg18/dffffbg11/9bg41/7g22/7g35/dg12/",
  "7g353/bg13/bfffffffffdg17/7fffff3g29/7fbfffffffff3g17/bg31/bg32/7g29/7g35/7g42/dg10/77",
  "g17/5fffff7g59/7g29/dg17/7g85/bg63/bg89/bg16/bg332/bg41/bg89/bfffbg28/7g14/bfffbg16/7g",
  "24/dg13/bg14/7g24/3g13/bg29/bg17/bg15/7g25/bg536/7fffffdg29/dfffffdfffff7g30/bg47/bfbg",
  "11/bg17/bg14/bffffffdg16/bg18/dg83/7fbg14/3g11/bg11/1g65/7g17/5g11/dg17/dg228/7g13/bff",
  "fffbfffffffffdg77/5g239/bg11/bfffffbg64/7g112/"]

/-- Packed bitset 16 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask16 : Nat := sunMask% [
  "ff7ffffbg23/7fffff3fffff37fbfffffbffffffff5g18/bfbfffffffff1g10/ddffff9g12/dg17/7fbg15",
  "3/7g26/7f3ffbfff3fbg14/7ffffff7g11/bfb7ffffffff3ff7fbffb7fffffffbg30/7fbg34/dg35/dg35/",
  "dg45/bbg17/dffffffdfffff7ffffbffbg17/bfddff7ffffffffbff1ffffffffd7f7fbfff7fffffff9bffd",
  "fffdf5g32/7g22/7fff7f7ffbg11/bg14/5fff7ffffffff3fb3g13/7g21/7g20/7fbg291/bff7g10/bg18/",
  "dffffffff7ffdffbff9g26/7fb3ffffffff3ffbg11/dg34/bg26/7fffff7fdf5f7f7g21/7fffdff55g27/7",
  "fffffffffbfff9g28/dg29/55ffff57g19/dg29/5ffffffff5ffff7fff7g15/dffffdff5g14/7g43/bffff",
  "ffbg34/bbg11/bg50/bffbg31/bffbfffffbbffbfbg27/bfb9ffffffffbg16/bbffffffffdfffff9g331/7",
  "fffffffdfff7f7fffbfffbffffbbg29/bfffffffff3f3g11/9fbfdfdf7fdf7f3fff1g16/bg32/7dffff3ff",
  "bffbffbfffbg16/7dg23/dff7fbffbfffbfbffffffff7fff7f7g24/3g32/7g29/bff7ff7g35/bg11/7ffff",
  "fbg65/dfffffdg65/dg314/77f7f77g17/77f7g13/7fffdg19/7f7g33/dfffffdfffdf7fff7fffffdg20/b",
  "bfffffffffbg21/dg14/bffbg10/bg17/bg14/bfbfbffddg15/bg18/ddg35/dfdg14/bffdg26/3fbbg16/b",
  "bg11/dffffffffbff9g14/7dfffffff7g47/dfffffffdfffdg17/7fffffffff7fffffff7g17/5g21/dg41/",
  "bg13/dg29/dg16/bg10/dfffffffdffbffdg15/dg28/75ffff5dg12/bfffffbg11/bffffdg30/bg21/9g17",
  "/5dg173/dg19/dg17/dfffdg10/bfb9fffffffffbg10/bff9ffbdfdfffdfffffff9g15/dfffffbg27/7g15",
  "/3g13/7fffbf7g15/7g60/"]

/-- Packed bitset 17 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask17 : Nat := sunMask% [
  "ff7ffff3g23/7g11/37fbg14/7g18/bfbfffffffff9g11/dffffbffffff5g23/7fbg153/7g35/7fbg14/7f",
  "ffff77g11/bfbfffffffff3ffffbffbffffffffbg30/7fbg152/bbg17/dg40/ddffffdffffffbg11/dffff",
  "bg11/9bfffffdg35/7fbg20/7g20/bg14/5g12/3fbg14/7g18/7g317/bg13/bg27/7fffffbg29/7fbfffff",
  "ffff3g17/bg31/bg141/dg10/77g17/5fffff5g59/5ffff7g18/dg23/7g149/bg43/bfffbfbg27/bg11/bf",
  "ffffffbffffffffbbg373/bg56/bfffff7fffff3g20/bfffbg28/7dg10/bffbfffbg16/7dg28/bffffffff",
  "bg39/3g13/bg47/bfff7g11/7g25/bfffffffffdg526/7fffffdg29/dfffffdfffff7g30/bg10/bg36/bfb",
  "g11/bg17/bg14/bffffffdg16/bg18/dg53/bg29/3fbg14/bffbffffffffbg11/9bg311/3g29/5g13/bfff",
  "ffbg47/bg21/bg17/5g322/7g35/7g76/"]

/-- Packed bitset 18 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask18 : Nat := sunMask% [
  "fffffffbg23/dg11/b7fbg14/ddg19/bfffffffff1g10/ddffff9fffffdffffffdg17/3fbg156/7g28/b7f",
  "f3fbfff7ff7fffffff7fffff7fffffffff7ffffb7ffffffff7ff7g13/bg30/3fbg70/dg41/dg29/dffffff",
  "fffbbff7fff7g10/dg14/7ffbg20/bfdfff7fdfff5fffff3ffffffffd7f7fbg11/9bff9fdfdf5g20/bg12/",
  "bf7g19/7fff7ffffb3fffffffffbbg14/dfff7f7ffffffffb3g31/dfff7g314/bff7g10/bfffffffffdfff",
  "fffffdfffff7ff7fffff3ff9g26/7fb3ffffffff3ffbg17/bg26/dfbfffffffff7fffff77g15/7fdf5g15/",
  "7f7fffffff7ffffff75ffff75g31/bfff9fffffdg22/9g29/57ffff77f5fffff7g11/5g21/5f5fffff5fff",
  "fffff5g22/dfdfdffdff5g14/7g43/bbg40/b9g11/bg17/9fffffdfffff9g23/bg34/bbffffffffbfbg30/",
  "9ffffffffbg16/bbff9fffffffbfffdg315/bb3g28/bg10/bbbg21/7f7g15/3f3g11/9fffdf9fffdf7ffff",
  "f1g21/3f7g27/5ffffffb7ffffbfffbff7fffffff7fffff7f5g22/dff7fffbffffd9bffffffff7fdf7f7g2",
  "4/3ff3g10/bg18/7g10/bffffff7g10/bbff7ff7ffffffff7g14/7g10/bbg11/5g85/7fffff7f5fffff7g3",
  "5/dfffffdfdg315/7g25/7g11/7f7g23/7fffffdf7g27/dfffdfdfffdf7fff7fffffdg20/bbfffffffffbg",
  "19/dfdg14/b9bbg10/bg17/bg14/bfbfbg13/dfdfdfbg18/dg53/37fdg20/75ffff7fbbg29/9ffffffffbf",
  "fbg14/bdfffffff7g35/7f7fffffff5f5fffffff5fffdfffffff5fdfffffff7fffffffdf7g25/5g21/dg17",
  "8/75g12/bffff5bfffffffffdfbffffdg23/7g46/5dg187/bg23/bg17/bfffffffffbfffffbfbffbffbffb",
  "ffbg11/bg21/bg57/7fffbg17/7g60/"]

/-- Packed bitset 19 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask19 : Nat := sunMask% [
  "fb77f3fbfff7ff77fffdd7bfffd7fffffff5fff7fffb5fb1fff7bffffffffddfbffffffffdf7g16/5g10/9",
  "dffffdffbffdfffdffdg11/77ffff7ff97ff7f3ffffff377fff77f7ffff7ff77ff7f73fffff77f7fb7f77f",
  "3fffffff7g10/77f7g20/bffffbbffffbbg12/77fffffffff3777f7fffff7g11/3f3ffff3f7fbf7g11/3bf",
  "fb3ffffbbff7fb3fffffff7fff7777ff7fffffff3ffbb3fffffff7ff7bffffbffffbbfffffbg18/3f7fff3",
  "f7fbbbbf7f3b3fffbfb77bfdff5bfdg10/7fffffff15df3ff7g10/1dff7ddfdffdff5fff9ddbbfffff7bf5",
  "5fbfffffbfdddffddfdbbffffffb157fffffffff77fffbf5db3bbfbfbbbfffbfbg10/dfddg16/d9g15/bff",
  "fbddffffddfffffbfdfbffddf9ffffffbbfbffffffffddfbf9fffffffdddffffffffdfdffdbfddf9ffffff",
  "f7fffbffffff99g11/dfdf73bfbffffffff7ff1f7fffffff5fffffdf7f757f5fffdf9fb1ffffbbff9fbg15",
  "/bfbfdfdffb5f5ffffffff33f3g296/3ffff7ffffffbbffbfffffffdfdff7ffffff5bfff1fd7ff55f7ff1f",
  "fffffffdff55dg11/b7fbb3ffff31f5ff9g13/dffb9fdg17/b7ff7ffdfbd3ff3fbb7ffb3fff7bf77f7bf7f",
  "dff77ff5f57ff7f5ffffff5ff7f7fffffff7ffbf7ff5ffd7f5ffffffff3ffff39fd9f9bffbfbfff9fbfff9",
  "bffffdfdffdfffffffff9fdbffbfdff9fffffff7fff7f7ffff57dfff7fd5fffff7f7ffffffdfddfffff7f7",
  "g12/77f7f7ffffffffd5ff5ff7f7fff5f7fffffffdddg14/75d5ffffffff5fdfff7ffff7fffffbg30/3fff",
  "b35ffff1ffffbg18/7ffffffffdfb9ffffff3fdff1g12/9fffb9fffffdbfdfffffffffdfffff3ffffbfbff",
  "ffbbffbfffffff9bdfbfdfdg10/bffbfffdffddg12/bdffddfffffdfffffffdffdbfffff9fffffbfffffbb",
  "ffffffffbdfffffffbg10/9bdffdffdffdg144/3ffff7bfffffbfffff3f77bf7f7ffffff7ffbfffb77ff7f",
  "7ff7ff7g10/bg16/7bfffffff3f77ffbfffffbfffffbfffbg19/3f7ff77fffb7ffffffbffbb3fff7ffbg17",
  "/bff7fffffbf3fffbbbg15/7fffff7fffff3fbffffffbff3f3bffbffffffbbbffbfbfffffffff7ffffffff",
  "bffbffbffffb3ff3f7g12/dddg10/df5f71ff3b7fdf5b7fffff7ffffffffdfbff5f5g10/ddff9fddffffff",
  "ffbffffffdd9bf9dffbffffdfff7ddffffffff37f3f7ffffffff7ff3ffffff3f7fbfff7fbf7g10/5fffffd",
  "ffffb97fffb7ffffffffdfb1g14/5fff3fdff13ffff7ffffffbfffbbg11/dg12/7f5ff5ffdffdg24/7g11/",
  "7ff7ffdffffdfffffdfffffff7fffdfffdff57fffffff5ffdffffd7ffdfdg15/dfffffdg14/d7f5fd7ffdf",
  "fffffffbffbf33f7fff9f75ff5f7ff77ff5f7ffffff7ff1f1g18/5f7ff7fff7ffff71f97ff7ff1f71fffff",
  "fffbffffbdff9f9fffdfdg12/3f71f5bffdfdfffffffffbbb7fffff5ff7bf5ff7f7ffffff7ff7f75ff3f37",
  "fffb7g11/7ffffff7ffffffff3bbg11/bfffbfbg10/bbffffff7ff7ffffffff7ff3ffffffbfff7g10/7fff",
  "ff57fffff77f7fdfdfdfff7f7fdfdfdg20/7df7fff7g27/dfffdfdfdfdfffffffdfdg11/5g154/77g16/55",
  "g11/7fffff7g35/5g11/7fbg17/dffffb9fffffdff5g11/77ffffddfb7ffffff7g11/df5fffff7ffffffff",
  "7ffffff7f5ff7ff5fffffffff5g11/5fdfff5f5ff7ff7ff7ff5g38/77f7fffffdg14/7777fff5f5ff7ff7f",
  "fffffff5ff7g21/7g10/55f5ffffdffddfdg32/d7555ffffffff5d57g26/dddfffdfdffffdffff9fffbfdf",
  "dbbfdffbbg14/dg16/bfffffbffbffbbfbfff9dfbg13/b9dfffffffffb9dbffffdg186/bfbfffffffffbff",
  "fffffffbfffbg13/bfbfbfffffffffbfbg17/bfffffffbg21/b7bfffbfbfffff7g10/7fffff7fffff7ffff",
  "77bfff3g13/3fff3ffffff77fffff7ffff7ffff3g30/7g12/3fff7ffffff"]

/-- Packed bitset 20 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask20 : Nat := sunMask% [
  "fb77f3fbfff7ff77fffdd7bfff57fffffff5fff7fffb57b1fff7bffffffff9dfbffffffffdf7g16/57ffff",
  "fffff9dffffdffbffdfffdffdg11/77ffff7ff97ff7f3ffffff377fff77f7ffff7ff77ff7f73ffff777f7f",
  "b7f77f3fffffff7g10/77f7g20/bffffbbffffbbg12/77fffffffff3777f77ffff7g11/3f3ffff3f7fbf7f",
  "7fffffffff3bffb3ffffbbff7fb3fffffff7fff7777ff7fffffff3ffbb3fffffff7ff7bbfffbfbffbbffff",
  "fbg18/3f7fff3f7fbbbb77f3b3fffbb377bfdff5bfdffffffff7f7fffffff155f3ff7g10/1dff7ddfdffdf",
  "f5fff9ddbbfffff7bf55f3bbfffbfdddffddfdbbffffffb157fffffffff37fffbf5db3bbfbfbbbfffbfbg1",
  "0/dfddg16/d9g15/bfffbddffffddfffffbfdfbffddf9ffffffbbfbffffffffddfbf9fffffffdddfffffff",
  "fdfdffdbfddf9fffffff7fbf3ffffff99g11/df5f73bf3ffffffff7ff1f7fffffff5fffff5f7f757f5fff9",
  "f9fb1ffff3bff9fbg15/bfbfdfdffb1f5ffffffff33f3g296/3ffff7ffffffbbffbfffffff5fdff7ffffff",
  "5bfff1fd7ff55f7ff1ffffffffdff55dg11/b7fbb3ffff31f5ff9g13/dffb9fdg17/b7ff7ffdfbd3ff3f3b",
  "7ffb3fff7bf77f7bf7fdff77ff5f57ff7f5ffffff5ff7f7fffffff7ffbf7ff5ff57f5ffffffff3ff7f39fd",
  "9f9bffbfbfff9fbfff9bffffdfdbfdfffffffff9fdbffbfdff9fffffff7fff7f7ffff57dfff7fd5fffff7f",
  "7ffffffdfddfffff7f7g12/77f7f7ffffffffd5ff5ff7f7fff5f7fffffffdddg14/75d5ffffffff5fdfff7",
  "ffff7fffffbg30/3fffb35ffff1ffffbg18/7ffffffffdfb9ffffff3fdff1g12/9fffb9fffffd3fdffffff",
  "fff5fffff3ffff3bbffffbbffbfffffff9bdfbfdfdfffffffffbbffbfffdffddg12/bdffddfffffdffffff",
  "fdffdbfffff9fffffbfffffbbffffffffbdffffffbbg10/9bdffdffdffdg144/3ffff7bfffff3fffff3f77",
  "bf7f7ffffff7f7bff7b77ff7f7ff7ff7g10/bg16/7bfbfffff3f77ffbfffffbfffffbfffbg19/3f7ff73ff",
  "fb7fffff7bffbb3fff7ffbff7g14/bff7fffffbf3fffbbbg15/7fffff7fffff3fbffffffbff3f3bffbffff",
  "ffbbbffbfbfffffffff7ffffffffbffbffbffff33ff3f7g12/55dg10/df5f71ff3b7f5f5b7fffff7ffffff",
  "ffdfbff5f5g10/ddff9fddffffffffbffffffdd9bf9dffbffffdfff7ddffffffff37f3f7ffffffff7ff3ff",
  "ffff3f7fbfff7fbf7fffff7ffff5fffffdffffb97fffb7ffffffffdfb1g14/5fff3fdff13ffff7ffffffbf",
  "ffbbg11/dg12/7f5ff5ffdffdfffffff7g16/7g11/7ff7ffdffffdfffffdfffffff7fffdfffdff57ffffff",
  "f5ffdffffd7ffdfdg15/dfffffdg14/57f5fd7ffdffffffffbffbf33f7fff1f75ff5f7ff77ff5f7ffffff7",
  "ff1f1g18/5f7ff7fff7ffff71f93ff7ff1f71ffffffffbffffbdff9f9fffdfdg12/3f71f5bffdfdfffffff",
  "ffbbb7ff7ff5ff7bf5ff7f7ffffff7ff7f75ff3f37ff7b7g11/7fffff77ff7fffff3bbg11/bfffbfbg10/b",
  "bffffff7ff7ffffffff7ff3f7ffffbfff77fff7fffff7fffff57fffff77f7fdfdfdfff7f7fdfdfdg19/775",
  "f7fff7g27/dfffdfdfdfdfffffffdfdg11/5g154/77g16/55g11/7fffff7g35/5g11/7fbg17/dffffb9fff",
  "ffdff5g11/77ffffddfb7ffffff7g11/df5ff7ff7ffffffff7ffffff7f5ff7ff5fffffffff5g11/5f5fff5",
  "f5ff7ff7ff7ff5g38/77f7fffffdg14/7777ff75f5ff7ff7ffffffff5ff7g21/7g10/55f5ffffdffddfdg3",
  "2/d7555ffffffff5557g26/dddfffdfdffffdffff9fffbfdfdbbfdffbbg14/dg16/bfffffbffbffbbfbfff",
  "9dfbg13/b9dfffffffffb9dbffffdg186/bfbfffffffffbfffffffffbfffbg13/bfbfbfffffffffbfbg17/",
  "bfffffffbg21/b7bfff3fbffff77g10/7fffff7ffff77bfff77bfff3g13/3fff3ffffff77fffff7ffff7ff",
  "ff3g30/7g12/3fff7ffffff"]

/-- Packed bitset 21 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask21 : Nat := sunMask% [
  "fffffffbg35/bg59/bg195/bfbg26/bbg10/bbg25/bffbbg17/bg40/bffffffbfbfffbfbg29/bg17/bg17/",
  "bfffbg11/bg25/bg27/bfbfffffbg51/bg13/bfffbfffffbfffffffbg129/bfffffbfffffbg37/bg339/bg",
  "11/bg25/bffbbg11/bg53/bffffbg78/bg11/bfffffbg220/bbg10/bg29/bbg11/bg88/bg20/bg59/bg11/",
  "bg482/bg23/bg41/bg89/bg11/bbg23/bg16/bg264/bg71/bg71/bg11/bfffffbg419/bg671/bg23/bg13/",
  "bfffbg37/bg166/"]

/-- Packed bitset 22 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask22 : Nat := sunMask% [
  "fbfffbfbg11/dffbg12/dfffffffbdfbdffffbg11/bg27/dg10/9dffffdffbffdfffdffdg21/7ffff3ffff",
  "ff3f7fff7g16/7g60/bffffbbffffbg14/7g11/7ff7g17/bf3ffff3f7fbg14/bffb3ffffbg14/7fff7777f",
  "f7fffffff3ffbfbfffffff7ff7g10/bbg24/7f7fff3f7fbg19/dg42/ddffffdg11/dddg10/dg10/dfdffdd",
  "fdg28/ddfffffffffbfffbg32/ddg15/bfffffdg11/bfffbffddf9fffffffbg11/dfff9fffffffdddg10/d",
  "ffdffddg434/bg11/bbffbg20/bfff9fdfffddffffbffffffffdffdg13/bffbbbffffbg19/dffb9g26/dff",
  "f3ff3fbbfffbfffffff77g13/dfdfff7f5ffffff7ffff7fffffff7ffff7ff5g14/3ffff3dfdfffbffbfbff",
  "f9fbfff9bffffdfdffdfffffffffdfdg22/7ffff57g13/7g32/77g13/5fffff7g32/7ff5ffffffff7fffff",
  "7g10/bg34/b3fffff5ffffbg18/7g10/bfffffffffdg20/9fffffdffdg22/bg17/bdfbg14/bffbfffdffdg",
  "17/dg14/dffdg28/bdg20/dfffffdg147/bfffffbfffffbfffffbf7fbg17/b7fffff7ff7ff7g10/bg17/bf",
  "ffffffff7fffbfffffbfffffbg25/7ff7ffffbg145/7ff3g14/dfdg10/df5fffff3fffdf5g16/dffffffdg",
  "14/dfddffffffffbg11/ddg12/ddfffffffff7f7g22/7fffff7g14/7g29/3g14/5fffffdff3g17/bg26/5f",
  "ffffdg42/7ffdg18/7fffffffdg11/5ffffffff7g20/dfffffdg14/dff5ff7g14/bffbf7fff9g11/7ff5f7",
  "ffffff7ff9f5g18/5f7ff7ffffffff71fdffffffdg11/bffffbdff9f9fffdfdg14/77f7bffdg148/7g10/7",
  "fffff57g10/dfffdfff7f7fdfdfdg20/7df7g35/dfdfdfdg176/7g17/5g66/7fbg22/b9ffffffff5g11/77",
  "ffffddg21/dg23/7f5fffff5fffffffffdg17/5fffffff7g45/7fffffffdg14/7777fff5g19/7g21/7g22/",
  "dfdg32/dfd55ffffffff7d57g26/dddg10/dffffffffbfdffbbfdffbbg14/dg16/bg11/bbfbfffbdfbg13/",
  "b9dg10/ddfffffdg186/bfbfffffffffbg13/bg15/bfbg29/bg30/7bfffbfffffff7g16/7g10/77bfff7g3",
  "1/7ffff7ffff3g30/7g12/7fff7ffffff"]

/-- Packed bitset 23 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask23 : Nat := sunMask% [
  "fffffffbg11/ddg14/dfffffffb5fbg14/ddg29/5g10/ddffffdfffffdfffdffdg17/7g158/3fbffffff7g",
  "19/b3ffffbfff7ff7fffffff7fff7f77ff7fffffff3ffbbffffffff7ff7fffffbffffbbfffffbg26/7fbg4",
  "4/dfdg15/dfffffdfdfffffdfffdg23/dfffffdfdg29/dfffbfffbfbg18/dg17/ddg19/bfdfffffdfffffb",
  "fffbffddf9fffffffbg11/dfff9fffffffdddg10/dffdffddfffffffff7fffbg19/dfff7g25/5fffffdfff",
  "7f7fffffdfffbfffffbfffffbg19/dg17/bg303/7g20/dg14/1ff7fffff7ff9ffffffffdg17/7fbbfffff7",
  "ff7ffbg17/9g26/dfbffff3fbf7ffbffff7bff7ffffffdff7fffdf5fffffdfffffffff7f7fffffff7fffff",
  "ff5fffff5g13/3ffdbfffffbfbfff9fbfff9fffffdffffdg11/dfffffdg10/7g11/7fffffff7fffff7g33/",
  "7g19/7fffff7g29/5g60/bbg10/bg29/bg12/bg17/9fffffdffdg22/bg18/dfffffdg13/bfffdg16/bfffd",
  "g17/dg29/dfffffffbg11/bffffffdg152/7g27/7fffffff7g11/7g39/7g197/3g15/ddg10/df5ffffffbf",
  "fdfdbg20/5fdg16/ddg21/dfffffffdfff7ddg22/7ff3ffffffff7fffff7g14/7fffffdg11/7g11/3g14/7",
  "fffffdff1fffff7g11/bg11/dg14/dffdg67/7fffffffdg41/dfffffdg17/dg17/bffff7g11/7ff7fff7f7",
  "fffffffff5g22/7ff7fff7ffff7ffdfff7ffff73g13/bfff9f9fffdfdg15/dfdfffdg165/5fffffffff7fd",
  "fffffffff7g29/7fff7g27/dfffdfdfffdg176/7g17/5g54/5g11/7fbg23/9fffffdg20/ddg21/dfffffff",
  "7g15/7f5fffff5fffffffff5g11/5fdfff5fffffff7fffff7g47/dg16/7ffff5g41/7g11/5fffffffffdff",
  "dg32/dff5g10/ddg29/dg25/bfffffbg51/dg17/dg17/dg188/bfffffffffbg13/bg17/bfffffffffbg19/",
  "bg35/bg55/7fff3g13/7fffffffff7g54/"]

/-- Packed bitset 24 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask24 : Nat := sunMask% [
  "fffffffbg14/bg20/bffffffffbg11/bg38/bg39/bfffffbffffffbg83/bffffbfffffbbg23/bg29/bfffb",
  "g17/bbg10/bbg30/bg11/bffffbffffbbfffffbg18/bfffffbfffbbbffffbbbfffbffffbg26/bg17/bg17/",
  "bffbbg17/bg11/bffffffbg21/bbfffbfbfffffbg33/bg37/bg15/bg11/bfbg29/bg432/bg40/bg11/bg25",
  "/bffbbbffffbg23/bg30/bffffbbfffbg53/bg19/bffffbffffffbffbfbfffbfbfffbg20/bffbg157/bg34",
  "/bbg10/bg29/bg30/bg29/bfbfffffbffbffffffffbffbg17/bg62/bg472/bffbg35/bg68/bg23/bffbg73",
  "/bg23/bg207/bffffffffbg26/bg35/bfbg18/bffffbfffbfbg21/bffbg526/bg23/bg29/bg372/bg11/bg",
  "23/bbg10/bg206/bg29/bg63/bfffffbg35/bg100/"]

/-- Packed bitset 25 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask25 : Nat := sunMask% [
  "g144/3fff37efffee2ffff26fff223ffff3ffffff2fff2fffffff2fff22ffffaaffff32ffffff7fff6faff",
  "faa2fff266fffef2fff222fff366fff666fff2fffffff2fff232fff22efff666f546d8f88a80f102aafbaa",
  "b2f00f8ffffff2f222fffffffdfcfec4f60282f0138ffffff5fc46f6f6ffeffffff4f826f2f22fa2f50bc0",
  "ff03e2f222fffffff2fa32b1f4f389fff396f4464cfccfc4f54646f7666cfccfcffffff6f666fffffff4f4",
  "f6f4f446cg12/5ff46f6fefe66f44657f446g13/4ffc666f666fffffff4f65654f4f6ccff5642f0f2fafaf",
  "af8f9fbf2f3f2faf0fffffffff1f1f3fffffff1f1f3f4f1f2f0f1f3fffffff5f5f6fafafaf0f0fff4f0f6f",
  "1f1fbfff1f3f9fffbf2f2f6fffffffaf2faf0f4f2f8fff2f2f2226afaaaa2f36a22f32623f33f3ffffff2f",
  "262fffffff2faf26ffffffef6677ffffff7f666fafafbaffaaaa6f226f2f22a22f23766ff6f62f222g13/2",
  "f7f22fff3332f00a48f8cac0f10226f76660ff0f0ffffff0f326fffffff0f0f284f08201f0030ffffff5ff",
  "46f6f2f224f00f06f406f0f0fa82f00340fff26ffa22fffffffaf2f278f4f20dff575af8ffc8f8fac0f9f2",
  "4g18/4fcf6fffffff4fcfe44fcf64g12/dfcfefffbfae0f8f2fffffff0f8f242faf3fffffff2faf2ffffff",
  "f0fcf2f0fcf248fff24ff88ac8f88a8efbaaaafbaab8f88faffffff8faaafffffff8f8fa8cf8caf8f88b8f",
  "fffffffccefafafaa8f88a8cf88ef8f88a8bf88bdfff8aeg12/af89f9ffefaacffcecff003fff88bfffd03",
  "fff323fff00g10/467fffffffff0f3fff00ffff203fffffffff4f7fff3f3fff00bfff107fff00g11/43fff",
  "323fffffffff0f3fff4f3ffff03faf81f48f89a88fd122bfb3228f81f1ffffff8f832g13/cf8ff88f8130g",
  "12/afaf229f9135df91ff9f9131af89bfcfffeeafa32fffffff8f8121afef26ffff28af88ac8fffa88f902",
  "ffff22f8f80f0ffffff8f823fffffff9f9f31cf8020cfc574ffffffdfc46fafaf229f99b9cf88ef8f8820b",
  "ff0348ff02fafa22g13/8fdf208ff028af88be9f99b98f98b8ffffff8fc8f8ffffff9f8abfffffff8f8fb8",
  "ffffffcfccfdg12/afafba8f8cb8efaaff8f88b8af88bc8fffbeafaabfffffffcf89bfafcfb8cffcfcaf48",
  "26ffffff8f5022af7222ff51fbffffff8f426fffffffef6f22cf40228f40b2ffffffdf446fafef22cf4032",
  "df40ff8f4022ff5f378ff0afaf7f2fffffff8f61a3af6f228ff022ffffffafaaae2f32636f7f662f22f2ff",
  "ffff2f262fffffff2f2f66ffaaafafaabaffffff7f666f2f2fa22f22f2ffffff2f22226f223f2ff22eff6f",
  "ffffffff2f23236f6f67aff262ffffffdfddfd1f3f713f33335f51f1ffffff1f133fffffff1f1f3f5f5131",
  "1f117fffffff7ff5ff3f3f331f1f317f337f1f19f13f333f1ff137g12/1f35751f5f319fff31ff10248f88",
  "af0f1020af3222ff11f0ffffff0f2f2fffffff8f8fa84f002f1f2030ffffffdfefef2f2f2fffffffcf446f",
  "ffffff2f01f50ff0263f333fffffff4f45658fffacg12/8fffecffffff2f3f620f2ff0ffffff0f2fffffff",
  "ff0f2f6f4f2f60af2f72ffffff5f6f6fffffff8fafe96f2fef0f2f602faf760fff66g16/610f6f60afff64",
  "ffffffff88e84f1ff82f326a0f00f8ffffff2ff26fffffff8f8fff4f80680f1078ffffff5f466f3f3f7b1f",
  "006a4f106f0f006aaf007f0ff06f6f666fffffff0f01690fff688ff06a2f00248f98aa8f10202f33f20f00",
  "f0ffffff0f022fffffff8f0f204f446f4f00f0ffffff5f466f2f2f261f1f31ff006f8f08203f33f71ff03f",
  "2f2f2fffffff2f23ffff4f208ff0203f3377afafaa2f32222f32222f22f2ffffffbf226fffffff2fff266f",
  "22622f2237ffffff7f666f6f2f222f2222fff26f3f33332faa362ff2262f222fffffff2f2fa32fff22eff2",
  "226ff6748f8aaf0f9320af32232f62f2ffffff0f02bfffffff8f1f204f0224g12/5f466f2f3faf4f2220ff",
  "8ag14/0ff2262f326g10/ba96fff228ff220aff8ae8f88af9f9fbbffbbbb8f88faffffff8f8aag13/cf88a",
  "a8f88baffffffdfccefffffff9f99bbcfccef8f8fabaff8bedffceeefaaafffffffff89abffffff8ff8aa2",
  "f2024ffffff4fb8302f32220f20f0ffffff0f222fffffff0f2fa04fe028g12/dffdff2f2f228f20f1fff46",
  "f0ff0a06f20f4ffffff3f222fffffff3f31b10f6f20aff2622ff1268ffdaa0f11f22ff32f0f01f2ffffff0",
  "f233fffffff0f0f2a6f4566ff09f2ffffff5f756f2fff220f0122cf89ff0f0162ff01f60ff5262fa32ffff",
  "fff6fff232f6f228ff122g144/2f08248f8fec4f10242f332aff0ff8ffffff0f2f2fffffff1f9f355f456f",
  "0f0030ffffff5f446fafafaa0f01204ff06f2f2f22ff00340ff0ae2f262fffffff2f2323cfcf64cff6642f",
  "f0ffffffff0ff2f02ffff20ff0f0ffffff1ff2ffffffff0ffff06ff0f01ff1f1ffffff5ff4ff2ffff2fff0",
  "f24ff4ff0ff9f0g12/6ffaffffffff0ff3f10ffff08ff0f0ff0ff4ff88a8fff120ff7262fff0f1ffffffff",
  "022fffffffff2f23ff1139ff0030ffffffff457fff6ff2ff0032ff006g21/2f2fffffffff0521ff4f2ffff",
  "320ffffffff88afff3ff2ff7666fff0f0ffffffff133g15/0030ff9abfffffffff446fff2f62ff113fff00",
  "efff0f20ff5474fff026ff333fffffffff89a9ff4f2ffff120"]

/-- Packed bitset 26 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask26 : Nat := sunMask% [
  "g144/3fff37efffee2ffff22fff222ffff2ffffff2fff2fffffff2fff22efffaaffff32ffffff7fff6faff",
  "faa2fff226fff6f2fff222fff366fff662fff2fffffff2fff232fff22efff666f446c8f88a80f1028afbaa",
  "a0f00f8ffffff2f222fffffffcfcfec4f00280f0038ffffff5f446f6f6ffeffffff4f006f2f22fa2f003c0",
  "ff02e2f222fffffff2f232b0f4f289fff396f4464cfccfc4f54646f7666cfccfcffffff6f666fffffff4f4",
  "f6f4f4464g12/5ff46f6f6f664f44654f446g13/4ff4666f666fffffff4f45654f4f64cff4642f0f2fafaf",
  "af8f9faf2f3f2f0f0fffffffff1f1f3fffffff1f1f3f4f0f2f0f0f3fffffff5f4f6fafafaf0f0fff4f0f6f",
  "1f1f3fff0f3f9fffbf2f2f2fffffff2f2f2f0f4f2f8fff2f2f2226afaaaa2f32222f32223f33f3ffffff2f",
  "222fffffff2f2f22ffffff6f6677ffffff7f666fafafaaffaaaa6f226f2f22222f22366ff6f62f222g13/2",
  "f6f22bff3332f00248f88a80f10206f76660ff0f0ffffff0f022fffffff0f0f204f00200f0030ffffff5ff",
  "46f2f2f220f00f04f006f0f0f202f00340fff26ff222fffffff2f2f230f4f20dff575af8ffc8f8fac0f9f2",
  "4g18/4fcf6fffffff4fcf644fcf64g12/dfcfefffafae0f8f2fffffff0f8f242faf3fffffff2faf2ffffff",
  "f0f8f2f0fcf248fff24ff88ac8f88a8afbaaaafbaaa8f88f8ffffff8f8aafffffff8f8fa8cf88af8f88b8f",
  "fffffffccefafafaa8f88a8cf88ef8f88a8af88bdfff8aeg12/8f89a9ffefaacffcecff003fff88bfff103",
  "fff323fff00g10/467fffffffff0f3fff00ffff003fffffffff4f7fff3f3fff003fff007fff00g11/03fff",
  "223fffffffff0f3fff4f3ffff03faf81f48f89a88f9120afb3228f81f0ffffff8f832g13/cf8ff88f8130g",
  "12/afaf229f9131df91ff9f9131af89bfcfffeeafa32fffffff8f8121afef22ffff20af88ac8fffa88f902",
  "ffff22f8f80f0ffffff8f822fffffff9f9f31cf8020cfc474ffffffdfc46fafaf229f99b9cf88ef8f8020a",
  "ff0348ff02fafa22g13/8fcf208ff020af88bc9f99b98f98b8ffffff8f88f8ffffff8f8abfffffff8f8fb8",
  "ffffffcfccfdfffffffffeffafafba8f88b8efaaff8f88b8af88bc8fffbeafaabfffffff8f89bf8fcfb8cf",
  "fcfcaf4026ffffff8f5022af7222ff51f3ffffff8f422fffffffaf6f22cf40228f4032ffffffdf446faf6f",
  "228f4022cf40ff8f4022ff5f378ff02faf6f2fffffff8f4123af6f228ff022ffffffafaaaa2f32226f7f66",
  "2f22f2ffffff2f222fffffff2f2f22efaaafafaabaffffff7f666f2f2f222f22f2ffffff2f22222f223f2f",
  "f226ff6fffffffff2f23236f6f67aff222ffffffdfddfd1f1f313f33331f11f1ffffff1f133fffffff1f1f",
  "3f5f11311f113fffffff5ff57f3f3f331f1f317f337f1f11f13f333f1ff137g12/1f11311f5f319fff31ff",
  "00248f88af0f10202f3222ff00f0ffffff0f0f2fffffff8f8fa84f002f0f0030ffffffdfcfef2f2f2fffff",
  "ff4f446fffffff2f00f50ff0263f333fffffff4f45658fffa8g12/8fffe8ffffff2f3f620f2ff0ffffff0f",
  "2fffffffff0f2f6f4f2f602f2f72ffffff5f6f6fffffff8fafe94f2f6f0f2f602f2f760fff66g16/610f6f",
  "608fff60ffffffff88e80f1ff82f326a0f00f8ffffff2ff26fffffff0f0fff4f00680f0078ffffff5f446f",
  "3f3f7b0f00684f006f0f00682f007f0ff06f6f666fffffff0f01690fff688ff0682f00248f88a80f10202f",
  "32f20f00f0ffffff0f022fffffff0f0f204f446f0f00f0ffffff5f446f2f2f221f1f31ff006f0f00203f33",
  "f70ff02f2f2f2fffffff2f23ffff4f208ff0203f3337afafaa2f32222f32222f22f2ffffff2f222fffffff",
  "2fff226f22222f2233ffffff7f666f2f2f222f2222fff26f3f33332f22362ff2262f222fffffff2f2f232f",
  "ff22aff2226ff6648f8aaf0f12202f32222f22f2ffffff0f022fffffff0f0f204f0220g12/5f466f2f2f2f",
  "0f0220ff8ag14/0ff2262f222g10/ba92fff228ff220aff8ae8f88af9f9fbbffbbbb8f88faffffff8f8aag",
  "13/cf88aa8f88baffffffdfccefffffff9f99bbcfccef8f8fabaff8becffceeafaaafffffffff89abfffff",
  "f8ff8aa2f2024ffffff0f30202f32220f20f0ffffff0f222fffffff0f2f204f2020g12/dffdff2f2f220f2",
  "0f1fff06f0ff0202f20f4ffffff2f222fffffff1f31310f6f20aff2222ff1268ff9aa0f11f22f332f0f01f",
  "2ffffff0f032fffffff0f0f224f4566ff01f2ffffff5f456f2fff220f0122cf89ff0f0122ff01f60ff1262",
  "f232fffffff2fff232f6f228ff122g144/2f00248f8fa80f10202f3222ff0ff0ffffff0f0f2fffffff1f1f",
  "314f446f0f0030ffffff5f446fafafaa0f00204ff06f2f2f22ff00340ff0262f222fffffff2f23234f4f64",
  "cff4642ff0ffffffff0ff0f02ffff20ff0f0ffffff0ff2ffffffff0ffff04ff0f01ff1f1ffffff5ff4ff2f",
  "fff2fff0f04ff0ff0ff0f0g12/2ff2ffffffff0ff1f10ffff08ff0f0ff0ff4ff88a8fff020ff3222fff0f1",
  "ffffffff022fffffffff2f23ff1131ff0030ffffffff446fff2ff2ff0020ff006g21/2f2fffffffff0121f",
  "f4f2ffff020ffffffff88afff3ff2ff7666fff0f0ffffffff133g15/0020ff88bfffffffff446fff2f22ff",
  "113fff006fff0f20ff4474fff026ff333fffffffff89a9ff4f2ffff020"]

/-- Packed bitset 27 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask27 : Nat := sunMask% [
  "g149/7g11/3fffffafffff3g23/ag11/3g41/eg23/bg14/76edfffaebff7febfffaebff42fafffffffff3g",
  "10/dfecffffffff5bfdg14/effeffffffffcfefff73fbffdefcffffffffefeg10/3fbff5g11/ecefffeeff",
  "ff76e7fff7efffcffefffffffff6eg41/efffffffff5g20/6g17/5ff5ffdfffdffff2fefffafafff9fbfff",
  "3fafff9g23/5g13/bg15/afafffffffff4fefff3fbg15/ag11/bfffff6g163/efff99bbff7feffff9fafff",
  "ffffff7g10/3faag26/3fa6g10/efff3faafffdfcfffffeffb3afffffffffbff7ff5ff4fffdg12/efffdfe",
  "dg22/eg11/eeg28/eeg17/6g14/efefffffffffdfffffcff4ffffefffafecffefffffbfabffbfebffaffag",
  "10/afffffffffbfaaffffffffbfbbg14/bfbg15/afabffeffdg20/bffbffffeeffffefff31g16/3bbfff1g",
  "12/7g12/bfffffffff7dg28/5fffff33g16/b3bfffffffffbfffff5ffffff9bffffff4ffffffffdff7ffbf",
  "fbfffff3g32/9fb1g14/bfe6ffffffffdfffffbfb3ffdffffffffeffbfeg17/efffffafffabffffffbbfff",
  "ffffff2g17/2bg42/effffffffcffffffab2fffefcffffffffa6bg15/dff4fffafffff8fefffbbbfffdf9f",
  "ffffffff9fbfffffffffabg11/b8fffffffffdfdg33/abafffdfcfffffeffffbg10/9g11/dffff6ce6ffff",
  "ffffd5e7ff76ffff55g11/6eg11/efffffffff5df7g14/efe6g32/7g12/5f7ff6fe6fffdefffffffffabef",
  "ff3fffff7fefff77g11/7g10/3g11/bbg16/2feg21/eg24/7ffff6feffffbeg15/bff5fff3bbffd1fbffff",
  "fffff3bfffffffff9fbfffffffff99g18/bg15/bbg28/b5f5ffdff7ffffbffffff7ffffafffdff5ff3fbbg",
  "16/afffffffff9fa8ffffffff3ff1g26/5fefffffffffdffdfffff6ff3g14/5ffffeeg26/bfeaff2ff2g20",
  "/3fefffffffff3ffbg32/2fe6ffeffefffffeg20/efe6ffffefffffffffbefbff9ff9ffb7faff94fefffff",
  "ffff6efffffffffdg11/bdfdg14/bg11/dfefffb7efffdeg22/b7fbffffecg14/bfabffbfadfffbfaffaaf",
  "bfffffffffaefffffffffbfecffffffffb9f9g14/afaeffffffffefeffffeag33/effefff8afffffffffef",
  "abg14/66f6fffffffff3g12/aefffffffffbb7g14/2ff6g10/effff3b3ffeefefffff6ff66efffffffffbf",
  "fbffffe7fffaaffff7fcffefefffffedff77efff6ffefffffffff7g10/7fecg26/7g32/eff77eg23/effff",
  "afeffaaffff9fbfffbbbbff8ffafffffffffaag21/b9bg27/cfefffafabg11/efffaafffffffff99g11/8b",
  "ffffdfdffffffffb9bdff7fffff3bg22/bffdg45/bbbfffdfdffffffff3fbfffffffffb9f9ff7ffffffbff",
  "fff3f6ffffbbff77f7fff3bfff23f2g20/7ffaffffffff3bf3g17/7ffffffffefffff23f2g11/7ffa3bg15",
  "/6ff6fffbbg147/eeecffefeffffaadfffbeaffdffag10/afffffffffdfbdfffffffffbbbg28/efffffbbf",
  "fcefcffffffffefbg10/bffffcfecfffeeg147/affefffffffff3abff77eefff2g11/6g10/3fabffffffff",
  "bbbbg14/effeffffffff6feg21/afag10/7ffff7ffffffbbg10/eefff3ff3fffffffff0fafffffffffbbg2",
  "1/9bbg15/3fe7ffffffffcfefff3ff2ffdefcfffff6ff33bg15/6feffffbaf"]

/-- Packed bitset 28 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask28 : Nat := sunMask% [
  "g149/7g23/7g23/ag11/3g80/7fffffffebffffefffffefffeffeg22/eeg26/effeg17/bfffffeg10/eg12",
  "/bff7g18/efffffeefffffeffffffefffffffff6eg41/eg30/eg17/7fffffffffdffff3fffffafafffffff",
  "ffbfafffdg23/dg13/bg15/afafffffffffcfffffffbg33/6g206/eg26/7g20/efffffcfffffeg17/7ffff",
  "f4g152/bfffffefffffffefffffefffeffeg10/afffffffffbfaag26/bfbg15/efbg27/bffbfffffeffffe",
  "fff3g17/bfbfff5g12/7g12/bg39/5ffffffbg17/bbfffffffffbfffff5ffffff9fffffff7g14/bg43/b7g",
  "14/bfeeffffffffdfffffffbfffdffffffffeg28/afffbg37/bg51/eg44/7g45/ebg11/b8g45/ebafffdfc",
  "fffffeffffbg10/dg11/dg154/abeg11/effff7g11/7g10/bg12/bg16/2feg21/eg24/7ffff6ffffffbeg1",
  "50/7ffffefffffffffbg19/efffffffff9fe8g11/1g26/5fefffffffffdffdfffffeg17/5g77/bg32/efee",
  "fffffeg26/eff6ffffeg297/efabg14/e6f6fffffffff3g24/b7g14/ag13/effffbbbffeefffffffefff7g",
  "10/bffbfffff7fffaaffff7ffffefefffffefffffffff6ffeg23/cg63/7eg28/bffffeeg10/bfbfffcffef",
  "ffffffffaag22/9bg27/cfefffefabg11/eg14/b9g11/8bg16/dg84/bbfffdg12/bfffffffffbff9ff7g19",
  "/bg11/bfff67g70/eg35/6g179/dffeg10/ag11/bdfffffffffbbbg28/efffffbfffcefcg10/bg10/bffff",
  "cffcfffeeg167/effffeg11/eg10/bffbfffffffffbbbg14/effeffffffffefeg46/bg11/eeg16/eg11/bb",
  "g22/bbg17/eg11/eg47/af"]

/-- Packed bitset 29 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask29 : Nat := sunMask% [
  "g290/77fdfffeffff7ffbffffffff67fefffffffff3g13/cfffffffffbfdg14/effeffffffffcg12/efcff",
  "ffffffeg14/bff7g140/7fffffdg86/bg35/bg11/bfffff7g168/dg11/dfefffffffff7g13/eg26/7ffeg4",
  "7/7ffdff5g20/dffdg35/eg29/eg44/dfffffcff5g11/cg11/bg11/eg23/ag11/bg80/3g17/bfffff5g65/",
  "5g35/bfffffdg14/eg14/bffffffff7g50/bffeg32/bg30/bg35/bg52/cg23/bg17/dffdfffag19/bg35/a",
  "g53/eg38/effeffffffffddg10/55g11/7g23/df7g14/effeg45/5f7ffeg17/efffff7g65/2g23/eg29/eg",
  "26/5fffffffff1g11/3g23/dg64/b5fffffff7g11/7ffffffffdff5g35/ag11/1g26/dg14/dg23/5g170/9",
  "fffffbg42/dg16/bg11/dg203/eg17/e6f6fffffffff3g23/bf7g14/effeg20/eefeg20/bffbfffffffffb",
  "g19/dffffffff6ffefffffffff7g13/cg26/7g66/afeffeeffffbg11/cffeg33/9g28/cg35/b9g11/ag16/",
  "bbg10/7bg77/dfdg20/b9f9ff7ffffffbg28/6g89/ag173/eefcffeffffffffdfffffeg29/dfffffffffbf",
  "bg38/eefcffffffffeg12/bffffcffdfffeg169/efff6g25/bg11/bg14/effeffffffff7g23/eg12/7ffff",
  "7g18/eg17/2feg33/bg16/7g11/cg12/efcg26/6ffffffbff"]

/-- Packed bitset 30 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask30 : Nat := sunMask% [
  "g290/7g23/effeg23/eg26/effeffffffffeg14/effffffffeg14/bg143/5g14/3g17/bfffffdg23/dg29/",
  "ag35/eg11/bg176/bg11/eg23/ag29/7g47/7g29/dg35/eg29/eg44/dg20/dg11/bffffffffeffeg23/bg1",
  "1/bg41/dg56/bfffff5g122/4g14/bffffffff7g35/9g14/bffeffffffffdg11/dg131/eg54/efeg11/bg2",
  "1/eg13/8g53/cg39/cfeg20/55g35/df7g17/6g45/5f7g20/eg30/7g40/2g23/eg56/dfffffffff5g22/9g",
  "12/9g65/5g19/7g44/dffag11/7g26/7g11/dg26/7g62/bg14/bg38/eg48/efffffff9ffbg29/dg29/bg11",
  "/dg35/bffbg164/eg18/6f6fffffffff3g23/bf7g38/eeg22/bffbfffffffffbg19/dffffffff6ffeg23/c",
  "g26/7g66/afeffeeg10/bfffffcffefffffffffag23/9g28/dg35/99g11/afffffdg11/9fdffffffff7g78",
  "/dg22/bbf9fffffffffbg28/6ffeg23/eg11/7g17/7g32/eg176/dffeffffffefdg32/dffdfffffffffbfb",
  "g38/eefeffffffffeg12/bg175/bfffffffffeg11/eg10/bffbfffffffffbfbg14/effeffffffffeg48/bg",
  "11/efffffffbfffffffff4g35/bg16/7ff7ffffffffcg24/bg26/"]

/-- Packed bitset 31 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask31 : Nat := sunMask% [
  "g149/7g11/7fffffeg29/eg11/7g80/7g23/cffeg20/dffdg11/dg14/effeffffffffcg11/dffcg26/5g11",
  "/eg11/7ff7g74/5g38/7g38/dg23/5g41/7g41/7g168/dffff7ffffffdfefffffffff7g10/7ffeg77/7ffd",
  "ffefffdg16/dffdg35/eg29/eg44/dfffffcffcg11/eg23/eg23/eg83/efffffffff7g22/dg12/7g52/dg4",
  "1/dg14/effffffffdg47/dg20/eg20/dg41/eg89/eg14/cg182/6ff6ffffffffd5ffff76ffffddg34/ddg1",
  "6/effeg47/7ffeffeg14/efffff7g35/7g29/6g23/eg29/eg158/7ffffffffdff5ff7g29/dffeg11/5g26/",
  "dg38/5g35/effeffeg74/effeg26/effeg20/dg24/7g10/dg12/dg28/dg11/dg24/7g31/dg35/cg38/eg48",
  "/cg10/eg17/eefefffffffff7g25/7g14/effeg20/eefefffffffffeg34/effffffffdff7fffffeffeffff",
  "fffff7g13/cg26/7g222/dfdff7g84/dfdg23/dff7g23/7g119/7g161/eg17/dffeg20/dffdg51/efcg26/",
  "cffcfffeg148/effeg17/efffeg52/eg90/dg116/"]

/-- Packed bitset 32 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask32 : Nat := sunMask% [
  "g291/7fdeffef8ffffffeffeffefe7feg23/cefffffffdffdfffffffffeffffeffeg21/6fcffffffefeg14",
  "/bffeg20/cg11/6ffdg11/eg20/eg20/eff6ffffffffdg23/eg17/dffdfffff6g144/6feeffffag11/bfff",
  "7g53/efafffffeeg14/6feg47/dcfcg11/efffdfcg23/cg29/effffffffdcg40/dg17/affcg41/cffeg23/",
  "bffeg32/bg32/dffdffdg11/bg29/bffffffffdffdg17/bffffffffdg35/dffffffffbffffffffag17/bff",
  "fffdg29/ag35/9g35/9fffffcg14/eff9ffbffffffffbff3fffff7ffffffffdg17/bffaffdg17/bfffffff",
  "f7g26/bg14/7g11/aeg25/ddfdffffffffcg15/efaffbffddfdfffffffffcg14/ef9cg13/dg24/efdff9ef",
  "ffffeg23/effffeg23/ag24/efbg11/bfffffffffeffffeffffffefbg11/bffffffffbeffffeefeg15/eff",
  "7ffffd5g10/c7g14/eff6ffffddf7g14/effefffffffff4g35/5f7efeg17/beffffffffeg20/7g16/beg17",
  "/6ffefbffffff6g14/eff6g32/eff6g11/dffffffff7fb7f37ff5fdfffffffff7g19/b7ffdg16/bffb7fff",
  "ffffbfffffffff7ff7g20/7fb5fffffff9fffff7ffffffffefffffffffeffefaffddfcffffffffeg51/efd",
  "dffffffffefedfdg24/eg299/7fb7ffff9g12/7ff7fd7g35/dffffffff7fffff7fbg11/95g40/dffffff7f",
  "fffffffefaffag14/e7f6fffffffff7g14/efe6fefffff7g12/efeff6fffffffffeffffffffefeefefffff",
  "feg13/bffbg20/9fffffffffefffffefeffeffffffffcg14/8ffaffeg18/efbfffefeffeg24/eg17/effff",
  "bfffffbeffefeffacg14/effdfeffffffffeg15/efaffefffdg26/effcffffffffeffdfeg20/bdffffffff",
  "effeg20/6ffef6g29/86ffefag15/dffffffffeffeg29/effffffff7ffdf1fffff9fffefafffff7fffffaf",
  "fffff7fffff7g28/affeffffffff7g12/7fffff7feff6ffbg11/effeffffffffag26/2g144/6feef6ffcff",
  "fffffff6ff7feg30/7fffff7fdff7fffffffff4ffffffff7fe7fffffcg10/e4f6ffffffefeeffffffff7ff",
  "7f7efcfffeff6f6g18/7ffffbeffff4g23/b6ff7fafffdf5fffffffffdffeffff3ffffff6ff5g20/eg17/e",
  "fffffeff7f2fffffffffefafffffffff6fefff7g47/7fffffffefffefffff7g35/7g11/7faffffffffbg12",
  "/6fffffffefffffffff7g16/bffbg15/effffeff3ffffffffbeg34/bfffffeffffff7f2"]

/-- Packed bitset 33 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask33 : Nat := sunMask% [
  "g291/7fdfffff9fffffffffeffffe7feg23/cffffffffdffdg39/efcffffffffeg14/bg23/dg14/dg56/ef",
  "fffffffdg23/eg17/dffdg302/ddfdg11/efffdfeg23/eg29/effffffffddg40/dg17/effdg71/eg65/dff",
  "fffdg11/bg29/bg83/bffffffffag17/bfffffdg65/dg35/9fffffcg14/effbg11/bff3fffff7g32/dg17/",
  "bg35/bg14/7g11/ag62/dg12/eg16/deg13/dg26/dff9g59/ag53/eg29/bfffffeffeg18/7ffffd5g11/7g",
  "22/ddf7g17/efffffffff4g35/5f7ffeg17/bg71/bg72/dg11/7f3fff5g100/b5fffffffbg14/eg14/bg68",
  "/dg11/effdg326/b7ffff9g12/7ffffd7g35/dg16/bg11/ddg47/7g10/effbg14/e7f6fffffffff7g25/7g",
  "17/efffffffffeg10/eefeg20/bffbg38/effeg23/cg255/eg31/dg21/dg53/df9fffffbfffefag104/eg1",
  "1/ag173/effeffcg14/eg51/cg28/eefeffffffffeg17/cffffffefeg165/6fffff7g47/7g17/7g35/7g11",
  "/7fbg29/efffffffff7g53/eg40/effffff7fa"]

/-- Packed bitset 34 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask34 : Nat := sunMask% [
  "g293/dfffff9ffffffefffffeffffeg24/eg10/dg41/dffffffeg16/bg23/cg47/eg23/eg53/dg303/cfcg",
  "11/efffdfcg53/efffffffffcg61/cg71/eg65/dfffffdg11/bg269/eg17/3fffff7g29/ag71/7g11/ag27",
  "/dg35/dg29/cg50/eg101/eg11/eg22/bg27/7fffff5g29/7fffffdf7g27/5g35/5f7g30/eg83/eg35/eg1",
  "4/dg11/7f3fff5fdg29/bg23/bg21/7g23/5g13/7g18/effffafffdfdg60/effdffffffffeffffdg324/7f",
  "f7g17/7ff7ff7g35/dffffffff7g20/5g47/7ffffffffeffffag15/7f6g24/eff6fefffff7g17/efffffff",
  "ffeffffffffeffefeffffffeg16/bg30/efffffeffffeg29/eg54/eg17/eg10/bfffffffffdg17/dg35/dg",
  "29/dg11/dg56/effeg32/6ffefeg57/eg11/dfffffffbfffefag24/7g59/7g208/7g15/7feg41/7fffffff",
  "ff7g41/eg11/7f7fffffffffeg56/6ffffafffdg26/eg23/eg17/efffffeffffafffffffffeg11/6g53/7g",
  "17/7g47/7fbg21/7g61/bfffffffffeg47/7fa"]

/-- Packed bitset 35 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask35 : Nat := sunMask% [
  "g291/7fdfffffcg14/e7feg35/dg39/7g10/eg14/bg23/cg11/6ffdg11/eg44/6ffffffffdg23/eg17/dff",
  "dg302/ddfcg11/efffdfeg53/effffffffddg40/dg17/effcg71/eg65/dffdffdg11/bg68/dg35/dg17/bg",
  "17/bfffffdg65/dg35/bfffffdg14/eg14/bff3fffff7ffffffffdg77/bg14/7g11/ag27/dg35/dg29/dg1",
  "57/eg29/bg27/7ffffd5g10/dg24/df7g27/5g35/5g119/7g35/7g11/dg10/b7f3fff5g35/dg41/7g22/b5",
  "g13/7ffffffffeg14/effdg11/eg53/dg11/eg479/effeg15/7f6g35/7g38/effeg44/dg17/effefffffff",
  "fcg98/bfffffbfffffeffedg17/dfeffffffffeg24/dg29/dg34/bdg143/dfdfffffbfffffag11/eg53/7g",
  "38/effeg35/6g152/cg12/7feg41/7fffffffff7g40/eg12/7g11/7f7g63/dg19/7fffffffff5g47/7f3g1",
  "1/efffffffff7feg51/7fffffffefffffffff7g35/7g11/7fag21/7fffffffeg53/7g50/effffff7fa"]

/-- Packed bitset 36 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask36 : Nat := sunMask% [
  "g293/dg23/eg35/dg41/dg47/dg71/eg53/dg303/dfdg11/efffdfcg63/dg61/dg71/eg65/dfffffdg53/d",
  "g227/eg17/7fffff7g101/7g75/dg11/eg17/cg13/dg201/7fffff5g101/5f7g30/eg83/eg50/dffffffff",
  "7ff7f77ff5g11/7g44/7g17/7ff7g20/7ff5g32/effefeg66/eg11/effdfdg327/7g17/7ff7ff7g35/dfff",
  "fffff7g20/5g56/eg20/7f6fffffffff7g43/efffffffffeffffffffeffefeffffffeg47/efffffeffffeg",
  "54/effffeg24/eg191/6ffef7g60/effeg29/effffffff7ffdf7g323/eg51/eg29/efefffffffffeg191/7",
  "fffff7g47/7g17/7g89/7g35/eg17/eg50/"]

/-- Packed bitset 37 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask37 : Nat := sunMask% [
  "g290/57fdffcffcffbffbffffffff67feffffffffbg14/cfffffffff5fdg17/effffffffcg11/75fcfffff",
  "fffag11/affbff7ffffffffbffffffffeffcffdffdfffff6ffdg11/eg44/6ffffffff5g23/eg11/eff5ff5",
  "ffdffffffff1g11/9g23/dg35/5fffffbg23/3g11/ag11/afffff5g11/3ff6fffffeg14/7ff7g50/bffeg2",
  "0/7ff6ffffffffbg20/7fffff3ffffffffddfcff9dfbfffffffffdfeffffffffbg14/ag29/effffffffddg",
  "10/bffeffffffffbg11/bfffffdff9g14/effcff9ffdg20/cg14/eg29/eg32/bg11/cfffffcff5ffffffff",
  "adfdfffdfcffbffbffffffffedfeffffffffag14/ag20/edffffbffeffffffffeg12/dfdg20/effffffffb",
  "fffffeff3g23/5g101/dfffffdg11/cff4g11/bfffff6fffff7g35/dg14/bffeffffffffdg11/eg11/bg11",
  "/aff1fffff7fffffag14/dg11/cg11/9g35/cg17/cg23/bg17/dff9g11/efffffdfffff9g35/8g11/dg41/",
  "cg29/9fffffeffcdfeffffffffdffffff7feff55g10/cg24/df7ffffffffcdfffffff6ffffffff55g35/5f",
  "7ff6ff7fffff6ffffffffefffffbg23/bg41/3g23/27g10/eg17/6g23/bffdfff7f7fff5g10/bg24/5g11/",
  "7g17/7g10/b7g22/b5fffffff3fffff7fffff7ffefffffdffffffff6ff5ffeffffffffeg14/ag11/7fffff",
  "fffeg17/eg11/7ff7g20/cff7g164/cdfcff9ff9fffffeffcffeg33/dfdffffffffdfffffbg11/dg38/bff",
  "fff9fffffag152/effeg15/7f6g33/7f7ffffffffeg18/7g10/affeg20/affbfffff3fffff3ffffffffdff",
  "ffffff9ffffffff67feffffffff8g14/8g20/e7ffff3g35/bg14/9fffffbfffffbfffffeffcdg16/ddfeff",
  "ffffffcg24/dg10/ddg16/ddg22/ag11/8dg28/bdf9fff7f6ff67g10/eg14/dg21/dffff3ff6fffffffff5",
  "g22/ag11/bdf9ff7ff3fffffag11/effbffbg11/effffffffbg14/eg11/7ffffffff7ffffffff7g20/2ff6",
  "ffffffffag14/3g11/2g146/cdf6ffcffeffddfffff7feg14/eg24/7f7ffffffffc5g17/dg10/e7f6fffff",
  "fffeg11/e7ffffcffffffff6g23/7fffdf6g23/cfffffffff5g11/dfffffff6fffffffff5g35/7f7fffff5",
  "fffff7g17/9fff7fefffdg10/eg14/bfffffffffdfdffffffff65fffffffeffffffff65g22/ag12/7g13/a",
  "ffffffffcdffffbffbfff7fffffffeg50/3ff7ffffffffcdg11/7f6g26/4ffffffffa"]

/-- Packed bitset 38 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask38 : Nat := sunMask% [
  "g290/77g22/effeg23/eg29/effffffffeg11/77feffffffffeg11/bffbg11/bg23/6g107/5g14/3g77/bg",
  "23/7g11/eg11/bg44/7g50/bg23/7ff6g35/3g17/bfffffffffdfeg23/ag29/eg23/eg89/eg29/eg44/dg1",
  "7/bffdg11/bffffffffeffeg23/bg26/bg11/eg14/dg35/eg26/5g122/cg11/bfffff7fffff7g35/dg14/b",
  "ffeffffffffdg11/eg23/bff5g11/ag92/cg56/eg11/bg35/8g89/efffdfeg17/eff55g35/df7g17/6ffff",
  "fffff7g35/5g13/6g80/3g23/a7g10/eg48/7f7fff5g35/dg29/7g10/b7g23/5g37/7ff5ffeg23/ag11/7g",
  "26/eg11/7ff7g20/dff7g173/bfffffeffeffeg50/bg50/bg183/7f6g35/7g27/7g10/ag23/bg14/3g26/6",
  "ffeg23/cg26/7g50/dg17/eg20/dffeg33/dg28/dg23/eg11/9dg40/7g26/dg26/3g47/bff9g11/bg29/eg",
  "35/7g17/7g32/eg192/7feg41/7g38/e7f6ffffffffeg12/7g41/dg35/dg29/7g67/bfffffeg29/bg29/ef",
  "fffffff67g22/eg12/7g13/ag17/bfff7g58/7ff7ffffffffcg12/7f6g35/a"]

/-- Packed bitset 39 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask39 : Nat := sunMask% [
  "g290/77g22/67feg23/cg50/77feffffffffeg11/effbg35/6ffdg11/eg53/5g23/eg11/eff5ffdffdg152",
  "/3g23/7g77/7g66/dfeg23/eg38/ddg40/dg158/dg47/ag53/dg35/eg26/5g101/dfffffdg14/eg17/7fff",
  "ff7g35/dg38/eg26/5g11/ag26/cg11/9g53/dg41/dg62/8g53/cg29/9fffffefffdg17/7ffff55g10/dg2",
  "4/df7g27/5g35/5ffffeg47/bg65/77g59/7f7fff5g10/bg24/dg29/7g11/7g22/b5fffffffbfffff7g23/",
  "effdg11/eg564/7f6g35/7g38/effeg35/bg26/effeffffffff8g14/8g83/bfffffbfffffeg21/dfefffff",
  "fffeg24/dg11/dg17/dg22/eg11/adg37/eg29/dg21/dg53/df9fffffbfffffag38/bg26/7g38/6ff6g35/",
  "6g149/eg15/7feg41/7fffffffffdg17/dg22/eg11/e7g67/dfffffffffdg11/dg17/5g35/7f7g11/7g21/",
  "7feg69/7g35/7g13/ag21/7fffffffeg104/effffffffa"]

/-- Packed bitset 40 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask40 : Nat := sunMask% [
  "g290/57g22/77g64/dg12/7feffffffffeg50/6g107/5g14/3g113/eg11/bfffff7g35/7g116/3g17/bfff",
  "ffffffdfeg63/dg13/eg74/cg95/cg11/bdg101/dfdg62/5g107/dg11/dffeg11/bfffff6fffff7g62/dg1",
  "1/eg26/5g11/ag26/cg11/9g53/dg41/dg14/eg11/bg125/efffdfeg17/eff55g35/df7g27/5g35/5ffffe",
  "ffffffff6g38/bg65/bg29/7g30/7f7fff5g10/bg24/5g29/7g10/b7g23/5g37/7ff5g11/eg26/7g38/7ff",
  "7g20/dff7g173/bfffffeffeg288/7f6g33/7f7g27/7g10/ag38/bg17/bffffffffeffeffffffffag92/9g",
  "11/bfffffeg20/ddg10/eg24/dg28/ddg22/eg11/9dg40/7g101/bdf9ff7ffffffffbg29/eg74/effeg23/",
  "bg177/7feg14/eg24/7f7g27/dg22/eg90/5g29/5g35/7g31/bfff7fefffdg10/eg24/dfdg26/77g22/eg1",
  "2/7g13/bg17/bfff7g121/b"]

/-- Packed bitset 41 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask41 : Nat := sunMask% [
  "g290/77fdfffffcg14/67feg23/cg11/dg17/eg23/cffffffffeg14/bff7g20/cg11/6g113/dg86/bg35/b",
  "g11/bfffff7g161/ddfcg15/dfeg23/eg29/efffffffffdg40/dg17/effcg41/eg29/eg44/dfffffdff5g1",
  "1/dfffffcg41/ag92/3g23/5g101/dfffffdg14/4g17/7fffff7g35/dg14/bffeg32/bg14/5g11/ag92/dg",
  "41/dffdg17/dg41/8g11/dg41/cg29/dfffffefffdg17/7ffff55g35/df7g17/6fffffffff5g35/5f7ff6f",
  "f7g86/3g84/7f7fff5g35/dg29/7g34/b5fffffff7g11/7ffeg14/7ff5ffeg23/ag11/7g62/dff7g236/bg",
  "50/bg11/bg152/effeg15/7f6g35/7g27/7g10/effeg23/bg11/bg26/effeg23/cg95/effcdg16/ddfeg33",
  "/dg28/ddg34/9dg40/7g26/dg74/bdf9ff7ffffffffbg11/eg17/eg23/eg11/7g17/7g20/effeffffffffa",
  "g26/2g149/6ffcffefffffffff7feg41/7g27/dg10/effeffffffffeg12/7ffffcffffffff6g29/6g33/dg",
  "19/6fffffffff5g49/7g21/7feg29/bg29/effffffff77g22/eg12/7g13/affffffffddg19/eg50/3ff7g2",
  "3/eg26/4ffffffffa"]

/-- Packed bitset 42 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask42 : Nat := sunMask% [
  "g144/7ffff7g11/77ffffe7ffff7g18/7g16/6ffffff7g11/7ffff67fffff7g40/effffffff7ffdg20/4ff",
  "cg20/cffdffffffffeffcg14/6ffeffffffffcg11/dffcffffffffeg17/4ffcffffffff7ffffffffdfffff",
  "fff76ffffddg11/7g10/4g24/4fffffffeffffffff57g22/eeg10/7fffff5ffdfff7g22/7fffff5g23/5g1",
  "1/dg23/5fffff5g11/dg23/7fffff7g161/dffdff75f76f77feeffdfcfffffffff7ffffffff6f5ffcfffff",
  "f7fddf5g17/e7f5df56f5dff6ffffcg26/7ff7efdffffff7g10/dffdffdffdg30/6fcffcg29/e6fcg14/5g",
  "14/eg15/6ffffeeg10/defdffdffffffefffffeffffeg18/efdffcffffffffdffcg18/effffcffdfffefff",
  "fdg35/eefffffffe6g17/effffc4g11/7g10/eg36/4ffffdefffff5g17/eg10/dfffffcffffff6fffff7fe",
  "efdfffffd5g11/5f7fffffffff7g22/dg20/efff5f7fff7fffff5f7effdg26/eg13/eg11/d5g23/7g22/cd",
  "g11/4g11/dfdffccg11/cfcffffffffeeg16/dg153/ef6ff6ffffffffd5f7ef77ffff55g20/ef6ffefffff",
  "fffccfefffffffffdffffeffeg44/75f7efeffeg12/efefffff7ff7effffeff6g23/6ffeffffffffeffeg1",
  "4/6ffeff6ff6g12/efeg23/7ff7ffefffeg13/dfffff7ff57f77ff7ff5f5fffffffff7g32/7g11/7f7ffd7",
  "f77ff7ffdf7g24/7f75fffffffdffffffff7ff4ffcfffff55f5ef76feg24/efcffeffffffffeff4g14/6ff",
  "fffffffefcfffffffffefcdfdg20/75f5g164/dfffffdg35/dg11/ddg28/ddg10/dg41/77ffffdfffff55f",
  "fff77ff7f5g45/7fffffff7fffff5fffff55fffffdg34/5ffffff7fffff7f7efeg15/7f66f6fffffffff7f",
  "fffffff6g14/ef7ffffff7fffffffeffefffffffffeff7ff7f7efeefeffffffefeeffffffff7f7fff6ffff",
  "ffff7ffffffffefeffffffffdef7fffef6ffefffffffff7ffffffffef7ffcg18/7ff7ffff7g33/eg26/7g1",
  "46/6f6efefffffffffdfd6f7effef6efcg18/efeffeg21/dffffffffefecfdfffcff6ffcfcefedfdffffff",
  "ffefffffffff7f7dfdef6ffceffeffffffffefffffff7fffefffffef7g35/eg23/6fffefefffeg17/efeg2",
  "1/eg154/cffcffdfffffdfffffeffcffcg20/dffdffffffffeeg11/efffffffeffeffffffeg11/efcfffff",
  "ffffeg16/cffcfffeg148/6ffefffffffff7ffff76fefff6g11/7g10/6g11/eeg11/7ffffeffefff6ffff7",
  "7g34/77ffff7ffffff7g29/7f7fffffffff7g35/dffff6fffff55ffff67g11/dfcg20/ddfdfffffffff7ff"]

/-- Packed bitset 43 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask43 : Nat := sunMask% [
  "g149/7g11/7fffffeg41/7g71/eg35/eg23/dg11/dg17/eg23/cg47/dfffffffffeg61/eg33/eg329/7f7f",
  "ffffefffdfefffffffff7g13/eg33/df7g41/7g23/dfffffdg35/cg29/eg71/dg17/eg23/eg11/dg23/dg4",
  "7/efffffffff7g23/dg11/7g47/5g61/eg77/efffff7g143/dg17/cg185/6fffffffff5f7fff7fffffdg35",
  "/dg19/eg45/7f7fffffeg299/7g11/7g35/eg11/5g65/5g219/dg83/7g17/7g149/efefffffffff7g43/eg",
  "21/efefffffffffeg43/dg11/efffffffff7g13/cg321/dfdg15/dfdg21/dfdg311/dfffffdfffffefffff",
  "eg23/dg29/eg21/efcg29/cg165/7fffff7g17/7g47/7g41/7g53/7g47/5g17/dfcg21/dfdg12/"]

/-- Packed bitset 44 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask44 : Nat := sunMask% [
  "g293/dg23/eg35/cg41/cg47/dg71/eg371/efffdfeg23/eg39/dg61/dfffffdg35/eg29/e7g64/dfffffd",
  "g53/dg81/7g17/efffff5g11/7g47/6g29/eg31/eg23/7g59/7g69/dg47/dg41/dfcg180/eg14/7f7eff7f",
  "ffff5g55/eg45/5f7eg172/5fff7fffff5g11/7g89/5fffffffdg11/eg12/effefeg41/eg24/eg11/eg248",
  "/dg29/dg53/7g11/dfffff7ff7g68/5g56/eg17/7ff6f6fffffffff7g43/efffffffffeffffffffeffefef",
  "fffffeffeg43/defffffeffffeg23/eg60/eg191/7ffeg31/eg33/efffffcg11/dg20/7ffdg407/eg11/eg",
  "185/7fffff7fffff7g155/7g67/eg36/"]

/-- Packed bitset 45 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask45 : Nat := sunMask% [
  "g293/dg20/effeg23/dg11/dg14/eg26/cffffffffeg17/eg20/dg14/dg56/effffffffdg347/dffffffdf",
  "ffffffefffdfeg23/eg29/effffffffdg41/dg20/dffdffdg35/eg29/eg65/dfffffdg17/eg23/eg116/dg",
  "65/dg35/dfffffdg14/eg23/7g32/dg20/efffff7g116/dg29/cg12/efdg26/dg155/eg11/d5fffff7ffff",
  "d5g34/ddg16/effeg45/5f7ffeg17/eg17/eg53/eg23/eg29/eg26/5fff7fffff5g11/7g89/5fffffffdg1",
  "4/dfffffdffdg35/eg38/dg14/dg23/dg164/dfffffdg48/dg28/dg54/7g17/7g119/7g10/eg17/e6f6fff",
  "ffffff7g25/7g14/effeg20/eefeffffffffeeg23/7g19/dffffffffeffeg23/cg339/dfdg21/dfdg104/e",
  "g23/eg176/effcg14/eg81/efeg26/cffffffeg161/7fffff7fffff6g52/effffff7g41/7g11/7g29/7g11",
  "/7g40/eg11/eg14/cg33/7ff"]

/-- Packed bitset 46 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask46 : Nat := sunMask% [
  "g353/cg41/eg47/dfffffffffeg61/eg33/eg331/76ffffeg15/7g13/eg30/7ffff77fffffeg34/7g23/df",
  "ffffdg35/eg30/7g70/dg53/dg99/eg65/7g11/7g17/eg29/7feg33/7g43/efff7f7g15/dg145/cg185/6g",
  "11/7eff7g31/eg29/eg45/7f7eg28/7g71/7g251/eg11/eg24/eg38/dfdg219/dg227/7f7eg32/7g43/eg1",
  "2/7ff7fffffefeffffffeffeg43/deg34/eg252/7g77/7ffffffffdg23/dg407/eg11/eg191/7g17/7g47/",
  "7g95/7g47/7g17/dfcg36/"]

/-- Packed bitset 47 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask47 : Nat := sunMask% [
  "f89fcff88f8ff9ff8ff99f9ff8cf8ffffffffb9f9ff88f8ffaafaffdff9ff9ffbff89f8fffafaff88f8fff",
  "ffffff8fcffbbfbffcdfcff98f8ff88g10/ccg10/8ff8g146/e72e2f222a2ffffffffb2affa66f2fffffff",
  "333bfffafabfaafaafff3b3f3f2b2f222a2f3f3a2f22fa2fffffff222e2f222a2ff32a2faeaaefbaaaefff",
  "ffff2a2f2fffffff2faaafffffffff0f0fff8ccfff1cfffffc0fffffffff0cfffffc1ffffccffffd1fff0d",
  "4fff0e0fff0f0ffffc0fffffffff0c8fff2e2fff0c0fff8ccfff0c7fffffffff0f0fffffffff9d1f810c0f",
  "02fa0fff88af09f8ffadf88fffffff755dff20f81f98f88f5f19ff9f091f100f0f10280f02f80fffffff40",
  "0c0f233a2f810a0f9999df08084fffffff000fffffffff0f89cf8ffcaf01f82f8ff8afffffff0ff83fffff",
  "ff21f8ff01f83ffbfaef7ffb3fffffff0ff82f11f93f11fb3g13/23fa2fa3ff2fffffff01f86g19/1ff93f",
  "fffc4f4ffe4f8ff98f6ffeffaffa8fffffff2ff8ff0ff81faffaaf5ff95f1ff90f0fff0f1ff84f4ffc4fff",
  "ffff0ffc4faffaaf8ff80f8ff8cf2ffe6fffffffafff0fffffff4ffc4f89cd8f888a8f8f888f999g16/ccc",
  "ff88f8dfaafeafdf999f9f898ffaaaafffffff89f8afffffffbd9d9faaaaaf89888f8889cf889acfffffff",
  "cccfcfffffff8f988f830e5f8a8f8f8f888f0b0cff8ec8afffffff66fcff42fc1f9bff9f5f193f1f892fff",
  "ffff12089f73fb3fffffff824c0f222a2f97195faeaaef0a084fffffff820f0fffffff8f888g13/9f999f1",
  "939ff15599fffffff3159ff13f91f99fbbf5f19ffdf191f95191f13191f1ff91g13/333f3f91191f9999df",
  "11195fffffff333f3fffffff9f999f854f0fffffffcfcccf0908ff15591g13/23faff8ff88f7ffbbf3f191",
  "fffffff1f080f22fa2fffffff400c8f2f2a2ff1084fa888cf00084ffffffff04f4fffffff0ff88f89fdaf0",
  "0f98fffffff09f9fff4f9ffffffffa1f9ff00f99fffffff5ff99f9ffb8f26fbaf10f98f0ff98fffffffa8f",
  "d8f23fbffffffff88f9cg13/00ff8fffffff0fff8f9f8c8f88888fffff9f8b88ff8cc88fffffffa889ff9d",
  "f99f88fa8fdf999fffffff888f8fffaaaf89f98fffffffaaaeafabaaafffffff99f9df8c89cfffffff888f",
  "8fffffff8f988fcfcccf446f4fffffff4d4cff455dcfffffff64fcff44fc5fccfccfdf5fffdfcdcf44fc4f",
  "544c5f4ffc4fffffff4f4d4f777f7fffffffcccccf44fdcfffffff544f5fffffff4fcc4fa32e2f222e2faf",
  "aeaf2bfeff3f6e2fffffff333fffa2fe3faafeafffffffbfafaf223e2fffffff22fe2fffffff373f3f666e",
  "6fab2e2fffffff222e6fffffff222f3fffffff6fae2ffdfc5f28081faff8df2f0aff2c4a9fffffff2808ff",
  "a8f89fa8f8bf7f191f7f0f1f380c1f38081fb8f89fffffff280e1fffffffa9281fa888df28085ffffffffe",
  "4f5fffffff2f891faf6e2f644c6fafc8af3bfbff24482ffffffff2f8ffa9f8bfa8f8afffffff7f4f6f654c",
  "6f32ff2g13/204c2f226a2fa14f2fe8c8ef28487fffffff244f2fffffff2fc82fe10cff20282faf88af2f0",
  "8g14/2208ff20f87fa8f8af7f193f3f2b2f666e6f30082f64fc6fffffff315d3f22faffa32a2fff88ff2f0",
  "86fffffff200f2fffffff2f8c2ff94f0f08490f8fc8af0958ff9cf8ffffffff2848ff88f89f88f8ff5f59d",
  "f3f6f2f08480f99591f0af80ffffffff86f0f2a7aff8948ff8fc8ff084f4fffffff084f0fffffff0fcc8g1",
  "45/ab2eff2efa2fbfaaaf7b3bfffe6a2fffffff2a2ag14/7f3b3f3f3b3f6e6e6f3a2a2g13/2a2e2f2f2a2f",
  "ab2afffeeeef6efe6fffffff2a2f2fffffff2faa2f910f8f000affcf888fffffffc44ecfffffffa889ff00",
  "f89f88f88f7f7fffff19ff240f8f1208bf00fa8g19/81088f8888cf102cefffffff000f8fffffff0f888f8",
  "9acafcccccf8f888f8988ff8cfa8fffffffb888ff88f8ff98f88fdf999fff89ff88888f98898f89f8fffff",
  "fff8d8c8faafaafcdcdcf8888cf8888cfffffff888f8fffffffef898g13/8f89cf0988fff6eaffffffff20",
  "88ff98f8ff8ffacf5f991fffaf2f10888f11880f20f84g13/2faa2f919dffac88cf00c86fffffff888f9ff",
  "fffff0f8e0faf0d0f0a090f9f999f0f09ff06490fffffff2a09ff02f9ffcefdcf5f991f1f094f4a090f120",
  "92f2fff2fffffff020d4ff22b2fffffff8a89cf12ff4fffffff020f0fffffff8f89ffcdcfcf20280f8ff88",
  "f4f0cff8fcf8fffffff2008fff0f81f89f88f5f991fff090f44fc4f1f191f20f80fffffff100f0f2a2a6f8",
  "1080f88cfcf20084fffffff000f0fffffff0f880ff11d5ff0f80fffcccff908fff66a2ffffffff048fffff",
  "81ff8f98fff191fff0b0fff4c4ff00c0g15/ae6fff2a2ffffffff999dff8ffcffffffff00g11/cc4ffffff",
  "f006fff9fafffffffff04cfffffffff200fff00ffff88ffff5f1fff1f1ffff80fff900fff00g10/444ffff",
  "fffff8f0fff88ffff008fffffffff000fffffffff4f8g18/88ffffffff4580ffffffff0c8fffff81ff8ff9",
  "fff5d1fff090ff80c0ff64c4ffcf88ffffffff00c0ff22a2ff1ff0ff889dff048fffffffff40g11/880ff1",
  "0c0f88f88f8f988f0b0aff8cc88fffffff3199ff31f93faafaaf5f191f1f09ff00480f5f591f45fc6fffff",
  "ff000c0f23fb2f81280f8ac8cf11084ffffffff2ff0fffffff0ff88"]

/-- Packed bitset 48 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask48 : Nat := sunMask% [
  "f89fcff88f8ff8ff8ff99f9ff8cf8ffffffffb9f9ff88f8ffaafaffdff9ff9ff9ff88f8ffbafaff88f8fff",
  "ffffff8fcffbbfbffcdfcff88f8ff88g10/88g10/8ff8g146/a32e2f222a2ffffffffb2aff266a2fffffff",
  "333bfffafabfaafaafff3b3f3f2b2f222a2f3f2a2f22fa2fffffff222e2f222a2ff32a2faaaaefaaaaefff",
  "ffff222f2fffffff2faa2fffffffff0f0fff8c8fff0cfffffc0fffffffff0cfffffc1ffffccffffd1fff0d",
  "0fff0c0fff0f0ffffc0fffffffff0c0fff2e2fff0c0fff8ccfff0c5fffffffff0f0fffffffff9d1f810c0f",
  "00f80fff888f09f8ff8cf88fffffff755dff00f81f88f88f5f19ff1f091f000f0f10080f00f80fffffff00",
  "0c0f222a2f81080f9999df00084fffffff000fffffffff0f880f8ffcaf01f82f8ff8afffffff0ff83fffff",
  "ff21f8ff01f83ffbfaaf7ffb3fffffff0ff82f11f93f11f93g13/23fa2fa3ff2fffffff01f86g19/1ff93f",
  "fffc0f4ffc4f8ff88f6ffeff8ff88fffffff2ff8ff0ff81faffaaf5ff91f1ff90f0fff0f1ff80f4ffc4fff",
  "ffff0ffc0faffaaf8ff80f8ff8cf2ffa6fffffff0fff0fffffff4ffc4f898c8f88888f8f888f999g15/ecc",
  "cff88f89faafaafdf999f9f898ffaaaafffffff88f88fffffff999d9faaaaaf89888f8888cf8888cffffff",
  "fcccfcfffffff8f888f830c0f8a8f8f8f888f0b08ff8ec88fffffff66fcff02f81f9bff9f5f191f1f090ff",
  "fffff12081f33fb3fffffff020c0f222a2f93191faaaaef02084fffffff020f0fffffff8f888g13/9f999f",
  "1919ff15591fffffff3119ff11f91f99f99f5f19ff1f191f11191f11191f1ff91g13/333f3f91191f9999d",
  "f11195fffffff333f3fffffff9f999f810f0fffffffcfcccf0908ff15591g13/22faff8ff88f7ffb3f1f19",
  "1fffffff1f080f22fa2fffffff000c0f2f2a2ff1080f8888cf00084ffffffff00f0fffffff0ff80f89fd8f",
  "00f98fffffff09f9fff4f9ffffffff20f9ff00f99fffffff5ff99f1ff98f22fbaf10f98f0ff98fffffff88",
  "fd8f22fbffffffff88f9cg13/00ff8fffffff0fff8f8f8c8f88888fffff9f8988ff8cc88fffffffa888ff9",
  "9f99f88f88fdf999fffffff888f8fbfaaaf88f88fffffffaaaeafaaaaafffffff99f9df8888cfffffff888",
  "f8fffffff8f888fcfcccf444f4fffffff4d4cff444c4fffffff64fcff44fc5fccfccf5f5dffdfcdcf44fc4",
  "f544c5f4ffc4fffffff4f4c4f777f7fffffffcccccf44fc4fffffff444f5fffffff4fcc4fa32e2f222e2fa",
  "faeaf2bfeff2f6e2fffffff333fff22fe3faafeafffbfffbfafaf222e2fffffff22fe2fffffff333f3f666",
  "e6fa32e2fffffff222e6fffffff222f3fffffff2fae2ffdfc5f28081faff89f2f08ff2c481fffffff2808f",
  "fa8f89fa8f89f7f191f3f0f1f28081f38081fa8f89fffffff280c1fffffffa9081fa888df28085ffffffff",
  "c4f5fffffff2f881faf6e2f644c6fafc8af3bfbff24482ffffffff0f8ffa8f8bfa8f8afffffff7f4f6f644",
  "c6f32ff2g13/204c2f226a2fa14f2fa8c8ef20487fffffff204f2fffffff2fc82fa10cff20082faf88af2f",
  "08g14/2008ff20f83fa8f8af7f193f3f2b2f666e6f30082f64fc6fffffff311d3f22faffa32a2fff88ff2f",
  "086fffffff200f2fffffff2f882ff94f0f08480f8fc88f0948ff8cf8ffffffff2848ff88f89f88f8ff5f59",
  "1f3f6f2f08480f19591f08f80ffffffff84f0f2a6aff8948ff8fc8df084f4fffffff084f0fffffff0fc80g",
  "145/ab2eff2afa2fafaaaf3b3bfffe6a2fffffff2a2ag14/7f3b3f3f3b3f6e6e6f3a2a2g13/2a2e2f2f2a2",
  "fab2afffeeeef6efe6fffffff2a2f2fffffff2faa2f810f8f0008ff8f888fffffff444ccfffffffa888ff0",
  "0f89f88f88f7f7fffff09ff000f8f10089f00f88g19/81088f8888cf0008cfffffff000f8fffffff0f888f",
  "898c8fcccccf8f888f8988ff8cf88fffffffa888ff88f8ff88f88fdf999fff89ff88888f98888f88f8ffff",
  "ffff888c8faafaafcdcccf8888cf8888cfffffff888f8fffffff8f888g13/8f888f0988fff6eaffffffff2",
  "088ff88f8ff8ff88f5f991fffaf2f00880f10880f00f80g13/2faa2f9199ff8888cf00884fffffff888f9f",
  "ffffff0f880f8f0d0f02090f9f999f0b09ff06490fffffff2209ff02f9ffcefdcf5f191f1f090f02090f12",
  "090f0fff0fffffff020d0ff22b2fffffff8a89cf02ff4fffffff020f0fffffff8f89ffcdcfcf00080f8ff8",
  "8f0f08ff8fcf8fffffff2008fff0f81f88f88f5f191fff090f44fc4f1f191f00f80fffffff000f0f222a2f",
  "81080f888fcf00084fffffff000f0fffffff0f880ff11d1ff0f80fffcccff908fff66a2ffffffff008ffff",
  "f81ff8f88fff191fff090fff4c4ff0080g15/2e2fff2a2ffffffff999dff8ffcffffffff00g11/cc4fffff",
  "ff000fff8f8fffffffff044fffffffff200fff00ffff88ffff5f1fff1f0ffff00fff100fff00g10/444fff",
  "ffffff8f0fff88ffff000fffffffff000fffffffff0f8g18/88ffffffff4480ffffffff008fffff81ff8ff",
  "9fff191fff090ff0080ff44c4ff8f88ffffffff00c0ff22a2ff1ff0ff888dff008fffffffff00g11/880ff",
  "10c0f88f88f8f888f0908ff8cc88fffffff3119ff11f91faafaaf5f191f1f09ff00080f1f191f44fc4ffff",
  "fff000c0f22fa2f81080f8888cf00084ffffffff0ff0fffffff0ff80"]

/-- Packed bitset 49 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask49 : Nat := sunMask% [
  "fffffffdg36/bg10/dfffffdfffffd9g10/dg12/9g10/ddffffdbfffffdg10/ddg166/b7g28/bffffffbg2",
  "0/7fb3g10/b3ff7ffffffff3ff7fb7ff7ff7ffffbg17/bbg24/5fffffbg13/7fffffffff9fffffff3g15/b",
  "f7fff1g13/bg21/9fbfffbg17/1f3fffffffffdfffffffff93g17/dffdfffffffffdfffbfff7ffbg10/9f7",
  "f5fd57f5fffffff93ff5fffffffd57f7ff7ff7fffffff9bdfdffd5fdfffffffb37g11/dg10/5ffffffffbg",
  "19/bfffff9bfffffbg16/9fff3fffffff93ff3g14/7ff7g14/7ff7g29/7g23/dg17/dg17/5fffff5g11/5g",
  "11/7g17/dg17/5g158/3ff7g11/bg26/3ff1ffbff9g11/3g14/7ff3ffffffff3ffbffffffff7ffdg20/3ff",
  "1g27/bfbg11/dfffffffffdffff7ff5ffbffffff1fffffdf5g17/1g14/7ffffffffdfff9fdg15/7f7fffff",
  "ffffdfffb77f3g20/55fdg23/9fffffffbfff3g13/bbff3ffffffff1ffbfffff3ff1ffdfbb9fdff55f5g16",
  "9/bfffbg20/dffdfffffffbfffffffffbffbff9g14/9ff9ffffffffbff9ffffffffbffbfbfffbfffffffbb",
  "fffffdffdg11/9g19/dd7g15/df5fdg14/7g10/dfffffdfdfdfd7ffdg29/7fffffffdfdfdff5ffdfffffff",
  "d55g11/dg172/d5fdg13/bbffbffbffbfff7g21/bbff9ffffffffb3f3fffffffb9ff9fbfdfdffd5f7fffff",
  "ffff5f5g13/bf7ffffd5g33/bffffffbg12/dffffd5g25/7fbfff7ffbdg11/5f7ffffffffd5g11/dffff33",
  "g11/bfbg29/7fffffffff1fffff3f3ff77g23/7f3g11/bfffffffff5f7g21/dfffffffffbfffffbfffbg19",
  "/bg23/bfffbfffff9g23/bfbg11/bfffffffffdfffffffbfffdg301/b77fbf933fffffffbfffffffd77fdf",
  "ffffffbfbfffb3ff9fffffffff7fffff3fffb73fbfffffffbbffbg19/9bbf9f9fbfdff77fffffffffb3bf9",
  "g13/bbbfbfdddfffbfbfbfffffffdfffdfffffffffdfff9ffffffbffbfdfffffffbg15/9g12/dbfffbfffb",
  "ffddg21/d99f9fffffffffdg15/bg25/dg13/dfdfdg21/b3ffdg13/bfffbfffffffbfffdff7g10/bbff9ff",
  "fffffffdfffffff7g57/7f7g17/7fffffffff7f7fffff7g17/7g33/7g29/dfffffff5fffffdfdfffffff5f",
  "5fffff5g29/7fffdfdfffdfdfff5f5fffffffdfff5g14/37g22/77f7fffffffffdg13/9fff7fffffdf9fff",
  "5f5g56/ddg11/dg173/dfdfffffffffdfffffffdffbffbfffdfffffdfdfff9g13/9fffffffffbfbfffffff",
  "fbff9ffb9fdfffdg11/9g11/dffff3bg11/bg23/bffff3ff3ffbffffffbfffffbfffffffbffffffff7ff7f",
  "ffffffffbfbff7ff3ff3fffffbfffff7g11/3ff3g12/"]

/-- Packed bitset 50 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask50 : Nat := sunMask% [
  "g380/7fffff7g54/dfffffbg53/dg41/bg39/bg18/dg34/dfffffddg11/bg28/9bfffffdg24/dg69/dg12/",
  "bg17/7g17/7g317/bg89/3g66/bg34/bg47/7g12/bg58/77g33/bg18/bg11/bg263/dg47/dg341/ddg15/b",
  "ffffffbg29/bg23/9ffffbfdffffdg30/7g46/bg17/ddg34/bdg35/dffff3g576/7fffdg19/7g81/dg36/b",
  "bfffdfdfffbfbg34/bg46/bffffffddg35/dg82/bg28/bffffff7g120/7g196/37g65/dg71/dg215/dg41/",
  "dg29/dfffffbg11/bg128/"]

/-- Packed bitset 51 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask51 : Nat := sunMask% [
  "g368/bg17/7fffff7g23/bg44/7g17/7g17/7g65/7g59/7ffbg14/7g14/bg20/7ffffffffbffffff7g10/b",
  "7g64/bg29/bg17/7g17/7ff7g314/3g14/bg29/bfffffbg26/7g11/7g11/7g23/bffbg62/bg14/7g32/7g3",
  "2/7g14/7g23/7g38/7g14/bg20/7g14/7ff7g173/bg41/bfffffbg47/bg29/bg39/5g16/7g66/dffff5g12",
  "/5g11/dg172/d5g19/bffbffbg39/7f7g11/bfffdfffff5f7fffffffff5f7g62/bg17/dg26/7ffffffffbg",
  "23/dg17/7bg43/7g17/3g29/7g65/bg47/bg368/77g22/77g118/bbfbfffffffffbfbg21/dg10/bffbg38/",
  "dffffffffbg26/99fbfffffffffdg82/3g35/7g11/bffbg77/7g27/7fffffff7g17/7g63/dg65/dfffffdg",
  "34/3g36/dg13/bg11/bg63/dg11/dg173/dg11/dg13/bg15/dg41/dfffffdg11/9g16/bbg35/bfffffff3g",
  "53/3ffbfffffbg33/"]

/-- Packed bitset 52 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask52 : Nat := sunMask% [
  "g380/7fffff7fffff7g54/bg53/9g35/dfffffbg17/5g11/dg65/7g16/bg29/bg17/b7g64/bg16/dg12/bg",
  "17/7g17/7g317/3g89/3g11/7g23/bg65/bg47/7g46/bg59/bg30/bg11/bffffbbbg347/5g16/7g66/dfff",
  "f5g12/5g11/dg172/d5g15/bffffffbg52/bfffffbfdffffddg11/5g82/dg35/bg23/dg17/37g89/7g23/7",
  "g461/7g21/df7g35/3fffffbg10/bg28/dfbg33/bbbfffffffffbfbg34/bg12/bg33/bg29/d99g11/dg15/",
  "bg66/bg28/bffffff7g10/bbg78/7g29/7g113/5g41/dfffffdfffff7fffffffffdg18/bg138/dg257/dff",
  "fffdg11/dg17/bg11/bg128/"]

/-- Packed bitset 53 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask53 : Nat := sunMask% [
  "g44/bg47/dg11/dfffffbfffffdg215/bg23/7g11/bg11/7fffff7g29/bg84/5g35/dg23/7g11/dg28/dg4",
  "1/d7g10/bg29/bfffffddg10/b7g11/dg52/bg29/3g17/7g17/7g317/3g47/bg29/7g11/7g35/bg30/bg34",
  "/bg47/7g12/bg58/5g53/bg11/5g11/dg11/dg629/ddg16/bfffffbg42/7g10/9ffffffdffffd5g11/7g64",
  "/bg17/dg35/bg41/3g65/7g509/77g22/77g40/77g76/bbg11/bg34/bg77/bbg11/dg82/3g35/7g11/bg12",
  "/dg95/7g155/dfffffdg34/37g22/77g41/5g71/dg173/dg41/dg41/dfffffdg23/dffff3bg40/3fffffbg",
  "29/7g17/7g11/bfffff7g11/bg15/"]

/-- Packed bitset 54 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask54 : Nat := sunMask% [
  "g290/77g25/bffffffffbfffffefffffbffefff7fbfffffbg14/ag17/37ffff77faffffffffeffefffffff",
  "fb7fbg11/ag29/7g17/7g59/cg23/5g14/bffeg11/eg11/eg14/6ff7ffbg12/7f7g14/ag17/37f7g14/e7f",
  "6ffffffffb7g13/eg17/eg11/3g14/5ff3ffbg29/bg17/3ffbg14/7ff6g23/3fffffcg11/ag11/ag17/5ff",
  "fffefffff5g47/4g11/6g23/7ff9ffdg11/eg20/cfffffdfffffbffeg44/bfffff9ffcg20/dffdg14/35fd",
  "g11/affffffffeffaffffffffeffffffffdffbg14/3g14/3g11/75ffff3ff3ff7df5ffffffffeffeffffff",
  "ffbdf9g11/eg17/bffffffff5ffbg14/7ff5ff9g14/5g32/3ffbffffffff9fffff7ff7g11/7g11/bffdffd",
  "g20/dff3g29/bfffffbg14/ag11/dffffffffbffdfffff9ffffffff7ffffffffbff5g11/bg147/df8g11/b",
  "g29/9fffffcg47/bg17/eg23/efffdfeg21/5feffffffffdfffffcg12/dfffffdg29/5g16/ddffff7ffeff",
  "fffffff5g13/eff3g35/bfffff6g35/2g11/7fffff7fffffbg11/6g53/d5g10/9fffffdff9ff9ffffff7f3",
  "fff5f5g26/d7g10/b7f3ffbdfffffff7fffffffff5f5g11/3fffffbg11/effffffff4ffaffffffffafffff",
  "dfffffbffeg11/7g26/7g11/1ff3ff9fffffeg11/dg32/eg26/6ff7g11/3fffff3g53/7g11/3g11/6ff9ff",
  "8g11/affffffffcg11/8g11/dffffffffdg20/bg11/dfffffbg17/effeffffffffbg14/eg161/affffffff",
  "f7f2g27/7f7fff7f7g27/7fffff7f3ffbg23/b7f7g11/3g17/affffffff67feffffffffafffffcffdff9ff",
  "cfff7fffff5g16/7g29/9dffff67fefffffffffdf9g11/bffbffag20/effaffffffffcfffffcg14/bfffdg",
  "28/ddffffbffbg26/9dg31/effffffff6g11/efffffeffffffffcfffdfbg20/2g20/7g14/6g11/bdf9g11/",
  "2g26/eg11/afffff6ffffffffefffff7fffff7g26/77ffff37f3ffffffffbfffff6ff6ffffffffbff3g158",
  "/9dg34/affffffff1ffdffcfffffffff7f3g33/7f3fffffffffdffffeffeffffffffbg41/ddg10/dfffff5",
  "fffff9ffffff7fffff5g16/3g12/5g16/dg17/97g31/afffffffffdg10/ag11/bffffff5f9fff5f9g14/eg",
  "11/77g16/bdffff6g12/7g13/bff9dfbg11/bfffffffffdfbffffffff9ffffffff3fffffffff5f3fff7g28",
  "/ddffffbff3ff97f3ffbdfffff7f7g23/b"]

/-- Packed bitset 55 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask55 : Nat := sunMask% [
  "g368/ag17/3fffff7g68/7g17/7g59/cg23/5g59/7ffbg12/7g16/bg17/37f7g26/b7g43/7g14/5ff7ffbg",
  "29/bg17/3ffbg59/eg11/eg17/dfffffeg236/3g14/bffffffffeg20/dffbg29/3g11/7fffff3fffff7dfd",
  "g20/bdf9g56/7g53/3g11/9g59/dff7g50/ag11/dffffffffbffdfffffdg17/bff5g209/cg117/5feg14/d",
  "g18/dg29/7g16/ddg17/5g16/3g35/bfffff7g35/2g11/7fffff7g71/d5g16/dff9ff9g12/5g28/d7g11/7",
  "fffffdg17/5f5g29/effffffff5g11/ag11/bffeg38/7g11/1fffffdg17/dg59/7ff7g17/7g80/bffbg11/",
  "ag20/8g11/dg29/bg11/dfffffbg29/bg186/7f6g33/7f7g27/7fffff7f3ffbg23/b7f7g38/67fefffffff",
  "feffffffffdg32/7g50/dg14/bffbg20/eg11/eg24/dg28/dfffffbffbg26/9dg94/3g47/bffbg38/eg11/",
  "eg14/eg236/bg35/affffffff1ffdffcg45/7f7g26/bg53/dg11/9g12/5g29/7g34/9g32/bfffffffffdg1",
  "0/ag11/bg12/dfdg14/eg29/bdg34/bffbg11/bfffffffffdg10/9ffffffff3g15/7g28/dfffffbff3ff9f",
  "ffffbdg32/"]

/-- Packed bitset 56 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask56 : Nat := sunMask% [
  "g290/77g101/7feg83/7g83/5g14/bg60/7g52/eg11/b7g61/3g95/3g17/bg11/eg17/dg59/cg74/cg92/d",
  "g14/bdg13/bg47/7g39/df5g21/dfdg38/5g83/9g35/dffdg20/dff7g62/dg17/dg20/5g11/bg149/eg41/",
  "dg95/efffdfeg21/5g35/dg29/5g16/ddg17/5g13/eg38/bg65/bg11/eg54/5g10/9ffffffffbg15/5g28/",
  "d7g10/b7ffffbg18/5f5g17/bg20/5g11/ag26/7g38/bff7ff9fffffeg11/dg62/7g17/7g65/3g11/6ffbf",
  "fbg20/eg101/bg176/bfffffffff7f6g33/7f7g27/7g10/bg24/7f7g11/bg26/67feffffffffeffffffffd",
  "g83/dg17/ag32/eg24/dg28/ddg34/9dg40/6g11/eg77/eg11/bffbg11/ag110/bfffffeg14/bg194/eg72",
  "/dffffeg54/dg35/5g29/5g67/bfffffffffdg10/eg24/dfdg26/77g16/bdffffeg12/7g13/bg17/bg45/7",
  "g28/ddg16/bdg31/b"]

/-- Packed bitset 57 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask57 : Nat := sunMask% [
  "g290/7g35/bg41/ag23/7g68/7g17/7g83/5g59/7g15/7f7g14/bg47/b7g307/dg101/cg23/dg14/bdfdg1",
  "1/bffffffffeffbg50/3g24/dfdg20/bdf9g29/bffffffff5ffbg14/7ff7g17/5g44/9g20/7g11/bg110/b",
  "g20/7g11/bg147/dfdg137/efffdg23/5feffffffffdfffffeg18/dg29/7g16/ddg17/5g13/eff3g35/bff",
  "fff6g35/2g90/5g19/bg15/5g28/d7g11/7fffffdg17/5f5g11/7fffffbg20/5g11/ag53/7g11/bfffffdg",
  "17/dg62/7g17/7g65/3g11/6ff9ff9g32/9g53/dg50/eg161/bfffffffff7fag27/7fffff7g29/7g10/bg2",
  "3/b7g13/bg26/67g10/afffffeg12/7g22/7g29/bg35/bffbg32/eg53/dg35/9dg52/efffffeg35/2g47/b",
  "ffbg11/2g326/affffffffbg63/dg16/bg41/ddg10/dg18/7fffff5g16/7g12/7g77/dg10/ag24/dg46/bd",
  "g49/bfffffffffdfbg27/7fffff7g28/dg11/bfffffbdg32/"]

/-- Packed bitset 58 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask58 : Nat := sunMask% [
  "g290/7g35/bg14/eg11/bg14/eg23/7ffeffffffffeg11/bffbg143/5g14/bg47/bg29/ag35/eg11/b7g43",
  "/7g20/bg29/bg68/dg11/bg11/eg23/eg53/cg38/9ffdg32/cg14/eg74/dg17/bdfdg11/bffffffffeffef",
  "fffffffeg11/bg14/bg14/bg24/dfdg20/bffbg38/5g83/9g35/dffdg20/dff7g35/bg14/ag11/dg17/dg1",
  "7/bff5g159/dfag11/bg35/cg93/dfeg21/5g35/dg29/7g16/ddg17/5g52/bg41/2g23/bg11/eg54/5g10/",
  "9g11/9g12/dg28/d7g10/b7ffffbg18/5f5g17/bg20/5ffeffffffffag11/bffeg11/7g26/7g11/3fffffd",
  "fffffeg11/dg80/3g95/bg32/dg41/dg35/bg176/bfffffffff7f6g35/7g27/7g10/bg23/bff7g38/6ffef",
  "fffffffeg14/cg26/7g50/dg17/ag23/effffffffcg24/dg28/dg35/9dg40/7g26/dg26/3g47/bff9g38/e",
  "g26/eg56/bfffffeg11/bffbg158/9dg34/ag11/dffdg11/3g45/dffffeg90/dg29/7g35/7g31/bfffffff",
  "ffdg10/ag11/bg12/df9g14/eg29/bfffffeg29/9dfbg11/bfffffffffdg64/dg17/bdg32/"]

/-- Packed bitset 59 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask59 : Nat := sunMask% [
  "g317/7g14/efffffeg14/7g14/eg11/7ff7ff7ff7ff7fffffeg62/6g17/3g17/6g11/ag29/afffffeg17/7",
  "g59/7ffbg12/3f7g14/3g17/33f7ffffffffbg17/37g31/eg32/bffeg23/bff3g17/3ffag187/9fffbg43/",
  "bfffag15/bfbg29/af9fbfbfffffeg13/dg18/39fffffffffbfffbffffffffeg20/bffbffbfffbg15/bfff",
  "fff3g11/7ff7fb2bffff7dfffbfbg15/bbdfbg29/bg20/9fffff7ff7ff9ffbg11/7ffffffffbg23/3g11/9",
  "g20/7g11/bfb77fbg37/bg17/bf7f7g35/bfffffffbabg16/37f7g11/bg145/bf9g33/bf9fffffffffbfff",
  "efff9g11/9fffffbfeg21/bfefffffffbg31/dfffdfdg21/df5feffffffffdfffff6fffffeffeg11/efdff",
  "ffffeg16/df7fffff7fffffffffdcdfeg13/d75g11/dfffbbg10/bfffeg11/efffffffbbfffffeffffbfff",
  "eg11/eg14/ag22/bg23/bbg41/d5g15/bfffbffbffbfffffffff1fffffffffbf9g16/d7f7fffffffbfffbf",
  "bfdg17/5f7fffffffffdf3g17/effffffffdg11/ag14/eg14/dfffffaffeg17/7ffeff6ffbfffffcffeg14",
  "/dg14/7ff7g34/bfffffb6ff7fffffffff3fffbf3f6fffffffbeffag14/77f7fffffffbg24/77f7g11/3ff",
  "bffbg11/ag20/8g10/dg15/efd9ffbfffffbffag11/dfffffafffffdffffdg17/dg161/bb7g23/7fefffff",
  "ffbfbg21/bf3fffffffffbbffag15/7fffff3fafbbbg21/bb7g13/bg15/bfffffffffd47g10/abffff6g12",
  "/7fffffffffbfbfff9abffff2g28/99bg33/bbbfbfffffffbg12/effeg19/b9ffbfffffffffbfffffffffb",
  "b9fbg14/dffffbaffag26/9dfbfffffffffdg15/bg24/effffbeffffbfffeg13/bbffbffbffaff2g20/6ff",
  "fffffbg17/bbffbg11/3g183/dfffffff7fdfffefdfffffff5f6g27/7fffffff6fdfdfefffdg15/dfdf7g4",
  "1/effffffff8dfffffffbffcffbfffbfffffbfeffffffffeffeg23/efffffffff9g16/bg12/dg15/bg23/b",
  "8dfffbfffffbcffffff7fff9f5fffffffff9adffffeg11/57g15/deg16/b1g42/dg10/adg10/bffffffdff",
  "fffdfffffbg28/abg10/b9g17/dg16/91fbfffffffbfbfbfffffffdddfffffffffb99fffbfff3fffffffff",
  "1fffff3fffdfdfbfdg17/ddff7fffff3f99bfbf9bdg32/"]

/-- Packed bitset 60 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask60 : Nat := sunMask% [
  "g380/7fffff7fffff7g246/7g34/77g10/bg17/37g64/bg47/7g335/7g89/7g11/7g23/bg59/7fffffbg47",
  "/7g46/b77g57/bg47/bbbg177/bg107/bg35/dfdg21/df5g39/dg31/7fffffffffdddg15/df5g11/dg172/",
  "d5g83/dg17/5g40/dg77/bfffffdg17/dg17/7g54/bfffff3g29/7g497/bfffffffffdd7g39/bfbg39/9db",
  "g33/bbbfffffffffbg36/bg12/bg33/bg30/9dg11/dg15/bg53/bbg40/bg17/bbg214/dfffffff5g29/7g1",
  "1/dfffffdg15/dfdg71/bfffffbg77/dg203/dfffffdg47/dg17/dg16/bbg11/bg41/bg52/bg33/"]

/-- Packed bitset 61 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask61 : Nat := sunMask% [
  "g317/7g35/7g32/7ff7ff7fffffeg62/eg17/7g17/7g41/efffffeg17/7g59/7ffbg12/7f7g32/37f7ffff",
  "ffffbg17/b7g64/bg47/3ffbg333/dg13/bffffffffeg65/7fffff3fffff7dg22/bdfbg29/bg26/7ff7ff9",
  "g14/7g32/3g11/9g20/7g11/bfffffbg59/7g35/bffffffffbg20/7g11/bg147/dg35/dg107/dg23/5feff",
  "ffffffdg54/7fffff7g10/cdfeg15/5g16/bg41/eg126/5g35/5g28/d7g17/dg17/5f7g11/7g17/effffff",
  "ffdg11/ag65/bfffffcffeg14/dg14/7g63/7g29/7g35/7g16/bffbg32/9g53/dfffffbg216/7feg33/7g2",
  "9/7fffff7fbffbg23/b7g13/bg26/77g10/afffffeg101/bffbg86/dfffffbffbg26/9dg52/efffffeg56/",
  "7g26/bffbg11/3g326/adfffffffbffdg60/dg16/bg53/cdg10/dg12/5g29/7g77/dg10/adg10/bffffffd",
  "fffffdg34/bg11/bdg49/bfffffffffdg10/ddg17/dg34/dffffffff3ffffffffbdg32/"]

/-- Packed bitset 62 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask62 : Nat := sunMask% [
  "g386/7fffff7fffffeg227/bg12/3g34/33g10/bg17/37g64/bg47/3g335/7g10/bg12/eg46/bg18/7ffff",
  "f6fffff7ffffbg17/bbg59/7fffffbg23/bg23/3g46/b7g58/bf7g45/bag17/77g159/bg35/bg71/bg37/d",
  "g23/5g10/dg11/eg23/eg24/7g10/cdg16/75g15/bg11/bg30/eg58/bg66/d5g35/5g11/dg16/d7g17/dg1",
  "7/5g40/dg11/ag35/ag29/bfffffcg17/dg78/3g29/7g35/7g81/dg59/dg163/7g59/7g29/7fffff7g29/7",
  "g29/bg11/7g10/abffffeg28/9bbg33/bfbg33/bbbfffffffffbg12/eg23/bg12/bfffffffffbb9g16/dff",
  "ffbag29/9dg27/bg24/effffbg30/bg34/bg17/bbg198/dg15/dfffffff5g29/7fffffffffdfdfffffdg15",
  "/dfdg52/adg10/eg12/bg47/dg45/bg23/baffffbg17/bg11/9ag18/7g88/edg17/dfffffdg35/bg11/9g4",
  "7/bg10/ddg11/bg17/dg34/dg11/dfffffbdg32/"]

/-- Packed bitset 63 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask63 : Nat := sunMask% [
  "g332/eg35/eg17/7fffff7fffffeg62/6g17/3g17/7g41/afffffeg17/7g59/7ffbg12/7f7g14/bg17/77f",
  "7ffffffffbg17/b7g64/bg47/7ffbg332/3bg13/bffffffffeg53/3g11/7ff7ff6fffff7dfffffbg16/bdf",
  "bg29/bg26/7ff7ffbg14/7g32/7g32/7g14/7ffbg59/7g35/bffffffffeg230/eg47/eg69/5feg14/eg54/",
  "7g10/cdg17/5g16/bg35/bfffffeg35/ag89/d5g19/bffbg12/1g28/d7f7g11/bfffdg17/5f7fffffffffd",
  "g19/effffffffdg11/ag14/eg41/7fffffeffbfffffcffeg14/dg17/7g41/6ff7fffffffffbfffffbf7g29",
  "/7g53/bg11/ag440/67g10/abffffeg12/7g22/7g30/bg34/bbfbg20/effeg20/bg12/bg28/dfffffeffbg",
  "26/9dfbfffffffffdg82/3g47/bffbg195/dg13/efffffffff7f7g27/7fffffff6fffdfefffdg17/df7g50",
  "/adfffffffbg15/bg64/bg12/dg173/dg10/edg17/dfffffdg47/9g17/dg16/bbfbg11/bg20/bbfffffff3",
  "fffffffff3g43/3ffbffbffbg33/"]

/-- Packed bitset 64 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask64 : Nat := sunMask% [
  "ffbg23/eg53/ag11/cg11/dfffffafffffcg11/cg161/7ffbffefaag14/effeg10/bfffbfbfffffeeg26/a",
  "faeffffffffefeefffffbff3fbaffefbeffefaeffffffffaffag10/ag10/cfcfffceeg11/efffffffff6ef",
  "fffff5g17/5g16/eg10/7fdfffffffff4fcfffeecg17/4fffffffffdffff37ffffafacfffcaeffbfffffdf",
  "fefffffffff7ffff1ff5ff9facg10/bg15/afacg16/bg11/bdffe6e6ffffffffa6g11/dg10/9fffffffbbg",
  "11/7g10/bfff1ff3ffbfbg27/bfbg17/bg15/7fb7g22/bg11/ecfffffag11/eg17/9ffffaag10/b1g17/5g",
  "10/efffffaaffffb8ffffacffffe6g11/6g158/3bf7ffecfdffffbbffffffffecg19/5ffbffbg10/b3g14/",
  "3fb7ffffffff7ef5ffeabfff79bdffeabfffefbdffffffffa8f1fffffffffcg22/9fffff5g12/7ffff7ff5",
  "ffffbg12/5g33/bfbfff3bbfffdbfffd9bdffffffffbff3fffffffff9bfff7ff7g11/cff9fffff5g17/bfb",
  "g17/b5g14/2fa6ffffffff4ffcffffafffdfffffefecff5ff7g22/afffbffbff9fb8ffffffffbg19/bfff9",
  "fbbg34/bcffffffffeffcg14/afbeg14/8ff8g17/bg21/dg11/ebfffffb9ffffb8g29/cfffffffffefefff",
  "ebag10/bdfffffcfffffffffdfdfffffffffdg11/efeg14/55feg10/efffdff7ffffeg29/e6fffffffff6f",
  "6g14/ecefff5ffeffffffffe4f7fffffffffcefff37ffffaaefffffefffbffffff6g11/7g40/2fefffffff",
  "ff77ffffeeefffb2g10/67g10/e6g11/aeg18/dffffffffd5g11/7bfff9fb9ff9fbbg28/bfffffffffd7f5",
  "ffffffff93b9fff9fdffd5b7fffffffff5f5fffffffff9bffffff7ffcfeeffffbeffbg19/afffffbfff9fb",
  "eg11/7g26/4fe6ffffffff1fffffeffeffdff7ffffffffcg17/3bffff8aeffff9eag21/affff1ff7ffbg14",
  "/3g32/efeffffefafff8g29/8efffffffff8cf8fffceaffdg18/eefff9ff9ffdg14/bg14/affdffffffffc",
  "efcffefefff9cfffffcefffddfdffffffff8cf8g164/efaafffaafffbffffff6f6fffffffff2eg23/b3g27",
  "/6eefffafaffbaffffeeeeffffe6ffffffffaff2fffffffffaafff77ffffeeefffffecffffffff66feffff",
  "fffffefffffffdg32/7ffeg20/77fffffffdff76eefffffffffefcg14/bbfbffcceffff9b9ff9fffffeffe",
  "fffffffffaafffdfbfff9ff8g10/bg15/bfafffffffffdeefffefabg26/99f9fffffffffcg17/dbdffbg19",
  "/bg12/dg26/3fbdg16/bbff3dfffffdbdff7fbfffffffffbff9fffffffffdfffffbf7fffdbeg14/edfeg14",
  "/3fbffffffeg10/b7g17/7ffffffff77feffebfeffffffffadfeff6ff6ffffffffb1f6fffffffff9bg10/b",
  "ag28/2afffbffbffbfaag10/bbg14/3fbeffffffff66feffefaeffffffffaeffff7faeffffffffeafaffff",
  "fffffabfff3bf7ff8ffcfffcecff9g18/eafffffb9ffdfbcg10/b3g27/ee6fffbbg15/cffcffffffffa0g1",
  "1/eeg161/aafffffffffdg11/eeffffffdffbffbg10/b9g14/efacffffffffeeeeffffffffbffaffbdbdff",
  "ecag10/8g11/9ffff3bf3ffefefffffebfffffffffeg11/bbfff3fb3g16/bg15/7fe7ffffffffeeefffffb",
  "bff3bbbffaebfff7aafffffffffaff7g10/af"]

/-- Packed bitset 65 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask65 : Nat := sunMask% [
  "g80/bg11/dg11/dfffffbfffffdg215/bg35/bg23/bg23/bg62/7g17/7g39/dg25/7fffffffffdg28/dg12",
  "/7ffffbff7g32/bffdg29/dfff7g10/b7g11/dg31/7g14/3ff3ffbg29/bg35/7ff7g71/dg17/dg17/5g47/",
  "7g158/3ff7g41/5ffbffbg11/3g14/7ff7ffffffff7g14/dg20/bff3g38/dg38/5g41/bffffffffdffdg50",
  "/5g38/7g14/bff7ffffffff5g11/dffffffffdff5ff7g26/bffbg38/bffbg62/bg17/bffbg17/bg41/bfff",
  "ff9g29/dg17/bg17/dg338/dg17/bffbffbffbg39/7f7ffffffff9ff9fff9fdfff5f7fffffffff7f7g17/7",
  "g44/bg44/7ffffffffbg14/7g26/3g62/bg41/bg83/dg71/dg314/77g22/7g20/dg65/dff77g28/bbfbfff",
  "ffffffbg34/bffbg38/dffffffffbg26/bbfbfffffffffdg55/dg26/3g20/bg11/dff7g11/bffbffffffff",
  "fdfffffff7g21/dg37/7g17/7fffffffff7g25/7g21/dg41/3g25/bg14/3g35/7g156/7g211/bg50/bffbf",
  "fbg18/bg16/3bg35/bffff3ff3g32/7ff7g17/bg26/bff7g12/"]

/-- Packed bitset 66 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask66 : Nat := sunMask% [
  "g290/7g77/eg11/eg11/7g11/eg11/bffbg125/eg17/5g38/dg23/dg29/ag35/eg11/bg44/7g20/bg29/bg",
  "35/7g44/bg11/eg23/ag29/7g23/cfffffeg17/7g158/bg14/bffffffffeg23/bffbg11/bg14/bg26/dg20",
  "/bffbg38/5g122/7g20/dg38/dg14/aff7ffffffffdg11/dg44/bg77/effffffffeg56/bg47/8g47/bg39/",
  "dg29/5g55/6fffffffff6g22/7g12/5g16/3g77/2g23/bbg10/eg24/bg28/d5g22/9g41/d7g10/b3g23/5f",
  "5g17/7g44/bffeg11/7g26/6g11/1ffffffffeg14/dg80/bg95/bg32/dg29/bg11/dg35/bff9g183/6f6ff",
  "fffffffag25/7g27/6fffffbfbffbafffffffeg14/bff3fffffffffafffff7g22/6efefffffffffeg65/7g",
  "10/76g13/dg15/bfbg20/effefffffffffeg52/defffffffbg26/99g11/cg55/dg26/3g35/7g11/bff9g38",
  "/effeg23/eg11/7g17/7g15/bg13/eff6g186/eg34/dffdg11/3g27/efffffbg16/eg12/1g197/eg10/bff",
  "bg11/bg14/effeffffffffeeg22/eg12/bg11/bffffbbfbg11/bfffffffffeg52/7ff7ffffffffeeffffff",
  "fbff7g11/7bg26/"]

/-- Packed bitset 67 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask67 : Nat := sunMask% [
  "g368/ag11/eg11/3g11/eg11/bg44/eg17/7g17/5g41/cfffffeg17/5g38/dg17/5ff7ffbffdg26/bg36/7",
  "g10/b7g11/dg31/7g14/5ff3ffbg29/bg35/7ff7g41/eg11/eg17/dfffffeg236/3bg13/bffffffffeg20/",
  "dffbffbg11/3g14/3g11/7efffffbffff7dfdffffffffeffdffffffffbdf9fffffffffcg28/dg17/7g101/",
  "7g23/5g38/7g14/ag11/4g11/dg11/5ff7g173/bg41/bfffff8g47/bg17/dg51/5feg14/dg48/7g22/5g12",
  "/4g11/cffffbg77/ag35/eg53/d5g19/bffbffbg38/d7g10/bffbfffffffff7f7fffffffff5f5fffffffff",
  "dg19/eg32/bffeg50/bffffffffeg14/dg32/eg21/affff7ff7g17/3g39/eg35/eg19/ag113/9g183/6fef",
  "ffffffffag25/3g27/6fffffbfbffbag13/effffffffbff3g14/77g22/66fefffffffffefffffffdg69/ef",
  "efffffffffefdg14/bbfbg20/effefffffffffeg10/bffbg38/defffffffbg26/99fbfffffffffcg55/dg2",
  "6/3g35/7g11/bff9fffffffffdg55/eg11/7g27/7g19/efffff6g170/3bg35/efffffff9fffffdg11/3g27",
  "/efffffbg28/b8g175/bfffffffffdg19/dffbffbg11/dg14/eg11/eg17/bg18/9g16/3bfbg11/bfffffff",
  "ffeg11/bffff7ff3g32/7g11/eefffffffbff3bfbffbfffff7g27/"]

/-- Packed bitset 68 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask68 : Nat := sunMask% [
  "g80/ag11/cg11/dg23/dg169/ebg14/effeg10/bfffbfffffffeeg26/afaeg17/bfffffeffffbfffffbfff",
  "ffffffbffbg10/ag10/efffffeeg12/efffffffff6fffffff5g17/5g16/eg24/cffffeeg17/5fffffffffd",
  "ffff3fffffbg11/bfffffdg17/1ffffffffdg26/bg217/eg36/9ffffaag11/3g17/7g10/efffffaafffffc",
  "ffffaeg17/7g158/bfffffefffffffbfffffffffeg20/dffbffbg26/bfbg15/efbffffffdffffbfffffbff",
  "fffffffbffbg32/bfffffdg12/7g12/bg46/bg12/bffffbbfffffffffbg12/9bfff7ff7g14/bfffff5g37/",
  "b5g14/2fb6ffffffff4fffffffbfffdffffffffeg28/bfffbfffffbfbbg28/bfff9ffbg44/eg56/bg21/dg",
  "11/ebffffff9ffffb8g29/efffffffffefffffebag10/bg16/dg11/dg148/37ffffabefffffefffbffffff",
  "7g11/7g40/2feg58/beg150/7ffffefffffffffbg19/afffffffffbfbeg11/7g26/dfefffffffffdffffff",
  "ffeg74/dg20/bg41/eg34/eg12/bg35/9g52/eg11/eg16/df9g164/efabffffffffbffffff6fefffffffff",
  "2eg23/b3g27/6effffbfbfffeffffffeeg14/bff3fffffffffaaffff7ffffefefffffefffffffff6ffeg17",
  "/dg69/7g29/bfbffeeeffffdffffbfffffeffefffffffffaafffdffffffffag10/bg27/dfefffefabg26/9",
  "9fbfffffffffcg17/dbg63/3g19/bbfffdg12/bfffffffffbff9g340/ag11/bg11/bg28/eeffffbbg28/bg",
  "11/eeg184/eg10/bffbg10/bbg14/effeffffffffeeeg17/bg16/bg11/bffff3bf3ffffefffffeg10/eg11",
  "/bbfff3ff3g16/bg15/7fefffffffffeeeg33/bff7g10/af"]

/-- Packed bitset 69 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask69 : Nat := sunMask% [
  "806034f0c2300240b126f23babeabf4cf775f1533f4050f0fa4030144138004034406032ffffff8140bcff",
  "ffffccfffe8be8f8f9c8fa15513f88ffb85d55750f42f944647480423f4ff0344fcf642f40f12f622aafea",
  "aaff7776ff66204f40f06f62220f40280f40206ff222ffffff8fc8afffffff4fff668fd8aaafc8a81f4162",
  "9ff9e81f53bf8f40f1cf4464cf446f7f7ff5f0ffa022ffa32f6faaa8cfa8fffffff37fa6604ff0eccfa864",
  "4fff206fe460cfa2ffffff214fac31dfff654ff6aaefaab8cfaa2f6fafaaffaa3b7fb3204ff37f5ff5a14f",
  "bf10602612c2fc1a40a177f66f98cfa87e6776f26a225040f0ffffff54446c104020f8c8baffffff11d93f",
  "39f571545f6e9ac8a8b8c8ab9ddda8b8f9a91951339054f176666e90412faf622fa2e222f240a1aaebaa88",
  "c8a8fcf77cf04264c040ffd95131ffffff824124c0f222ffffff89caac91d5f1c54f668ac8a8f8d9fa8543",
  "20ffffff9951718044f1c44464c0402g151/28d2f22242f3676efea8c8ff6c45f6f066f2f14ff2e841f224",
  "4ffaf151f36662f3ffffff2141fe31d5f3644ffeaec9faa8c8faffffffa8f9fab9f3ff2040f3ffc4f6b151",
  "ff44ef6445d66446c4e566e66ecccdef4ec574fcceecccccfc4ec664c4c46c44c46544c46fffffff45d46c",
  "55dd7555df77dfccedffffff66f766ccfdec5dd57544c4f54fc464c4c46f88ecac8ccaec8ac8a9eeefee8a",
  "c8f8fffffff8efa8cce8f8cfc8aa8cc8a88fc8a8c8caafffffff8bcaac99dfb9dddffffec8b8a8c8a98cc9",
  "a88ff9f8f9d9f9a8c8f9fcccec88c8af13f1b502c620ffffff23e22aaac8a84ef575f6c664cbeaf86ee666",
  "06c4280ac02073df3bffffff03ff2c13f5314fdf768ee8a8aec8e9f7c1208af9a89bd13102c5f14ec4f48f",
  "c06f54f46622f26246d4ef22ff2ebdd9bbdfd777ffffffdcdcfeeef2322ffa2a11d33762f622ffffff0fd0",
  "2e11f5b344df668ad8aaa8d8aa04d92688ffaf1bd133ffffff44d46680d02ffcefacfffffff64fa1ffffff",
  "f8cff8fc6f74f15f33f04ff0f9ff31fffffff04f2ff04f62fffffff9dfafffdf31f44f66ffffffffcfa8ff",
  "4f20f8ffa8f95f31f8fffff66f6ff46f2f00f1a400d3a18adda92273aa99dfb94c57f4f053a0405ff06851",
  "a0f451a8c4f1a06273f2ffffff4f53ac11d5b1c4ffe68ad9b8a8d9a8f451a888ffa81f51b1f051f1445def",
  "c655ef916424f2c6608ac4a1a2663ff9ddb9cc4575f04f28c446f0c9c42086cc2888cca8f1e422ffffff81",
  "442c91f531ffffff8accacb9ddb98c453699fdb99d55b18046f3eccefc84f52faaff66b2ef62b37ff3a26f",
  "6aaaffefee6f7ef37f73e26ff2fb6f66b66f6fa2ff66e2ef62ffffffa36feef3ff73e66ff6aaefeaaaefea",
  "e66f66ffffffbbfffba66ff3ee6f66e2ef6g145/00716400d3600251f1a2736affdde84c5574f053e04151",
  "f05851600f516f0051f0f1596affffff0f556cd1d5f1ccdfee8ad9f8afd9e8045f609df9f9fb597111f1f1",
  "445564c455fffffffff4e66ff64ff3f66a6afcc9eafc4576f44372f4c0f2fc4062f4447efc4063f54066ff",
  "fffff5446efdd573ffffffffc8eaffeaeaf55173fcffeefdd9fbfffffff44676f44f6f5f75ff55d77f5755",
  "g14/7f777ff5f77f55fdff5dd57f5ff57f55557f55557fffffff5d557fffffff555f7fdfdffffddfff7555",
  "g14/5555ffdfd57fd55fff006024f0ef218260a5a2672a99f9b94c6574f062284069f0c8602404702fffff",
  "ff406f22ffffff0160ac11f73f446ff69bfdb9aaeaaa54612f88f9f83ff3330060f144656490e02ffbf337",
  "2ae2226e66e72a633aafeaaa6e67fffbf3336a62f26a6622ffffff2a76226e6f26ffffff2be2aefffffffe",
  "6f66aafaabaaeaaa6f6322aafbba3b733f2a62f36e6667ae622f0f61a60fe3af2f6fa7af6fafefefee4f6f",
  "f4ff63f4cfe9fccfe9ac2f61ac8fe9ff5f61afffffff4f75fc1ff7b5ffffffffefaeafe9ac1f65b4aff9ae",
  "1f71b5g12/9f79bf00f02648c2f2024fa72fe32acacfaa4c4576f142a24040f2484022c444fe026022g12/",
  "01402e31df3b444f668acaaaffffff44456699f9bb3b7333f1d1f34444ff80402f13793511df319bd9bd77",
  "777f99dbb97f7777fffffff151ff7b7373355139ffffffdfd133ffffff1155ff11d5f1ffffff9bf9f9b9d9",
  "bd15ff3199ffbf3b73339159f155757791513f91713f9bdfbfd755ffb3f33f99d9bffffffff1733fd151ff",
  "f9f13f95517ff9533ff7733fffffff9f51ff91d53fd55f7f9bd9ffffddffffffff9df9bf9b51bf91f1ffd5",
  "5d7fd5557f406c2cffffff5355b1e3662aeffeaffffffff046284844f84c44f44f442840446444446g13/5",
  "5dd3164ff66cacca8ffffff444520c8ffacf95531c044f144446fc44f6fffffffcccfec8acaa9aeeaeb88c",
  "ea8cccffcffcba8c8caf8dfcab8dccaaf88caa8c8caaaffffffafcaac99dfb9cccfeeabcfa8a8caa88fcba",
  "f98fffa99dbb9f8caf9ecceecccdeeg145/2f60fcafcaf86f46fd6f676eafc8af6f477cff42286f40f86f4",
  "0286f446c2f4a28ff582affffff2f402c3ff5396f4f6eefc8f8ffffff2f4128aff9a8fff9b92f44fb7f777",
  "faf42ff4161a4ceceef42c1a3ffffffc9c8ae4c45f4f153b14042f2ffffffccc8fe4a40bf4040f6ffffff4",
  "140af59d5b9444fe6ffffffe8d8e84443b0ffffff5951b14440f1f464e4d040af"]

/-- Packed bitset 70 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask70 : Nat := sunMask% [
  "6034f0c2300240b122623aaaeabf4cf574f1533f4040f0f84030044038004030404032ffffff01403cffff",
  "ffcccffe8ac8b8a8c8b815513f88ffb85d55750f40f144447480403f0f60244fc6640f40f12f622aafeaaa",
  "6f6776ff42204f40f06f62220f40280f40206f6222ffffff8fc8afffffff4fff668fc8a8afc8a80f41208f",
  "f9a81f513f0f40f14f4464cf446f757ff5f0cfa022ffa12f6faaa8cfa8fffffff26fa2604ff0e8cfa8244f",
  "ff204fa0604fa2ffffff214fac31dfbf644fe6aaefaaa8cfa82f4fafa8ffa83b7fb3204ff1755ff5a04faf",
  "10602410c2f01240a176666e98cfa87e6776f262225040f0ffffff54446c104020d8c8aaffffff11513d11",
  "d531544f669ac8a8b8c8a89cc9a898f9a81951311040f176666690402faf622fa2e222f240a1aaeaaa88c8",
  "a8ccf574f04220c040ffd95131ffffff804020c0f022ffffff89c8ac91d5f1c44f668ac8a8a8c8f8844120",
  "ffffff9951318040f1c4446480402g151/20c2f22240f36666fea8c8ff6c45f6f042f2604ff26840f2244f",
  "fa3151f36262f2ffffff2140fe31d5f3644ff6aac8faa8c8faffffffa8f9fa3951ff2040f36f44f6b151ff",
  "44ef6444c66446c4e566e66eccccef4cc574fcceecccccfc4cc46444c46c44c46444c46fffffff45c46c55",
  "d57555df77ceccecffffff66e766ccfdec5dd57544c4f54fc464c4c46f88e8ac88caa88ac8a9eeeeee88c8",
  "f8fffffff8caa8c8c8f8cfc8a88cc8a88fc8a8c8c8afffffff89c8ac99ddb9dddffffac8a8a8c8a88cc9a8",
  "8ff9f899d9b988c8f9ccccec88c8af13f13502c220ffffff22e22a8ac8a84ec574f6c664cac8f86ee66606",
  "c02802c02053df33ffffff03cf2c13d53146cf668ac8a8aac8a8f6c1208af9a81bd13102c0f146c4f48fc0",
  "2f44f46622f22246d4e722ff2a99d9bb5dd577ffffffccdcfe6af22226f22a11d13362f222ffffff0fd02e",
  "11d53344df668ad8aaa8d8aa04d12288ffaf19d133ffffff44d46680d02ff8efacfffffff24fa1fffffff8",
  "cfa8fc4f74f15f31f04ff0f95f31fffffff04f2ff04f22fffffff9cfafffdf31f44f66ffffffffcfa8ff4f",
  "20f8ffa8f95f31f0fffff66f6ff04f2f0071a400d3a08ad9a92273aa99d9b94c55f4f053a0405ff04851a0",
  "f451a80051a06273f2ffffff0f51ac11d5b1445fe68ad9a8a8d9a8f451a088ffa81951b1f051f14455efc4",
  "55ef806424f0c6208244a1a2662f99ddb9cc4574f04620c044f0c8442084442888cca8c04422ffffff8144",
  "2c91d531ffffff8acca8b9ddb984452099fdb99955318044f1ccccec80f42fa26f66a2ef62b37ff3a26f6a",
  "aaefefee6f76f37f73e26ff2ea6f62a66f6fa26f62e26f62ffffffa36f6eb3ff73e66ff6aaefeaaaefeae6",
  "6f66ffffffbbfffba26ff3e66f66a26f6g145/00716400d3600251e122736affd9e84c5574f053604051f0",
  "4851600f516f0051f0f05162ffffff0f516c11d571ccdfee8ad9e8afd9e8045f6099f9f9f951711151f144",
  "5564c455fffffffff4c26ff64fe3f6626afcc8eafc4576f44262f440f2fc4062f4446ef44062f44062ffff",
  "fff5406ef5d573fffffffec8eafeeaeaf55173fcfdeefdd9fbfffffff44466f44f6f55757f55d77f5755g1",
  "4/7f777ff5577f5555ff5d557f55557f55557f55557fffffff55557fffffff555f7fdfddfffdddff55557g",
  "13/5555ff55557fd55f7f006024f0ef200260a122622a99f9b94c6574f062204060f048602004602ffffff",
  "f406f22ffffff01602c11f53f446ff69bf9b9aaeaaa04612f88f9f83b73330060f144646480602f3b73372",
  "ae2226e66e72a622aaaeaaa6e677ffb73336a62f26a6222ffffff2a62226a6f22ffffff2b622effffff6e6",
  "f66aaeaaaaaeaaa2e6322aafbaa3b733f2a62f36e6666aa622f0f61a40fe3af0f6fa52f63aeefefee4f65f",
  "4ff63f4cfe9fccfe9ac0f61ac8fe9ff4f61afffffff4f65ec1ff5b5ffffffafebaeafe9ac0f61a48ff9ac1",
  "f71b5g12/9f71bf00602600c2f2024fa32f622a88cfaa4c4576f042224040f24840224444fe004022g12/0",
  "1402e11d533444f668ac8aaffffff44456699f9bb3b7333f151f34444ff80402f11713511d3319bd9b9777",
  "77f99d9b97f7777ffffff5151ff7b7333155139ffffff5f5133ffffff1151fd11d5f1ffffff9bd9b9b9d9b",
  "9155f3199ffbf3b73331151f155557591513f91713f99dbbfd755ffb3733f99d9bffffffff1533fd151ffd",
  "9513f95513f91513ff3733fffffff9f51ff91d53fd55f7f9bd9bffdddffffffff99f9bf99513f9151ffd55",
  "57fd5557f406424ffffff5355b162662aeaeeaffffffff046204044f04844f04f442840442044446g13/51",
  "d53144ff66cacca8ffffff444520c8fda85955314044f144446fc44f6fffffffccceec8acaa9aaeaaa88ca",
  "a8cccffcffcaa8c8caf8cfcaa88ccaaf88caa8c8caaaffffff89caac99dfb9cccfee8acaa8a8caa88ccbaf",
  "88fbf899dbb9f8caf9ccceecccceeg145/2f60fcafcaf86f44ed6f666eafc8af6f457cff42286f40f86f40",
  "286f446c2f40286f402affffff2f402c3fd5396f4f6eafc8f8ffffff2f4128aff9a8bfd9b92f40f97f777f",
  "af40ff4060a4ccceef4240a1ffffffc8c8a84c45f4f153b14040f0ffffffccc8f84040af4040f2ffffff41",
  "40af51d5b1444fe6ffffffe8c8a84441a0ffffff5951b14040f1f444e4c040af"]

/-- Packed bitset 71 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask71 : Nat := sunMask% [
  "6034f0c2300240b126f23babeabf4cf775f1533f4050f0fa4030144138004034406032ffffff01403cffff",
  "ffccfffe8be8f8f9c8fa15513f88ffb85d55750f42f144647480423f0ff0344fcf642f40f12f622aafeaaa",
  "ff7776ff66204f40f06f62220f40280f40206ff222ffffff8fc8afffffff4fff668fd8aaafc8a81f41629f",
  "f9e81f533f0f40f14f4464cf446f7f7ff5f0ffa022ffa32f6faaa8cfa8fffffff37fa6604ff0eccfa8244f",
  "ff206fe4604fa2ffffff214fac31dfff654ff6aaefaab8cfaa2f6fafaaffaa3b7fb3204ff37f5ff5a14fbf",
  "10602612c2f41240a177f66f98cfa87e6776f262225040f0ffffff54446c104020f8c8baffffff11513f31",
  "f571545f669ac8a8b8c8ab9ddda8b8f9a91951331054f176666690412faf622fa2e222f240a1aaebaa88c8",
  "a8fcf774f04264c040ffd95131ffffff824124c0f222ffffff89caac91d5f1c54f668ac8a8f8d9fa854320",
  "ffffff9951718044f1c4446480402g151/20d2f22242f36766fea8c8ff6c45f6f066f2f14ff26841f2244f",
  "faf151f36662f3ffffff2141fe31d5f3644ff6aec9faa8c8faffffffa8f9fa39f3ff2040f3ff44f6b151ff",
  "44ef6445d66446c4e566e66ecccdef4ec574fcceecccccfc4ec66444c46c44c46544c46fffffff45d46c55",
  "d57555df77dfccedffffff66f766ccfdec5dd57544c4f54fc464c4c46f88ecac88caec8ac8a9eeefee8ac8",
  "f8fffffff8efa8cce8f8cfc8aa8cc8a88fc8a8c8caafffffff8bcaac99dfb9dddffffec8b8a8c8a98cc9a8",
  "8ff9f8f9d9f9a8c8f9fcccec88c8af13f13502c620ffffff23e22aaac8a84ef575f6c664cbeaf86ee66606",
  "c42802c02073df33ffffff03ff2c13f5314fdf768ee8a8aec8e9f7c1208af9a81bd13102c5f146c4f48fc0",
  "6f54f46622f26246d4ef22ff2ebdd9bb5fd777ffffffdcdcfe6ef2322ff22a11d33762f622ffffff0fd02e",
  "11f53344df668ad8aaa8d8aa04d12688ffaf1bd133ffffff44d46680d02ff8efacfffffff24fa1fffffff8",
  "cff8fc6f74f15f33f04ff0f9ff31fffffff04f2ff04f62fffffff9dfafffdf31f44f66ffffffffcfa8ff4f",
  "20f8ffa8f95f31f0fffff66f6ff46f2f00f1a400d3a18adda92273aa99dfb94c57f4f053a0405ff06851a0",
  "f451a804f1a06273f2ffffff0f53ac11d5b144ffe68ad9b8a8d9a8f451a088ffa81f51b1f051f14455efc6",
  "55ef916424f2c6608244a1a2663ff9ddb9cc4575f04f20c446f0c9442086442888cca8f16422ffffff8144",
  "2c91f531ffffff8accacb9ddb984453699fdb99d55318046f3eccefc84f52fa2ff66b2ef62b37ff3a26f6a",
  "aaffefee6f76f37f73e26ff2fb6f66b66f6fa2ff66e26f62ffffffa36f6eb3ff73e66ff6aaefeaaaefeae6",
  "6f66ffffffbbfffba66ff3e66f66a26f6g145/00716400d3600251f122736affdde84c5574f053604151f0",
  "5851600f516f0051f0f15162ffffff0f556c11d571ccdfee8ad9f8afd9e8045f609df9f9fb517111f1f144",
  "5564c455fffffffff4e66ff64ff3f6626afcc9eafc4576f44372f440f2fc4062f4447ef44063f54066ffff",
  "fff5446ef5d573ffffffffc8eaffeaeaf55173fcffeefdd9fbfffffff44676f44f6f5f75ff55d77f5755g1",
  "4/7f777ff5f77f5575ff5d557f5ff57f55557f55557fffffff55557fffffff555f7fdfdffffddfff75557g",
  "13/5555ff5f557fd55fff006024f0ef210260a522672a99f9b94c6574f062204061f048602404702ffffff",
  "f406f22ffffff01602c11f73f446ff69bfdb9aaeaaa14612f88f9f83ff3330060f144656490602ffbf3372",
  "ae2226e66e72a633aafeaaa6e677ffbf3336a62f26a6622ffffff2a76226e6f26ffffff2b622efffffffe6",
  "f66aafaabaaeaaa2f6322aafbba3b733f2a62f36e6667ae622f0f61a60fe3af2f6fa72f6fafefefee4f67f",
  "4ff63f4cfe9fccfe9ac2f61ac8fe9ff5f61afffffff4f75fc1ff7b5ffffffffefaeafe9ac1f65b4aff9ae1",
  "f71b5g12/9f71bf00f02600c2f2024fa72f632a8acfaa4c4576f142224040f24840224444fe026022g12/0",
  "1402e31df33444f668acaaaffffff44456699f9bb3b7333f151f34444ff80402f13713511df319bd9bd777",
  "77f99dbb97f7777fffffff151ff7b7373355139ffffff5f5133ffffff1155ff11d5f1ffffff9bf9f9b9d9b",
  "d15ff3199ffbf3b73331151f155757791513f91713f9bdfbfd755ffb3733f99d9bffffffff1733fd151fff",
  "9f13f95517ff1533ff7733fffffff9f51ff91d53fd55f7f9bd9ffffddffffffff9df9bf9b513f91f1ffd55",
  "57fd5557f406424ffffff5355b163662aeffeaffffffff046204044f04c44f44f442840446444446g13/55",
  "d53164ff66cacca8ffffff444520c8ffacf955314044f144446fc44f6fffffffcccfec8acaa9aeeaeb88ce",
  "a8cccffcffcba8c8caf8dfcab89ccaaf88caa8c8caaaffffffafcaac99dfb9cccfeeabcfa8a8caa88fcbaf",
  "98fffa99dbb9f8caf9ecceecccdeeg145/2f60fcafcaf86f46fd6f676eafc8af6f477cff42286f40f86f40",
  "286f446c2f4228ff502affffff2f402c3ff5396f4f6eafc8f8ffffff2f4128aff9a8fff9b92f44fb7f777f",
  "af42ff4161a4ceceef4241a3ffffffc9c8ae4c45f4f153b14042f2ffffffccc8fe4240bf4040f6ffffff41",
  "40af51d5b1444fe6ffffffe8d8e84443b0ffffff5951b14440f1f464e4d040af"]

/-- Packed bitset 72 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask72 : Nat := sunMask% [
  "feeffffeeg10/eg10/dffffdffdfffdcddfdffffffddfdg21/dcdfdffffffdg12/dcdffddfdffdcfffdfdd",
  "dffffdffdddedfffcffff6ffff7ffffff7f7fff7fffeg12/7ff6ffdfffdfdffffff7ffdfffffff5g15/def",
  "ffffff7fffe7efdfffefcdfd7ffde7fffdfdff5ffffffdf7ef4fe5fffdg14/7fffff7f6feg15/7fe7efdff",
  "defefedfffffff46ff5fccg10/54ffd75ffffff5ff7fffffffcdfffffffffeeffeffffffff7dff77f5ffde",
  "54fffffe6fffeeeffff77fffff6eg12/7fe6ff7f6fef7ffffffd7f5fff666f7fccg10/5ddfffdf5ffdfffe",
  "fdecfeffcecffddfdeffffdeffd55fffddff7fffffffd5dg296/eefeffffffff776effffffff7ff7f7fe67",
  "f7f77ff7efe7ff77g12/67f7g12/77ffffefefffeeefffeeeeffffffffeg12/7f7f7fff6f7g18/7ff7ffff",
  "eeffffffff5ef5ffffffffccfcff7fe6ffd5f5fffee6fff4eg10/dd4ff7fddff5fffffdfefffffffff66g1",
  "0/7fd7g14/ecfeffffefeffeeg11/eg16/cefedfcfffdcfefefffffffffdffdfcg12/cfeddddffddfdffff",
  "fcg10/cffedcg12/dffffffefefeccfef7ff7f7ffefffffffff77e7efffffff4efdf5fec7e5dffffd6fe7e",
  "7f7f5fffee5f5ffdg14/d77f7ff4fdff7ceefffeecdfff7f5efeffdedffdffff7ffff4fc7f5ffffff7ff6e",
  "7fefffffff7ff76ffefffffffdff7f7ffffffdcdcfffff7f7g13/6f7f7ffffffffdfff5ff5ffffffe7ffff",
  "fffcdcff77fff7ffffff7fd5ffffffff7fd5eff4dceffeefefffffffff7g23/7ff7fd5ff5fffff5fffffff",
  "cdffffc4ff7fffffffddfefffffffff4fe7ffffffffcffdffffedfcffedff5ffffdffffff6fefff7ffffef",
  "ffffeg11/effeg14/ddfeffcdffdfffdeffffffffcfdfdg14/dffdg10/effefffffcdffffcfdedfeffffff",
  "fdfffdfffdfdddfffedfefffefeffefefffffffffeeeg11/dfffeeffffefeffffecfffffdfffeccg16/eee",
  "ffffdfffffffffeceeffffffffefffffffdg16/cefffefdffeefffffeg12/7fefffffffefffffff7ff7e67",
  "ff7ff7ff7f7fffff6fffffeg11/7fffff7ffffef7ff7eeffefefffffe6ffe7g13/7fff7ff7ff7efffeg145",
  "/7ff7f7g24/5df5f7fddffff5fff7fff5f7ffffffffd5fff5ddg10/ddffddddffffffffdfdfffffffffd5f",
  "ff7dfffffffddfffdf5f7f7f7f7g20/7ffff66feffffffffefff7fceffff7ffffff6fe7fffffffc4ff7g16",
  "/efffdg17/eg28/54ffffccfeg40/7ffddfdff5ff5ff5ff7fffdf5fffdfdfffffffffdf5ffffffff5fffff",
  "dffffffdffff7ff5g17/dffdff5fffdg18/7g15/5df5f5ffffff75fdf5ff7ff755f5fffffffff7fff7g18/",
  "dg17/5ff5ffddfdfdfffffffdfdfffffffff5fdg148/7g11/7fffff6feg12/5ffe7f7fffdfdfffffffff5g",
  "10/edg35/dfdfff5f5fffffffffdg17/dg10/eeg10/efeffffffffdfdffffffeffdfcffffeceffdffffffe",
  "g16/ddfefffffffffdfffffeeeffffffff5fdeffdg11/5ddfff5ccfffdddff7f7g15/7f77ffffffff7ff7g",
  "11/5g11/dg28/d7fdg17/d5ffffddfffff7f77ffffddfd7f77ffffddg17/7fffff7g15/df7ffd775fffff5",
  "ffd5fffffd77fff77g11/7ffffff7ffdf7g34/dfffff77ffffdfdfffeeg11/77fff766g15/e77fffc54fdf",
  "f64fdfffdfff4f4fdfdfdg15/5dffdfffffffecefffffffff6f5fdfcfffdfdd5fff5dffdfd44g39/dg10/c",
  "fdfffdfffffddg11/dcg21/cfcfffefffffedefffffffffdffffffdfffffdffffedcffffddg167/effffff",
  "fffefffffffefffffffffefeeg10/eeg17/effffffffefeg47/eeff6fffe7eefeg20/6efff7fffff76efef",
  "7g13/efefffeg11/7feef7g23/77fff7ffffff7ffffff7fff7f7fee7f6ffef"]

/-- Packed bitset 73 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask73 : Nat := sunMask% [
  "feeffffeeg10/eg10/dffffdfddfffdcddfdffffffddfdg21/dcdfdffffffdg12/dcdffddfdffdcfffdfdd",
  "dffffdffdddedfffcffff6ffff7ffffff7f7fff7fffeg12/7ff6ff5fffdf5ffffff7ffdfffffff5g15/def",
  "ffffff7fffe7efdfffefcdfd7ffde7fffdfdff5ffffffdf7ef4fe5fffdg14/7fffff7f6feg15/7fe7efdff",
  "defefedfffffff46ff5fccg10/54ffd75ffffff5ff7fffffffcdfffffffffeeffeffffffff5dff77f5ff5e",
  "54fffff66fffeeeffff77fff7f6eg10/7f7fe6ff7f6f6f7ffffffd5f5fff666f7fccg10/5ddfffdf5ffdff",
  "fefdecfeffcecffddfdeffffdeffd55fff5dff7fffffff55dg296/eefeffffffff776effffffff7ff7f7fe",
  "67f7f77ff7ef67ff77g12/67f7g12/77ffffefefffeeefffeeeeffffffffeffffffff7fff7f7f7fff6f7g1",
  "8/7ff7ffffeeffffffff5ef5ffffffffccfcff7fe6ffd5f5fff6e6fff4eg10/5d4ff5fddff5fffffdfefff",
  "ffffff66f7ffffffff7fd7g14/ecfeffffefeffeeg11/eg16/cefedfcfffdcfefefffffffffdffdfcg12/c",
  "feddddffddfdfffffcg10/cffedcg12/dffffffefefeccfef7ff7f7ffefffffffff77e7efffffff4ef5f5f",
  "ec7e5dffffd6fe7e7f7f5fffec5f5f7dg10/7fffd77f7ff4fdff7ceefffeecdfff7f5efcffdedffdffff7f",
  "ff74fc7f5ffffff7ff6e7feffff7ff7ff76ffefffffffdff7f7ffffffdcdcfffff7f7g13/6f7f7ffffffff",
  "dfff5ff5ffffffe7fffffffcdcff55fff7ffffff7fd5ffffffff5fd5eff4dceffeefefffffffff7g23/7ff",
  "7fd5ff5fffff5fffffffcdffffc4ff7fffffffddfefffffffff4fe7ffffffffcffdffffedfcffedfd5ffff",
  "dffffff6fefff7ffffefffffeg11/effeg14/ddfeffcdffdfffdeffffffffcfdfdg14/dffdg10/effeffff",
  "fcdffffcfdedfcfffffffdfffdfffdfdddfffedfefffefeffefefffffffffeeeg11/dfffecffffefeffffe",
  "cfffffdfffeccg16/eeeffffdfffffffffeceeffffffffefffffffdg16/cefffefdffeefff7feg12/7feff",
  "fffffefffffff7ff7e67ff7ff7ff7f7fffff6fffffeg11/7fffff7ffffef7ff7eeffefefffffe6ffe7g13/",
  "7fff7ff7ff7efffeg145/7ff7f7g13/7g10/5df5f7fddffff5fff7fff5f7ffffffffd5fff5ddg10/ddffdd",
  "ddffffffffdfdfffffffff55fff7dfffffffddfff5f5f777f7f7g20/7ffff66feffffffffcfff7fccffff5",
  "fff7ff6fe7fffffffc4ff7g16/efffdg17/eg28/54ff7fccfeg40/7ffddfdff5ff5ff5ff7fffdf5fffdfdf",
  "ffffffffdf5ffffffff5fffffdffffffdffff7ff5g15/dfdffdff5fffdg18/7g15/5df5f5ffffff55fdf5f",
  "f7ff755f5fffffffff77ff7g18/dg17/55f5ffddfdfdfffffff5f5fffffffff5fdg148/77g10/7fffff6fe",
  "g12/5ff67f7fffdfdfffffffff5g10/edg35/dfdfff5f5fffffffffdg17/dg10/eeg10/efeffffffffdfdf",
  "fffffeffddcffffeceff5ffffffeg16/ddfefffffffffdfffffeeeffffffff5fdeffdg11/5ddfff5ccfff5",
  "ddff7f7g15/7f77ffffffff7ff7g11/5g11/dg26/5fd7fdffffffdg10/d5ffffddfffff7f77ffffddfd7f7",
  "7ffffddfffff7g11/7fff7f7g15/d77ffd575fffff5ffd5fffffd77fff777g10/7ffff7f7ffdf7fffdg30/",
  "dfffff77ffffdfdfffeeg11/77fff766g15/e77fffc54fdff64fdfff5fff4f4fdfdfdg15/5dffdfffffffe",
  "cefffffffff4f5fdfcfffdfd55fff5dffdf544g39/dg10/cfdfffdfffffddg11/dcg21/cfcfffefffffede",
  "fffffffffddfffffdfffffdffffedcffffddg167/efffffffffefffffffefffffffffefeeg10/eeg17/eff",
  "ffffffefeg47/eeff6fffe7eefeff7g17/6efff7fffff766fef7g13/efefffeg11/7feef7g23/77fff7fff",
  "fff7ffffff7fff7f7fee7f6ffef"]

/-- Packed bitset 74 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask74 : Nat := sunMask% [
  "ffeffffeeg10/eg23/eg60/eg10/eg28/eg37/eg43/eg11/efeg15/eg19/eg31/eg27/efefeg14/eeg11/e",
  "g22/eg36/efffffeefffeeeg11/eg21/efeg21/eeg25/effeffeffeeg336/eg10/eeg16/eg11/eg47/efff",
  "ffeeg29/eg154/efeffeeg11/eg16/eefeffeg23/eg12/efeg26/effeg27/efefffffffffeg11/eg10/eff",
  "ffffefefffffffefefeg37/efffffeeeffffeeg13/eg13/eg30/eg23/efeg57/efeg35/eg70/eg23/eg339",
  "/eg95/efffefefffffefffeg29/eg309/eg17/eg13/eg29/eg21/eg35/efeg453/eg17/eg29/eg508/eeg1",
  "7/eeg15/efffffffeffffeeg47/efffffffffeg25/eg104/efffffeg29/eg206/eg29/eg69/eg22/eeg11/",
  "eg23/eg76/"]

/-- Packed bitset 75 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask75 : Nat := sunMask% [
  "g144/7ffff7ffffff7f7fff7g16/7fffffdg23/5g24/7ffff7eg11/7ffff7ffffffff7fffffffffefffe5g",
  "26/6g19/e7ffffffffefedffffffffeffdffdg11/6ffdg11/7ffffffffdg26/7fffffdff4fffffe6ffffee",
  "fffff7fffff6g13/7fffff7fffff7fffffffff5fffffef7ffcg11/ddfffff5ffdfffffdfffefffecffdfff",
  "fffffdefff57ffffdff7ffffffff7g297/eg11/7f6fffffffff7ff7f7fff7f7ff7ff7efefff7g13/67f7g1",
  "2/7fffffffefffefffffefeg26/7fff7f7g18/7g29/efffff7fefffdfffffffefffffeg15/7fdfff5fffff",
  "dfeg21/7fdg23/efefffeg11/eg19/edffffffcfefefffffffffdffdg14/dffddfdffddfdfffffcg14/deg",
  "21/efffcfef7g17/7ff7g17/7ffffffff7ffffffff7g26/7ff7ff7g41/7ff7g23/7ff7g11/dff7f7g33/7f",
  "7g12/5ff7g17/cff7ffff7ffffff7ff5ffffffff7ff7efffffefffeg11/7g29/7ff7fffffdffffffffdfff",
  "ff4ff7ffffffffdg11/cg11/cffdfffffdfffffdffdg17/7g66/dg16/dg23/dg18/dg16/dg167/7fffffff",
  "ffeg10/7efffffff7g39/ef7fffffffffeg10/7g17/7fffff7ffffeg178/5g29/dfffffdg14/dg11/dg11/",
  "dg14/dfffffdg28/7fffff6g14/7g16/efffffffffeg19/eg57/efeg40/7ffffffff5fffff5ff7fffffdff",
  "fffdg11/5ffffffff5g17/7g20/dffdff5g22/7g20/5ffffff7ffff7ff7fff5g16/7g18/dg17/5g10/dg18",
  "2/7fffff6g18/7f7g15/5g10/edg37/dfffff5g174/7f7g15/7f7g36/dg28/dg21/5g11/7fffffffdg11/d",
  "g18/7fffff7g23/7g41/7ffdg55/eg11/77ffff66g17/7ffff77ffff7ffdfffdfffffcfdfffdg16/dffdff",
  "fffffffeg19/dffddffffdffdfff5g56/dg19/dg21/dfcg11/eg203/eg29/eg12/eg17/eg10/eg47/effff",
  "ffff7g29/7fffff7g40/eg30/7g22/efffffff"]

/-- Packed bitset 76 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask76 : Nat := sunMask% [
  "feeffffeeg26/dffffffffdffdg55/dcffffdfffffcfffdffdg21/6ffff7ffffff7f7fff7fffeg12/7g29/",
  "7g16/eg11/efefffffefefff7fffefffffffff7fffffffffef7fe7g24/7f6feg18/7ffffffefefeg14/eeg",
  "10/7eg11/7ff7fffffffeg10/eeffeg13/7f7fffef6fffffe6fffeeeffff77fffff6eg12/7fffffff7fff7",
  "g13/7fff7fccg10/ddffffdf5ffdffffffeffeffcecffddg12/77g16/5dg296/eg11/7f6fffffffff7ff7f",
  "7fff7f7ff7ff7efeg17/67f7g12/7fffffefffffefeg36/7f7g152/efeg32/cffedfdfffdcfffeffffffff",
  "fdffdfeg16/dddffddfdfffffeg10/cffedcg21/efefcfef7ff7g14/77f7g17/7f7ffffff7ff7f7g11/7g1",
  "8/7fffff7ffff7g13/7g41/eg10/77g13/7f7ffffffdffdg21/7f7f7g15/7fffffff7fffffffdfcfff7fff",
  "7ffffff7ff5ffffffff7ff5fffffcffffeg38/7fffff5fffff5g14/cff7g20/cg20/dfffffdffdg22/efff",
  "ffeg11/eg20/efffdffdffffeg12/dg14/dffdg10/effefffffefffffeffedfeg18/dfffffdfeg165/7feg",
  "18/7fffff7ff7ff7g38/7fffffffffefffffefffe7g20/7ff7efffeg176/df5fffdfffffdfffffff5g17/d",
  "g14/ddg22/d5ffffdffffffffdg34/7fffff6g14/7g16/eg12/7g16/efffdg17/eg29/5fffffcfeg40/7ff",
  "dfffff5g20/dg11/5ffffffff7g17/7g23/dff5g22/7g15/7ff5f5ffffff7dfdf5g19/7fff7g18/dg17/5f",
  "ffffddfdfdg21/dg166/6feg12/5fff7f7fffdfdg20/edg37/dfffff5g176/7g15/7f77g64/d7fdg17/d5f",
  "fffddfffff7f7fffffffff7f77ffffddg17/7fffff7g15/dfffff7f5fffff5fffffffffdg25/7ffdg42/7f",
  "ffffffdfffeeg11/77fff766g15/ef7ffffddfdff74fdfffffff7g23/5dffdfffffffffefffffffff6ffff",
  "fefffdfdd5fffffffffd56g39/dg10/dfdfffdg18/dcg33/edefffffffffdffffffdg10/eddfffffdg167/",
  "eg29/eeg29/eg10/eg47/eeffefffe7eefeg20/6efff7fffff77ffff7g19/eg11/7feef7g23/77fff7ffff",
  "ff7g12/7feefffffef"]

/-- Packed bitset 77 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask77 : Nat := sunMask% [
  "g144/eg95/eg35/eg59/efefefffffffffeg17/eg59/efffffefffffeg59/eg31/efffeg333/eg41/efeg1",
  "7/eg23/efffefffffffefffffffffeg71/efffffffeg11/efffffeg83/eg31/efffffffefefeg27/efeg15",
  "/eg15/eg25/efeg31/eg17/efeg11/eg27/efffffefefffffefffffffffeg17/eg15/eg89/eg47/efffffe",
  "g63/eg13/efffffffffefeg367/eg11/eg47/eg51/eg339/efefffffffffeg19/eg57/efeg501/eg83/eg4",
  "1/eg11/eg35/eg383/eg411/eg17/efeg41/eg47/eg147/"]

/-- Packed bitset 78 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask78 : Nat := sunMask% [
  "g144/7ffff7ffffff7ffff56g16/7ffffecffffff6fffeeffffff7fffe4g16/efffffff5ffff7cffffefff",
  "ffcg12/5fffffdfffffcfffeccfffffff7ff7g14/effeg16/e6ffffffffcfedffffffffefecg14/6ffcg20",
  "/dffeg10/efff7ff7ff7ff7ff7ffdffdfffffefffdfdffffff7f7fff6g19/6g12/dff5fdg20/ddfffff5f5",
  "df7ffffffffdg15/dfddf57f7df7fffffffffdfddg296/efdfff7f57f76f6ffeg17/effffffef4ffe7f5ff",
  "fffddf7g18/7fdff7ffefffefddfeg15/dfffff7ffff55f7ffeffeffddffffffffdfffff7fd7fdg22/ecff",
  "ffff4fcfecdffffdg21/eef5fdfff5fffffffceedg16/eddfdfffdfd7fdffffffdfceefffffffefdfeffff",
  "fffeg21/ecffffffcfdfeeffdfffffdfecg14/dffddffffddfffffffdffdffdg17/dg13/eccfdfeffff7ff",
  "ffeeeg10/6g17/7efffffffffefeg34/7g10/eeffffeeg12/effff7fffff7ffffeg12/6e6effeefdfd7g14",
  "/dg31/dff7g14/d4eedff5f7dg13/dcfeg12/dff5f7ffffffefffefcfdcefffefefffffffff5ff5g14/6g2",
  "0/dffffffffcfeg15/dfffffdffdff6fefffffffffcffcg10/efffdffdffffffff7fefffefeg147/6ff6ff",
  "ffffdfd7f7ef67ffffffffcf4fffffffeeffffffefeffedfddffffcceeg14/eeeeg14/cceg22/7f7df77f7",
  "efeffecffdeg11/efff7fffef6ffeffffffef6g17/6feeg10/eeg14/6feeg20/effeg20/7fffff6feeefef",
  "eg151/dfdfff7f77f7ff77g10/5ff7fffffdffffff5f5fffff55fffffff5g14/5dfdg12/dfddfdg20/5df5",
  "fff5f5ffffffdfddg16/7fffff6g11/6g17/6fefffffffffefeg39/eg29/efffffefefffffffffdfffff5g",
  "24/7ffffffffdfdfff5ff5ff7fddg16/55ffffffff5f7g11/dg21/dfddffdfdfffdfdfffef76e6ffffefff",
  "77f7ff77g10/6ff6fff7ffffffffef6fee7f77g22/66effff7ffefeg47/eefffff7f7efeeff7f77f7eff7f",
  "effffffeffffffff7f7ffffff6fffeg27/e6eeg10/eg10/efeffffffefffffff77ffff7g21/cfefef7ffff",
  "fef6fffffffff4f6ffefff7fcffffffcfefecfff5fdg20/75fcg38/77g14/dg149/7f7fffffffffdfdffd7",
  "f7g11/7g21/7ffdfdg24/dfddfdffffffdffdfdffddfdg20/5dfddf7fffdfddffff77ffdfffffff77fffff",
  "7g35/dg22/7fffdff5ffdg26/dffff77g10/7fffdffdg194/dfdg30/effdfffffdfeg12/eg14/dg13/cg15",
  "5/6ffeffeefffff7ffff67feffffffff6ffffff7efffffffff6feefffffffffeeeg21/7ffff6fefffeefeg",
  "26/77ffff7fffffeeg10/dfeg21/4ff6fff7f5g14/dfffffddg16/45effff7ffff6fe7ffffffffddfcg14/",
  "75f5ff75fdffffefffcfff"]

/-- Packed bitset 79 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask79 : Nat := sunMask% [
  "g144/7ffff7ffffff7fffff6g16/7ffffecg10/eg12/4g24/7ffff7eg23/7g11/efffedg26/eg19/e7ffff",
  "ffffcfedffffffffeffcg14/6ffcg20/dffeg10/efff7ffffffff7fffffdffdfffffeg12/7fffff6g19/6g",
  "15/5fdg20/ddfffff5fddg10/dg15/dfddf57g314/efffff7f57ff6f6ffeg17/effffffffcfff7f5fffffd",
  "df7g18/7fdfffffefffefdffeg15/dg13/7fffffeffdg15/7fdg35/cfefdg26/eef7fdg11/deg20/dfdg17",
  "/cfeg19/eg21/ecffffffffdfefffdfffffdffdg14/dffddfffffdfffffffdg37/ecffdfeg22/7g17/7g47",
  "/7g59/6e7fffeffdfd7g14/dg31/dff7g14/dffedff5ffdg13/dcg17/5g12/efffdfefffefefffffffff5g",
  "38/dffffffffdg17/dfffffdffdffefefffffffffcffcg10/efffdg13/eg153/6g11/d7ffff67g10/4g23/",
  "ddffffccg16/eeeg15/ceeg41/eg19/ef6ffeffffffef7g17/6g14/eg16/eeg20/eg35/efeg157/7f77g16",
  "/5ff7fffffdffffffff5fffff55fffffff5g14/5g41/5dfdfffdf5ffffffffdg17/7fffff6g11/6g17/6fe",
  "fffffffffeg77/efeg15/5g24/7g10/dfff5ff7ff7ffdg16/55ffffffff5f7g11/dg27/dfffffffdg153/e",
  "feeff7f77g14/eg10/7g10/eg27/e6eeg10/eg10/efeffffffefffffff77g40/6g11/effefff7fefffffff",
  "fefedfff5fdg20/7dfcg204/7f7fffffffffdfdfff7f7g11/7g21/7ffdg26/dg20/dg22/dfffdfffffffdg",
  "17/77fffff7g35/dg26/dff5ffdg247/dg39/dfeg12/eg184/effeffeeg10/effeffffffffeg17/eg12/eg",
  "28/eg47/eg42/7f5g21/dg17/5effff7ffffffe7g27/5fdg10/efffffff"]

/-- Packed bitset 80 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask80 : Nat := sunMask% [
  "g149/7g11/5eg21/edg10/eeg11/6g24/dfffffcg10/dg12/dg11/cfffedg29/eg16/eg11/edg11/cg17/e",
  "g23/eg10/eg18/dg47/7g396/eg10/76ffffeg29/e7g10/7g18/7ffff7ffffffeffffeg29/7g18/dg10/dg",
  "34/ecg28/ef5g15/edg18/dg29/efffefffffffeg21/edg10/eeg11/cg18/dffffddg10/dg34/edg154/ef",
  "eg76/edffff7g17/eg12/dffff7ffffffefffeg11/eg12/7g35/dg35/dffffeg12/cg10/eg181/dfffffeg",
  "11/cfffffffffeg41/eg71/efffffffeffffeg29/eg11/eg16/eeg23/eg28/eg157/dg10/7g23/dg23/5g3",
  "0/dffffdg23/5fffff5g449/7eg23/eg10/7g10/eg29/eeg10/eg12/effffffeg35/efffefffffffeg11/6",
  "ffffeg16/ecg29/eg204/7g11/dfffff7g35/7g29/dg431/dg35/dg321/eg24/efffff5g40/eg24/cg17/5",
  "g10/efffffff"]

/-- Packed bitset 81 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask81 : Nat := sunMask% [
  "g144/7ffff7g12/6g16/7ffffedg10/eeg11/4g16/efffffff5fffffeg10/dg12/dg11/cfffedcfffffff7",
  "g37/efffffffffcfedffffffffeffcg14/6ffeg20/dffeg10/efff7g11/7ffdffffffffefffdg14/6g19/7",
  "g45/5f5df7g27/df57ffdg11/dffdg296/efdfffff57ff6f7ffeg26/4ffeffffffffddf7g18/7fdff7ffef",
  "ffeffffeg21/7fffffff7ffeffefffdffffffffdfffffffdg25/edffffffffcfecg28/ef5fdg14/dg18/df",
  "dg15/dfffefffffffefdfefffffffeg21/edffffffffdfeeffffffffdffcg23/ddg10/dg20/dg13/eccfff",
  "effff7g83/7g35/7g24/eeefffefdfdg15/dg31/dff7g17/edffff7g30/dffff7ffffffefffefcfffefffe",
  "g11/dg17/eg53/dffdffeg14/cg14/dg167/6fffffffffdfd7ffef77ffffffffcf4fffffffefffffffffeg",
  "11/ccg16/efeg40/7ffdfffffefefffdffdg16/7fffeffffeffffffff6g17/6feeg11/eg16/eeg20/effeg",
  "26/efefefffeg151/dfdffffff7g16/5ff7fffffdffffffff5g14/5g14/7g42/df5fff5f5g62/efeffffff",
  "fffeg71/efffffffefffffffffdfffff5g24/7g10/dg12/dg16/7fffffffff7f7g11/dg49/efff7ffffff7",
  "g10/7ffefff7g10/7g29/7g60/efffff7f7efeeg20/effffffff7f7g10/eg27/effeg10/eg10/efeffffff",
  "efffffff7g29/efefffffffff7g11/6ffefff7fdffffffffefecg26/7ffeg38/77g164/7g11/dfdfff7f7g",
  "11/7g51/dffdffffffffdffffdffddfdg20/ddfddf7g23/7g65/7g53/7g203/dg33/dfffffdfeg12/eg14/",
  "dg13/cg155/6ffefffffffff7ffff77feffffffff6ffffff7g10/6feefffffffffeg23/7ffff7g36/7ffff",
  "7g19/eg24/6fff7f5g40/effff7ffffffeg28/7f5fff5fdffffefffffff"]

/-- Packed bitset 82 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask82 : Nat := sunMask% [
  "g149/7g12/eg16/7ffffedg10/eg12/4g30/effffeg30/efffedg29/eg16/eg11/edg11/cg17/cg23/eg10",
  "/eg12/7fffffdg12/dg34/7g48/dg29/dg317/eg11/6ffffeg30/7g10/7g18/7g11/effffeg29/7g65/dg3",
  "0/7g16/dg18/dg41/eg21/edg10/eg12/cg18/dfffffdg10/dg34/edg58/eg65/eg29/eg25/dg34/7g17/e",
  "dg22/eg12/dg15/eg11/eg48/dg40/eg12/cg10/eg17/eg191/eg41/eg17/eg61/eg46/eg41/eg215/7fff",
  "ffdg23/dg30/dffffdg23/dfffff5g64/eg145/7fffff7g29/5g41/dg160/7eg23/eg10/7g10/eg29/eeg1",
  "0/eg12/eg42/cg11/eg11/4g21/edg234/7g11/dfffff7g35/7g29/dg467/dg172/eg17/eg41/eg119/5g4",
  "0/eg12/7g29/dg10/efffffff"]

/-- Packed bitset 83 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask83 : Nat := sunMask% [
  "g144/6ffff6ffffff6f6fff6fffeeffefffff7ff7ffffecfffff56f6fe6g11/5g24/6fffefefffefefeffc",
  "7ffff6ffffff7f7ffffffffdef6fedefffff7f7ff7ffffef77ffefffefefefcffefffffff7ffe7755ff5ff",
  "cfecfffffff5fffdf5cfe7fffffff56fecfddffff75g10/ddffeffffffefffeefffffff7fff77f5ffde54f",
  "ffff66efffeeffff66eff7f6efdfeffeff6ff6f7fee6d7ddf5g13/7fdf5ffccg10/ddfffff5f5d75ffffff",
  "feeffccffdffffdfffdedff55ffdffff5f76feedf5dffef6fffefefffff4fffefeffeefdffefffffffdfff",
  "4ff5fffdf5ff5ffffffdfdffffdg11/dcffcfddffdcf4fffcffffeffffffcdfff5fffffffd5ff5ffffffcd",
  "4ff5fd5g153/efffffefcfff676ffffffdff7f5ff7fdf7f6f55ff7ef47f6fffffff5ddf7f767f7g12/75dd",
  "f7e74fffefdffeededfffffffffdfdfefffffffff7f7fffff6f55dffffffffefffef6fcfeg13/4ffffffdf",
  "feffdffff5fcfeg14/5efeffffffffddfef75dfff57ffffdfcg10/7ffffedffef7fdfffdddfffcfcfefc5c",
  "fefffefeeffefefcfcfefefefefcfcffefffffffdffecfdfffdcfcfeeffffffdfdffdg14/dffddddffddfd",
  "fffffcffffddffffdfffdefffffffdg10/ddfeccdcfeffff7f7g13/7f7ffffddfffffffdf7f7f5fffffdff",
  "f7f7ffffffffddf5ffdg16/7f5f5ffdg12/dfff7fffffffdfdfffffdf7fff7ffdff5ffddffffffe6efffef",
  "cfdfeg13/dfdff7ffffffffdg15/dfdff7ffffe7ffffffffdffedffff7dfdfffcfdfeeefdfffcffff6efff",
  "effffff7ffffffefffefcfdfefffeg10/7cg17/effef5fff7fddff5fffff5g13/5cff7fffffffddfffffdf",
  "fdffcg11/dffcfffffcfdfffcfddffdfdfffff7fffff5efffeff7feg12/effffedfffffeffff6fff7f7dff",
  "ff7eff7f6ffffffddfdf7f7f7f7fffffffff7fed5fff7c7fffffffffeedfffefdfffeedfffefff5f7f5f5f",
  "7d5ffffc7fdg154/efeff77fffef6feeefffffef7ffff7fffff7ffffff6feefffffff7fffff7eg13/eef7g",
  "16/efeg22/7ffffff6feee7efeg148/7f7efffef47d5fff77g11/5ff5f5ffe5ddf5f55f57e4fffffff5fdf",
  "5ff5deg13/d5dfffffffffcfdffeffffffc5fff4fdfdfdff5df5ddf5f5g20/effff74ffff76feeffffffff",
  "4ff6f5fff6g10/eg14/54fe7fffffff5fffefddff7g14/effefffffffdfffeg14/4ff6f54feg13/575g15/",
  "7ffffff5f7ffddffff5fd7ffffffffd5fdfff555fffffffffd55ffffffff775fffffdffffddfff7g17/dfd",
  "dffdfdfffd55g13/efc76fefe767eedfffffff6ff4f5f6ec7dfdf5ef66e6g13/56fe7fffffff575fd55f7f",
  "f476g11/effe5fffffedfdfc7ff7f7ffffffffeffed5fceffff7f7efeeef6f66ef6f67feefeefeefefffff",
  "f7f77f77f76f66eg12/7ff6fefffffffffe6efffffffff6fefffffffefeefe6ffff6effffe7f77fffffff7",
  "6fffefef6eeffff7f6ffefefff6fefff6fefffeffeffeff4fff7f4fffdfdg20/65eg16/7f5g14/efffffff",
  "f4ffffeeg21/dffeffffeffeeffefcfefffefefffdfffeffffefdfeeffdddffffdg12/dg21/dffffefcfef",
  "efefeeffffffedfffefdfdfffffffffdddffffffffedccef7g11/dfddff7f7fffdfdfffff7g35/ddg16/dd",
  "fdg15/dfd5ffffdffffff7f7fffdfdffd7f7fffdfddffff7fffffffffdf75fffff7ffdffdfffffffff5fff",
  "fd775fffff7fffffffffdfffff77g11/75ffd5f5ffd77fffdg18/dfdfffff5fffffffff77fffdd7dffffef",
  "fefffffff77ffff76g16/5fffcffdffdff5ffcfffffff5dffdf5g17/5dffdffffffffcg10/dfffefdfffcf",
  "ddffdf5fffdf54ffff56g29/cfffffcfffffffffdfdfffdfdg16/dceg20/dfcg10/dceffdffffffdfffffd",
  "dffffdfffffdcfffdddeg148/effeffffffffeeffffefeefffeffffeffffffefeffffffffefeeg15/eefff",
  "ffffffeg11/efeg18/eg26/eeffffffe6fffeeg16/dfffffff4f7fff5f7fff7g15/dfff7fcf7fffffff7fc",
  "effffdfdf7ffeg14/7fff4fffffffffdf5f7fdfdf7ffeff7feef"]

/-- Packed bitset 84 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask84 : Nat := sunMask% [
  "g144/6ffff6ffffff6f6fff6fffeeffefffff7ff7ffffec7ffff56f6fe6g11/5g24/6fffefefffefefeffc",
  "7ffff6ffffff7f7ffffffffdef6fedefffff7f7ff7ffffef77ffefffefefefcffefffffff7ffe7755ff5ff",
  "cfecfffffff5fffdf5cfe7fffffff56fecfddffff75g10/ddffeffffffefffeefffffff7fff77f5ffde54f",
  "ffff66efffeeffff66eff7f6efdfeffeff6ff6f7fee6d7ddf5g13/7fdf5ffccg10/ddfffff5f5d75ffffff",
  "feeffccffdffffdfffdedff55ffdffff5f76feedf5dffef6fffefefffff4fffefeffeefdffefffffffdfff",
  "4ff5fffdf5ff5ffffffdfdffffdg11/dcffcfddffdcf4fffcffffeffffffcdfff5fffffffd5ff5ffffffcd",
  "4ff5fd5g153/efffffefcfff676ffffffdff7f5ff7fdf7f6f55ff7ef47f6fffffff5ddf7f767f7g12/75dd",
  "f7e74fffefdffeededfffffffffdfdfefffffffff7f7fffff6f55dffffffffefffef6fcfeg13/4ffffffdf",
  "feffdffff5fcfeg14/5efeffffffffddfef75dfff57ffffdfcg10/7ffffedffef7fdfffdddfffcfcfefc5c",
  "fefffefeeffefefcfcfefefefefcfcffefffffffdffecfdfffdcfcfeeffffffdfdffdg14/dffddddffddfd",
  "fffffcffffddffffdfffdefffffffdg10/ddfeccdcfeffff7f7g13/7f7ffffddfffffffdf7f7f5fffffdff",
  "f7f7ffffffffddf5ffdg16/7f5f5ffdg12/dfff7fffffffdfdfffffdf7fff7ffdff5ffddffffffe6efffef",
  "cfdfeg13/dfdff7ffffffffdg15/dfdff7ffffe7ffffffffdffedffff7dfdfffcfdfeeefdfffcffff6efff",
  "effffff7ffffffefffefcfdfefffeg10/7cg17/effef5fff7fddff5fffff5g13/5cff7fffffffddfffffdf",
  "fdffcg11/dffcfffffcfdfffcfddffdfdfffff7fffff5efffeff7feg12/effffedfffffeffff6fff7f7dff",
  "ff7eff7f6ffffffddfdf7f7f7f7fffffffff7fed5fff7c7fffffffffeedfffefdfffeedfffefff5f7f5f5f",
  "7d5ffffc7fdg154/efeff77fffef6feeefffffef7ffff7fffff7ffffff6feefffffff7fffff7eg13/eef7g",
  "16/efeg22/7ffffff6feee7efeg148/7f7efffef47d5fff77g11/5ff5f5ffe55df5f55f57e4fffffff5fdf",
  "5ff5deg13/d5dfffffffffcfdffeffffffc5fff4fdfdfdff5df5ddf5f5g20/effff74ffff76feeffffffff",
  "4ff6f5fff6g10/eg14/54fe7fffffff5fffefddff7g14/effefffffffdfffeg14/4ff6f54feg13/575g15/",
  "7ffffff5f7ffddffff5fd7ffffffffd5fdfff555fffffffffd55ffffffff775fffffdffffddfff7g17/dfd",
  "dffdfdfffd55g13/efc76fefe767eedfffffff6ff4f5f6ec7dfdf5ef66e6g13/56fe7fffffff575fd55f7f",
  "f476g11/effe5fffffedfdfc7ff7f7ffffffffeffed5fceffff7f7efeeef6f66ef6f67feefeefeefefffff",
  "f7f77f77f76f66eg12/7ff6fefffffffffe6efffffffff6fefffffffefeefe6ffff6effffe7f77fffffff7",
  "6fffefef6eeffff7f6ffefefff6fefff6fefffeffeffeff4fff7f4fffdfdg20/65eg16/7f5g14/efffffff",
  "f4ffffeeg21/dffeffffeffeeffefcfefffefefffdfffeffffefdfeeffdddffffdg12/dg21/dffffefcfef",
  "efefeeffffffedfffefdfdfffffffffdddffffffffedccef7g11/dfddff7f7fffdfdfffff7g35/ddg16/dd",
  "fdg15/dfd5ffffdffffff7f7fffdfdffd7f7fffdfddffff7fffffffffdf75fffff7ffdffdfffffffff5fff",
  "fd775fffff7fffffffffdfffff77g11/75ffd5f5ffd77fffdg18/dfdfffff5fffffffff77fffdd7dffffef",
  "fefffffff77ffff76g16/5fffcffdffdff5ffcfffffff5dffdf5g17/5dffdffffffffcg10/dfffefdfffcf",
  "ddffdf5fffdf54ffff56g29/cfffffcfffffffffdfdfffdfdg16/dceg20/dfcg10/dceffdffffffdfffffd",
  "dffffdfffffdcfffdddeg148/effeffffffffeeffffefeefffeffffeffffffefeffffffffefeeg15/eefff",
  "ffffffeg11/efeg18/eg26/eeffffffe6fffeeg16/dfffffff4f7fff5f7fff7g15/dfff7fcf7fffffff7fc",
  "effffdfdf7ffeg14/7fff4fffffffffdf5f7fdfdf7ffeff7feef"]

/-- Packed bitset 85 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask85 : Nat := sunMask% [
  "g144/6ffff7ffffff6f7fff7fffefffffffff7ff7ffffedffffff6f7feg12/7g24/7fffefefffffefeffdg",
  "14/7ffffffffdef6fefeg25/efeg17/e7g10/effffffff7ffffffeg10/7efefffffffff7g21/efffefffff",
  "fff7fff77f7fffef6fffffe6ffffeeffff66ffffffefffffffff6ffffffff7g19/7fff7ffcdg10/ddfffff",
  "7ffdf5fffffffefffecffdg13/77fffffff7ffffffff5dg580/efefffefffefefeg23/edffffffcfffeg12",
  "/dg24/dfdfffffcg10/dfffdeg19/dfedefcfeffff7g15/7g15/dfff7f5fffffffff7g13/5ffdg18/7ffff",
  "dg12/dg11/dfdfffffdf7ffffffdff5g38/dff7g44/dfffffffffdfffffdfdfffffdg20/7g14/dfffffeg2",
  "9/effffffff7g11/dg13/dcg10/dg12/cg20/dfdfffdfddffdfdg12/efffeg29/eg17/eg41/cg11/eg29/d",
  "fffffeg157/eg11/6feg27/7feffffffff7ffffffeg13/eg19/efeg22/7ffffff6fefefefeg148/7f7g26/",
  "dffffffff7fffffffff7fffffffff7ffffffddg26/dfdfffffffffdg13/ddf7fff5f7g26/6ffff76g11/4f",
  "f7g16/eg26/5g24/eg10/dg18/4ff7ffcfeg40/7ffffffff5ff7g17/dg11/5ffffffff7g38/dffdg25/7ff",
  "fff7g11/7ff7g48/7ff7ffdg17/dffffffffdfdg21/dffffffffefeeff6fe6ef7g13/effffff7f7ffffff6",
  "ff6eg12/7ffeg11/e6g10/efefffffffeffeffffffffeffffffff7fffffff7ffffffefeeeffff7g12/efff",
  "6feg16/7f7g26/eg44/dg174/7g17/7f7g11/7g35/ddg35/dffdffffdg14/dffd7f7fffffddg53/7ffffff",
  "fffdg23/7f7ffdg42/7fffffffdffffeg11/7ffff76g29/7ffdfffffff7fffffdg17/7g12/cg20/dfddffd",
  "f5fffdfd4g41/eg15/dg19/cg23/eg11/ceg16/dg11/cfffffdeg161/effffeg11/eg59/eg47/eeffffffe",
  "7fffeg25/7fffff7g37/7feeg42/7f7fffff7ffefffffef"]

/-- Packed bitset 86 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask86 : Nat := sunMask% [
  "g144/7ffff7ffffff7fffff6fffeeg11/7ffffecffffff6fffeeg11/5g24/6fffefefffffeffffcg24/eff",
  "fedefffffff7g19/eg17/efffffffffdfedg11/dg14/effeffffffffdg11/dffeg10/eg15/5ffdffffffff",
  "efefffffffff77fffff6efffffffff6ff6fffff6g45/7f7ff5g29/77fffffff5ffffffdffdg296/effffff",
  "fdfff6f7g18/7f6ffffffef7ffeffffffffddf7g18/7ffff7efffffefdffeg15/dg11/7f7fffff6fffdg14",
  "/7fdg25/efffffff7fffeg29/ef7g33/efffdfffffffffcfcfffcfffefffffeeffffefffffffefffeg17/e",
  "cffffffcfdfeeffffffdfdffdg24/dfdfffffdg23/dg13/eecfffeffff7g35/7g47/7g60/e6efffefffdg4",
  "5/dfdff7g17/efffff7ffffffdfdfffefdg20/7ffffffefffefcfffefffeg29/eg59/cg14/cg14/dffdg78",
  "/dffdg26/dg32/dg14/dffdg160/7fffef7fefffffffff7g17/7feg29/eg19/efeg29/6fefefffeg150/7f",
  "fffff7fdg17/5ffffffffdffffffffdg14/5g56/7ff5fffff5g32/7feg29/eg51/eg29/efffffffeg15/5g",
  "15/7ffffffff7ffffffffdfdfffffffffdffdg16/7fffffffff7f5g11/dg27/dfffffdg15/efff7ffffff7",
  "g10/6fffffffeeffffffef7feeg26/7fffffffffefeg30/7f7g15/effffffffefefff7f77g14/effffffff",
  "7f7ffffff6fffeg12/7g14/eeg12/efffffffeffefeffffffefffffff7g29/efefffffffff7fefffffffff",
  "effefff7fcg246/7g14/dff7f7g11/7g72/dfdg23/dff7g23/75fffff7g58/7ffffff7ffdg32/5g10/7fff",
  "dffdg194/dfdg41/eg11/ceg28/cfffdffeg148/effeg17/effffffffeg19/eg27/eg11/efeg59/eg24/6f",
  "ffff5g40/eg11/eg28/dfdfffdfdffffefffffff"]

/-- Packed bitset 87 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask87 : Nat := sunMask% [
  "g144/7ffff7ffffff6fffff7g16/7g12/eg16/7g24/6fffffefffffeg29/efffffeg27/efffeg10/7ffeg1",
  "1/effffffff7g17/7efeg35/effffffff7ffffff7g12/7ffffeeffff76efffffefdfefffff6ffffffeg47/",
  "7f7ff5g11/efffdg13/7ffffffff7ff6fffdffdffff7fffefefffffffffefffffefdg21/dffffdffffffdg",
  "19/efffffffffcf4g15/ddg11/ddff5ffffffcf6ff5g162/efdfff677g11/dg28/7fff7g18/77fff7e7fff",
  "feg34/7fffff7g158/efffefffefefffefcfeg13/efffffffcfffeg37/dfffffffeg15/eg23/cfffeffff7",
  "g15/7ffffffdg10/7f7g47/7ffffdg12/dg11/dfffffffff7ffffffdffffffdfffffff7ffffffffdg17/dg",
  "56/7dfdfffefffffefdfffcfffffeg10/7ffffffeg43/effff7g54/eg28/ddffdfffffff7g34/dfffffeg1",
  "7/eg11/ddg28/cg11/eg11/edg11/dfdffdfffffcffdg154/efffff7fffff7feg14/7g14/effffffff7g20",
  "/eff7g18/eg22/7ffffff6fffffffeg150/7g13/77g11/5fffffffeg11/edfffffff7fff5g19/7g36/7ff5",
  "fffff5g26/7ffff77g16/7g14/eg36/7g44/eff7ffffeg31/7ffffff7f7ffffffffdg11/d5g28/7g12/dg2",
  "5/dffdfffffdg17/efffefefffefdfffffffeffffffeefffffffeffeeg37/cg17/dfffffedfdg16/efffff",
  "fcffffffffefefff6ff6ef7fffffefeeg11/7g25/7g14/eeg10/efefffffffefeeffefffffeg16/76fffff",
  "effeeffff7ffffefffffffefff7fefffeg12/7g47/7g16/eg47/eeffefdfefffffffffdfffeffffffffeeg",
  "49/efcfefffefefffffffedg17/dddffffffffeffcef7g14/dff7f7g11/7g72/dffdg22/dff7ffffffdg26",
  "/dg12/7g23/dg28/dg42/7ffffdg19/7ffff77g40/7g23/7g12/eg35/6g35/cfffffeg15/dg55/ceg16/dg",
  "11/cfffdffeg168/effffeffffeffffffeg40/eg11/efeg54/7fffeg25/7f7g41/7feeg11/eg38/7ffffff",
  "ffef"]

/-- Packed bitset 88 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask88 : Nat := sunMask% [
  "g144/7ffff7ffffff7fffff7g16/7ffffedffffff6fffeg12/5g24/7fffefefffffeffffdg12/7g11/efff",
  "edeg25/eg19/e7ffffffffcfedg11/dg14/6ffdffffffffdg11/dg13/eg12/7ff5ffdff4fffffe6eg10/7f",
  "ffff6g10/7ff7fffff7g27/dg10/ddfffff5ffdfffffffffeg16/defff57fffffff7ffffffff5g297/eg11",
  "/7f6g18/7f7ffffffefcg20/7g12/7fdfffffcfffefdg18/dg11/7f7fffff7ffdg15/7fdg15/4g17/5fcfe",
  "g29/ef7fdfff5fffffdfcg21/7fdg15/efcfefffefefffefffdfdfffffeg19/edffffffcfcfefffffffffd",
  "ffdg14/dffddfdffddfdfffffcg37/edefcfeffff7g17/7g17/7g47/7g60/e7ffffffdfdg15/dg31/dff7f",
  "ffff7ffffffffdfffffffffdg13/dg31/efffdfefffeg11/dg17/eg20/dg17/7ffffffffdg11/cg14/dg14",
  "/dg21/eg29/eg17/eg41/cg32/dg14/eg169/6fffffffffeg19/6g31/eg19/efeg29/7fffffefeg157/5fd",
  "5g16/5ff7fffffdffffff5f5g14/5fffdg14/dfdg35/5dfdfff5f5g26/7fffff6g11/6g19/eg81/efffff6",
  "feg15/dg24/7ffffffffdfdg29/55ffffffff7f5g11/dg23/ddffdfdfffff5g17/7fffff77g10/7ff7g14/",
  "7g20/7g15/7g62/efeeff7f77g14/effffffff7f7ffffff6f6feg27/e6efffffffff6fefffffffeffeffff",
  "ffffefffff7f77g14/ef6feg15/7fffff6g11/effffff7g29/dg218/7g11/dfddff7f7g11/7g36/dg16/df",
  "fdg17/dg20/dffdff7fffffdg15/dff5fffff7g65/7ffdg55/eg11/7fffff6g29/7ffdg11/dg23/dg29/df",
  "ffffdfffffdff6g57/dg41/dfcg11/eeg28/cg173/eg11/eg17/eg41/eg47/effffffff7g29/7fffff7g40",
  "/eg11/eg41/efffffff"]

/-- Packed bitset 89 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask89 : Nat := sunMask% [
  "ffffffffdfffdfdg15/dg19/dfffdfdffdg30/dg23/dffffddfdfffffdffddfffffffdfff7ffff7fffffff",
  "f7fff6f7g14/7ffffe5fffff7ff7feg12/5g24/7ffff7efdg21/7f5fffffffffefffe5ff5g23/6g19/efff",
  "ffffffcfedffffffffeffdffdg11/6ffdg11/7ffffffffcg13/efff7fffff6ff7fffffdff4fffffefffdfd",
  "fffdg28/7fffff7g11/dfffff7ffcg11/dfffffffffdfffffdffffdffeg14/ddf5fffff5g11/7g297/efdf",
  "ff7f5fff6f6fffffffff6ffff7ffffffff7ff7ffcfff7f5g11/7ff7g12/7fdfffffefffefdfffffeffffff",
  "fffeg13/4ff7g12/efefffffffff7fdfffefeg29/cfffdfffffffcfffffcg15/7fdfff5fffffdfeg21/5fd",
  "fffffcg11/cg11/cfffffffffefeg19/edffffffffcfefdfdfffffcffdffeg11/cfeddfdfffdfffffffcff",
  "dg12/cg21/edffcfef7g17/6fefffffffff6g11/efffffffefefffffffffeg27/6fffffefefffffeffffff",
  "fffefffeg13/eg15/e7ffffffdfdg15/dg31/dff7fffff7ffffffffdfff5fffff5fffefffffffffdg15/df",
  "dfffffffff7fffe7ffdfefffffefffffffff5g20/7ffffffff7ff7fffffdffffffffdfffff4ff7ffffffff",
  "dfefffdfffff6fe7ffffffffcffdg10/edffdg13/efff7g11/dfffffdg35/dg29/dg23/dg17/dfffffdg11",
  "/dfffff6fffffdfffffdfffff6g23/7fffffdfffffdfffffcfffffeg11/efeg15/cfeg21/7fffffcg13/eg",
  "19/ef7fffffffffeg10/7ef7fffff7g39/ef7g35/7ff7fffff7ffffeg157/5f5g20/7fffffd7ffff7ff5ff",
  "f5f5ffffffff5ff5fffffffff7f5fffdfdfffffffffdfdffdg20/5ffffffff5ffffffff5g23/6g29/6feff",
  "fffffffeg19/eg57/6fefff7fffdfdg33/7fffffffdfff5g13/dg11/5fffffffff5f7g11/dg23/dfffdfff",
  "ffff5g297/dfffff7fffffef6fffffffffcg10/7efffffffefedfffffdffffffffeg38/dg12/7f7g165/7f",
  "7fffffffffdfdfff7f7g23/7fffffffff7f5g27/5g29/dfffff7fffffff5fff5fffffffdfffffffffdffff",
  "fff7g29/7fffffffffdg13/7g15/dfffffdf7g47/7g17/7fffff7g29/7ffdfffffdfffff5ff7g26/7g23/d",
  "ffffffff7g65/dg29/cfffffffffdfeg21/dg13/cg161/efffefefffffffffefefffffffffeg10/dffffff",
  "ffeg14/dg17/dffffffffeg21/effffdg20/effffffff7g35/5g29/7g10/eg11/e7g40/e7ffffff"]

/-- Packed bitset 90 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask90 : Nat := sunMask% [
  "g240/eg35/eg51/efffffffffefefffffffffeg17/eg23/eg35/efffffeg65/eg35/eg333/eg43/eg41/ef",
  "ffefffffffefffffffffeg91/efffffeg83/eg31/efffffffffefefffffffffefffffeg11/efeg15/eg15/",
  "eg25/efeg31/eg19/eg11/eg27/efffffefffffffefffffffffeg17/eg15/eg89/eg47/efffffeg63/eg13",
  "/efffffffffefefffffffffeg13/eg171/eg59/eg17/efeg17/eg41/eg31/eg11/eg47/eg51/eg339/efef",
  "ffffffffeg19/eg57/efeg501/eg945/efeg21/eg19/eg41/eg47/eg147/"]

/-- Packed bitset 91 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask91 : Nat := sunMask% [
  "g149/7g12/eg16/7ffffedg23/5g30/eg35/effffdg26/eg19/efffffffffcfedffffffffeffdg17/dg20/",
  "cg13/efff7fffff7ff7fffffdffffffffefffdg34/7g38/dg20/dg17/ddfdfffff5g309/efffff7f7fff6f",
  "6g29/efff7f7g14/7g12/7g11/eg31/7ff7g24/7fdfffefeg29/cfffdfffffffcg21/7fffffdg29/dfdg29",
  "/dfffffffffeg21/edffffffffdfefffdfffffdffdg18/dfffffdfffffffdffdg35/dffffff7g17/efefff",
  "ffffff6g19/efeg37/efffffefffffffeg13/eg13/eg15/eg25/dg31/dff7fffff7ffffffffdfff5fffffd",
  "fffeg27/dfffffffff7g25/5g38/dffffffffdg17/dfffffdfffffefefffffffffcffdg10/efffdg167/6f",
  "ffffdfffffdg41/dfffffcg17/efeg15/dfeg21/7g39/ef7fffffffffeg10/7ffffffff7g39/eg37/7ff7g",
  "320/6g29/6fefffffffffeg89/dg41/dfff5g35/dg13/dg23/dfffdg305/dfffff7fffffef6fffffffffcg",
  "10/7ffffffffefedfffffdg62/7g165/7f7fffffffffdfdfff7f7g63/dg43/5fffdg17/dfffffff7g69/df",
  "ffffdg247/dg41/eg35/dg161/efffefefffffffffefefffffffffeg19/eg41/eg21/eg70/5g29/7g10/eg",
  "11/eg49/"]

/-- Packed bitset 92 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask92 : Nat := sunMask% [
  "g144/7ffff7g12/7g16/7ffffedg23/5g30/eg35/efffe5g26/eg19/efffffffffcfedffffffffeffdg14/",
  "6ffdg20/dg26/7fffffdff4fffffeg38/7g38/dg39/df5fffffdg11/7g297/efffff7f7fff7f6g29/cfff7",
  "g16/7g12/7fdfffffefffefdg29/dff7g24/7g37/efffdfffffffeg21/7fdfffdfffffdfeg21/5fdfffffd",
  "g11/cg43/edffffffffdfefffffffffdffdg14/dffddfdfffdfffffffdg37/edffdfeg149/e7g24/dg34/7",
  "fffff7g12/5fffffdg41/7fffe7ffffeg15/7g38/dffffffffdffffffff7ffffffffdfefffffffffefefff",
  "ffffffcffdg10/efffdg13/efff7g53/dg29/dg23/dg23/dg11/dfffff6g59/cg17/efeg15/cfeg41/eg21",
  "/7fffffffffeg10/7ffffffff7g39/eg40/7fffff7ffffeg157/7g71/dg11/dg67/6g29/6fefffffffffeg",
  "77/efeg51/dfff5g25/dfffffffffdg13/dg23/dfffdfffffff5g311/6g20/7g80/7g165/7f7g15/7f7g33",
  "/7g77/dfffffffdg17/7g75/dg67/7fffff7g29/7ffdg11/dg53/dg74/dg39/dfeg197/efffffeg11/eg29",
  "/eg41/eg47/effffffff7g35/5g29/7g10/eg11/eg41/efffffff"]

/-- Packed bitset 93 in the quad geo8r02neg x certificate. -/
noncomputable def certificateQuadGeo8R02NegXMask93 : Nat := sunMask% [
  "g149/7ffffffff7g20/7fffff7fffff7g17/7g30/eg25/7fffffffffeg51/eg21/eg41/eg17/7fffff6ff7",
  "g14/eg38/7fffff7g17/7g62/7g309/efffff7f7g32/7ffffff7g16/7g12/7g11/eg17/eg13/7ff7g12/eg",
  "61/eg21/7g35/7fffffffeg55/eg11/eg29/eg61/7g29/6g11/eg47/efffffefffffffefffffffffefffeg",
  "13/eg15/eg60/7fffff7g12/7fffffffffeg37/7g58/7g34/efffffffffefefffffffffeg13/eg171/6g59",
  "/eg17/eg93/eg10/7efffffff7g39/eg37/7ff7g350/7feg29/eg103/7g419/eg10/7g78/7f7g165/7f7g8",
  "1/7g47/7g169/7g35/7g14/7g62/7g107/eg197/efffefeg21/eg61/eg21/eg34/7g65/7g22/eg49/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R02NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R02NegXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R02NegXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R02NegXMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R02NegXMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R02NegXMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R02NegXMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R02NegXMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R02NegXMask8
private noncomputable def m7c0 : Nat := certificateQuadGeo8R02NegXMask9
private noncomputable def m8 : Nat := certificateQuadGeo8R02NegXMask10
private noncomputable def m9 : Nat := certificateQuadGeo8R02NegXMask11
private noncomputable def m10 : Nat := certificateQuadGeo8R02NegXMask12
private noncomputable def m11 : Nat := certificateQuadGeo8R02NegXMask13
private noncomputable def m12 : Nat := certificateQuadGeo8R02NegXMask14
private noncomputable def m13 : Nat := certificateQuadGeo8R02NegXMask15
private noncomputable def m14 : Nat := certificateQuadGeo8R02NegXMask16
private noncomputable def m15 : Nat := certificateQuadGeo8R02NegXMask17
private noncomputable def m16 : Nat := certificateQuadGeo8R02NegXMask18
private noncomputable def m17 : Nat := certificateQuadGeo8R02NegXMask19
private noncomputable def m17c0 : Nat := certificateQuadGeo8R02NegXMask20
private noncomputable def m18 : Nat := certificateQuadGeo8R02NegXMask21
private noncomputable def m19 : Nat := certificateQuadGeo8R02NegXMask22
private noncomputable def m20 : Nat := certificateQuadGeo8R02NegXMask23
private noncomputable def m21 : Nat := certificateQuadGeo8R02NegXMask24
private noncomputable def m22 : Nat := certificateQuadGeo8R02NegXMask25
private noncomputable def m22c0 : Nat := certificateQuadGeo8R02NegXMask26
private noncomputable def m23 : Nat := certificateQuadGeo8R02NegXMask27
private noncomputable def m24 : Nat := certificateQuadGeo8R02NegXMask28
private noncomputable def m25 : Nat := certificateQuadGeo8R02NegXMask29
private noncomputable def m26 : Nat := certificateQuadGeo8R02NegXMask30
private noncomputable def m27 : Nat := certificateQuadGeo8R02NegXMask31
private noncomputable def m28 : Nat := certificateQuadGeo8R02NegXMask32
private noncomputable def m29 : Nat := certificateQuadGeo8R02NegXMask33
private noncomputable def m30 : Nat := certificateQuadGeo8R02NegXMask34
private noncomputable def m31 : Nat := certificateQuadGeo8R02NegXMask35
private noncomputable def m32 : Nat := certificateQuadGeo8R02NegXMask36
private noncomputable def m33 : Nat := certificateQuadGeo8R02NegXMask37
private noncomputable def m34 : Nat := certificateQuadGeo8R02NegXMask38
private noncomputable def m35 : Nat := certificateQuadGeo8R02NegXMask39
private noncomputable def m36 : Nat := certificateQuadGeo8R02NegXMask40
private noncomputable def m37 : Nat := certificateQuadGeo8R02NegXMask41
private noncomputable def m38 : Nat := certificateQuadGeo8R02NegXMask42
private noncomputable def m39 : Nat := certificateQuadGeo8R02NegXMask43
private noncomputable def m40 : Nat := certificateQuadGeo8R02NegXMask44
private noncomputable def m41 : Nat := certificateQuadGeo8R02NegXMask45
private noncomputable def m42 : Nat := certificateQuadGeo8R02NegXMask46
private noncomputable def m43 : Nat := certificateQuadGeo8R02NegXMask47
private noncomputable def m43c0 : Nat := certificateQuadGeo8R02NegXMask48
private noncomputable def m44 : Nat := certificateQuadGeo8R02NegXMask49
private noncomputable def m45 : Nat := certificateQuadGeo8R02NegXMask50
private noncomputable def m46 : Nat := certificateQuadGeo8R02NegXMask51
private noncomputable def m47 : Nat := certificateQuadGeo8R02NegXMask52
private noncomputable def m48 : Nat := certificateQuadGeo8R02NegXMask53
private noncomputable def m49 : Nat := certificateQuadGeo8R02NegXMask54
private noncomputable def m50 : Nat := certificateQuadGeo8R02NegXMask55
private noncomputable def m51 : Nat := certificateQuadGeo8R02NegXMask56
private noncomputable def m52 : Nat := certificateQuadGeo8R02NegXMask57
private noncomputable def m53 : Nat := certificateQuadGeo8R02NegXMask58
private noncomputable def m54 : Nat := certificateQuadGeo8R02NegXMask59
private noncomputable def m55 : Nat := certificateQuadGeo8R02NegXMask60
private noncomputable def m56 : Nat := certificateQuadGeo8R02NegXMask61
private noncomputable def m57 : Nat := certificateQuadGeo8R02NegXMask62
private noncomputable def m58 : Nat := certificateQuadGeo8R02NegXMask63
private noncomputable def m59 : Nat := certificateQuadGeo8R02NegXMask64
private noncomputable def m60 : Nat := certificateQuadGeo8R02NegXMask65
private noncomputable def m61 : Nat := certificateQuadGeo8R02NegXMask66
private noncomputable def m62 : Nat := certificateQuadGeo8R02NegXMask67
private noncomputable def m63 : Nat := certificateQuadGeo8R02NegXMask68
private noncomputable def m64 : Nat := certificateQuadGeo8R02NegXMask69
private noncomputable def m64c0 : Nat := certificateQuadGeo8R02NegXMask70
private noncomputable def m64c450 : Nat := certificateQuadGeo8R02NegXMask71
private noncomputable def m65 : Nat := certificateQuadGeo8R02NegXMask72
private noncomputable def m65c0 : Nat := certificateQuadGeo8R02NegXMask73
private noncomputable def m66 : Nat := certificateQuadGeo8R02NegXMask74
private noncomputable def m67 : Nat := certificateQuadGeo8R02NegXMask75
private noncomputable def m68 : Nat := certificateQuadGeo8R02NegXMask76
private noncomputable def m69 : Nat := certificateQuadGeo8R02NegXMask77
private noncomputable def m70 : Nat := certificateQuadGeo8R02NegXMask78
private noncomputable def m71 : Nat := certificateQuadGeo8R02NegXMask79
private noncomputable def m72 : Nat := certificateQuadGeo8R02NegXMask80
private noncomputable def m73 : Nat := certificateQuadGeo8R02NegXMask81
private noncomputable def m74 : Nat := certificateQuadGeo8R02NegXMask82
private noncomputable def m75 : Nat := certificateQuadGeo8R02NegXMask83
private noncomputable def m75c0 : Nat := certificateQuadGeo8R02NegXMask84
private noncomputable def m76 : Nat := certificateQuadGeo8R02NegXMask85
private noncomputable def m77 : Nat := certificateQuadGeo8R02NegXMask86
private noncomputable def m78 : Nat := certificateQuadGeo8R02NegXMask87
private noncomputable def m79 : Nat := certificateQuadGeo8R02NegXMask88
private noncomputable def m80 : Nat := certificateQuadGeo8R02NegXMask89
private noncomputable def m81 : Nat := certificateQuadGeo8R02NegXMask90
private noncomputable def m82 : Nat := certificateQuadGeo8R02NegXMask91
private noncomputable def m83 : Nat := certificateQuadGeo8R02NegXMask92
private noncomputable def m84 : Nat := certificateQuadGeo8R02NegXMask93

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [37520, 102999, 53384, 78775, 157752, 37536, 100772, 34525, 107766, 78852, 27159, 27045, 285425,
    94423, 284599, 103016, 10207, 10213, 204, 42572, 10179, 39074, 26771, 34448, 139833, 293736,
    10129, 426, 63151, 199419, 128575, 34615, 140001, 34596, 10487, 69790, 129708, 272227, 34564,
    94266, 157949, 147108, 179934, 49424, 128602, 136258, 27871, 272303, 45360, 79521, 254324,
    205609, 147125, 34873, 104342, 375998, 125568, 150305, 70059, 39236, 10628, 48204, 64078,
    259181, 148676, 247739, 42778, 282328, 376013, 107190, 94731, 95359, 303814, 10734, 115473,
    272321, 139355, 1308, 53887, 1441, 28187, 299101, 311070, 70377, 49493, 125172, 340877,
    303713, 11657, 1570, 80393, 208731, 360396, 317099, 11375, 111829, 95286, 27588, 142785,
    376020, 1014, 94660, 177863, 272367, 61618, 351627, 220390, 221987, 34905, 53682, 208702,
    266561, 180242, 189493, 61706, 28222, 42799, 198447, 217553, 129471, 37890, 272410, 95105,
    208193, 1805, 205869, 272368, 260842, 35900, 95242, 206228, 128738, 169235, 211519, 220338,
    39390, 80578, 1591, 44103, 61662, 53948, 12325, 53799, 199782, 64930, 185746, 196139, 68528,
    115838, 39632, 70916, 107071, 79940, 150935, 242861, 11076, 12004, 49608, 63686, 29281, 79967,
    39511, 311101, 376032, 74306, 272758, 54358, 96428, 272467, 2872, 13072, 95865, 272636, 40576,
    28750, 130293, 254890, 211592, 29355, 81782, 116190, 104821, 326669, 108386, 101322, 272614,
    206438, 268274, 185762, 280119, 82045, 101807, 96440, 151140, 209510, 340955, 103666, 101407,
    13181, 71409, 105336, 104943, 96576, 96611, 294110, 180631, 69225, 272528, 266872, 272432,
    96190, 196474, 127014, 242386, 376059, 354385, 170667, 292458, 222728, 147450, 272713, 198657,
    12775, 71135, 116703, 177009, 110017, 36207, 163982, 43028, 228094, 54842, 300325, 250648,
    158480, 112660, 272751, 261155, 95578, 270797, 205942, 82025, 209129, 64995, 116355, 54447,
    255677, 71898, 38316, 272790, 211861, 4070, 247746, 54538, 71994, 163183, 272835, 272668,
    116016, 29826, 272863, 46412, 48361, 376075, 130486, 301607, 54588, 144041, 188481, 273116,
    230032, 41082, 17023, 15493, 17100, 189883, 28647, 18036, 164677, 290227, 212665, 31719,
    209703, 17488, 273251, 189941, 44796, 269942, 42987, 81665, 2427, 200848, 1921, 211728,
    179370, 300392, 71630, 310193, 221147, 279332, 290148, 250147, 272812, 236185, 286877, 14218,
    50567, 72117, 130203, 123681, 272976, 180649, 54976, 287901, 109787, 17854, 226878, 29935,
    273024, 249595, 187154, 105445, 143341, 131886, 153233, 188474, 344117, 67209, 252864, 267869,
    229527, 272929, 180683, 117802, 66835, 241391, 152539, 105071, 233791, 98066, 131032, 218073,
    3366, 152678, 273204, 291689, 167557, 190228, 164669, 197511, 218117, 144227, 320711, 15716,
    351677, 271654, 273542, 51113, 62400, 273573, 143611, 137537, 97068, 200625, 267156, 30432,
    228424, 73959, 105818, 178804, 171127, 144536, 53198, 74060, 315130, 18170, 46224, 305015,
    149090, 285463, 270858, 273641, 138867, 228125, 168956, 206850, 262289, 74205, 97280, 330011,
    96230, 68430, 194022, 130423, 239821, 200383, 130571, 223341, 97700, 109803, 270124, 140653,
    273363, 16484, 190024, 247185, 360475, 117527, 300102, 168614, 43149, 221383, 165871, 82575,
    85658, 178280, 112766, 3042, 197641, 129357, 211991, 65426, 273100, 96841, 40259, 242374,
    131907, 96885, 226678, 222931, 3131, 255910, 273413, 241276, 341012, 186427, 196193, 40309,
    376091, 170376, 177423, 223046, 262103, 144012, 270429, 61938, 270936, 50958, 159362, 243924]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [268411, 118105, 341144, 194263, 159454, 335633, 31506, 178349, 30161, 46515, 201733, 295047,
    3355, 273498, 55923, 3390, 151927, 131102, 3405, 82688, 229768, 236921, 69062, 3462, 273515,
    273523, 98185, 15731, 15756, 153398, 341025, 181700, 181530, 15886, 190512, 271580, 96060,
    273558, 56138, 55422, 136892, 273593, 344206, 273615, 153544, 36804, 16104, 39808, 272966,
    144483, 54735, 17671, 200687, 376107, 340804, 131557, 55558, 186747, 161645, 272550, 376126,
    164241, 127819, 272899, 31120, 261593, 143839, 14393, 82551, 262015, 273676, 131846, 84685,
    198716, 74485, 222406, 116991, 229726, 67233, 73799, 229590, 110198, 163239, 273461, 139532,
    217902, 221109, 65234, 140519, 113512, 55575, 348760, 56260, 84315, 74268, 376129, 273994,
    213047, 118389, 244490, 18587, 182036, 86364, 144892, 237343, 376152, 305215, 250995, 237435,
    274151, 274175, 171705, 18854, 335854, 65825, 18893, 269706, 145120, 295486, 18896, 376174,
    311272, 290369, 220901, 18988, 274192, 86542, 274223, 376189, 376193, 274252, 288619, 376214,
    274294, 376231, 274304, 376253, 376267, 86788, 133492, 335918, 376275, 262924, 267980, 133514,
    145438, 218863, 57068, 67665, 213526, 256393, 376298, 202103, 376316, 19374, 269023, 86941,
    234169, 288677, 274374, 274447, 171859, 114120, 110545, 362696, 271724, 274518, 376324,
    274544, 87281, 357540, 350277, 303371, 376349, 209957, 274595, 376352, 274618, 376369, 125452,
    335096, 196296, 194596, 376395, 57617, 196876, 253095, 241152, 352455, 251463, 138168, 335173,
    87543, 350528, 87576, 323350, 323362, 20392, 224263, 172091, 267771, 283221, 6907, 283250,
    354698, 32568, 271158, 376412, 47368, 191537, 274828, 127971, 274860, 74735, 172234, 376429,
    191561, 291739, 153755, 376435, 214262, 74834, 178025, 376452, 274934, 352590, 224521, 312456,
    224618, 316615, 376471, 346317, 275020, 275046, 167796, 318237, 275061, 376481, 99040, 199015,
    245288, 75275, 376510, 376524, 248628, 21058, 41695, 186473, 269161, 275151, 88386, 7339,
    376541, 154323, 346919, 21183, 283418, 32831, 275189, 275200, 256859, 322114, 352838, 220228,
    202776, 289086, 275258, 286351, 275296, 355998, 252006, 283532, 21651, 192104, 347012, 88804,
    245543, 263947, 376548, 275391, 192176, 376562, 326026, 360686, 231585, 33089, 306567, 257118,
    292675, 289215, 310386, 289230, 125034, 275481, 22101, 110805, 203120, 376580, 22200, 345384,
    196980, 208389, 275557, 22230, 275587, 275711, 376592, 371308, 275721, 376619, 376626, 275738,
    275753, 108632, 264259, 275781, 275804, 376654, 376670, 75960, 376683, 76038, 376702, 231896,
    364066, 89718, 44989, 376705, 360774, 376720, 245803, 301118, 364817, 237970, 339154, 89957,
    283886, 120553, 339210, 192566, 287305, 22916, 376747, 173655, 351287, 110948, 336356, 166911,
    278520, 337735, 109129, 23061, 23114, 76510, 376754, 336417, 76545, 240134, 343327, 59587,
    292898, 336459, 349470, 276083, 276105, 257405, 241681, 90575, 8811, 276166, 366207, 278557,
    23362, 219441, 376777, 240889, 69146, 289369, 231943, 356289, 76774, 276223, 155701, 76864,
    246130, 165330, 281259, 207559, 232063, 37254, 264597, 360077, 276341, 9089, 276355, 23663,
    376792, 276394, 376807, 178885, 9214, 376818, 215777, 276460, 264787, 210415, 156233, 203920,
    376833, 276490, 179289, 91125, 23957, 225374, 62751, 376850, 184702, 184732, 376872, 47724,
    60448, 319853, 376888, 376907, 307643, 297633, 174485, 349762, 329044, 264950, 204193, 9550,
    267553, 247557, 62775, 63916, 232436, 193276, 359625, 179041, 276719, 297700, 174568, 24348,
    165941, 156564, 24390, 60617, 77233, 9767]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [24478, 376918, 38716, 276842, 307864, 310110, 77518, 134074, 276860, 134104, 318852, 225703,
    265171, 77558, 356440, 315460, 187984, 257751, 318891, 342520, 293400, 376939, 234647, 265248,
    376952, 276938, 276970, 242887, 156870, 376974, 277017, 269764, 156918, 325643, 279527,
    260500, 48777, 260515, 165612, 37315, 376990, 265564, 377003, 377015, 377029, 248531, 298177,
    333339, 139758, 277222, 345833, 240334, 60977, 277241, 52203, 33930, 377044, 259052, 277254,
    308285, 277270, 277289, 252548, 238965, 377064, 33939, 377079, 135204, 277363, 377092, 377111,
    277398, 377130, 66178, 221927, 269545, 377149, 111197, 377161, 329336, 108682, 301563, 175320,
    146837, 329352, 235970, 165780, 100328, 377179, 165801, 157430, 277477, 61193, 377188, 277488,
    377200, 277550, 34182, 353604, 277583, 207944, 139809, 135760, 277587, 343047, 242092, 377216,
    326635, 175494, 48792, 324856, 377241, 162993, 247017, 277708, 277718, 277738, 26329, 217357,
    377257, 26343, 234973, 277747, 205243, 377267, 141969, 239493, 129112, 176811, 78669, 377284,
    26574, 227796]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1,
  1) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [49200, 267836, 93899, 48143, 9980, 100638, 10001, 34368, 93962, 50, 48219, 38844, 48479,
    128483, 208647, 169396, 69686, 298914, 48502, 63963, 38924, 10159, 107876, 282303, 124424,
    243484, 125120, 111549, 34447, 161230, 196404, 94103, 252726, 127365, 161247, 79129, 242107,
    94837, 68278, 66328, 298961, 142063, 100793, 235266, 210, 279276, 277855, 52740, 53564, 452,
    266669, 377300, 312791, 222460, 100877, 247977, 107076, 39463, 39592, 52727, 150356, 208750,
    64579, 259579, 79849, 193474, 39273, 123061, 27214, 147215, 11780, 248814, 79045, 34729,
    115933, 280969, 112168, 193358, 70540, 28121, 140332, 287234, 209417, 136611, 1832, 161525,
    176012, 280357, 72858, 239788, 304913, 12309, 158008, 266583, 150737, 28543, 115856, 27940,
    142173, 279583, 28336, 71060, 28361, 70522, 1141, 205837, 272419, 205695, 48618, 158419,
    167023, 52910, 37911, 127399, 115727, 11095, 222184, 68384, 28421, 1238, 286201, 14787,
    189145, 279605, 67399, 112352, 35604, 40765, 140347, 14239, 161948, 128685, 346739, 112734,
    190034, 278086, 84571, 123738, 162169, 220559, 228371, 256099, 15849, 31665, 141003, 103491,
    35044, 196007, 35858, 158207, 299060, 80102, 269888, 294033, 150768, 1627, 108810, 70837,
    196121, 300571, 108868, 226548, 70983, 208816, 79805, 266598, 158150, 170718, 96268, 35317,
    166019, 151277, 151414, 377326, 206363, 197590, 127758, 71206, 96318, 280437, 321348, 72896,
    344048, 247993, 198556, 164061, 169710, 50057, 13954, 220165, 82114, 128785, 325266, 54430,
    13133, 128813, 201167, 36342, 292471, 229368, 130064, 116431, 142289, 143120, 72131, 164473,
    201245, 209214, 239656, 103759, 268604, 170736, 15006, 84434, 375278, 164514, 46892, 247182,
    131679, 153122, 162122, 40813, 189745, 153165, 239689, 273052, 329991, 124717, 212268, 50700,
    278124, 72404, 117675, 327207, 170831, 83378, 140397, 126190, 212028, 4217, 198733, 44310,
    110169, 304836, 63416, 311192, 105091, 236285, 153337, 131113, 200569, 36653, 113405, 331722,
    338279, 137494, 18054, 312214, 61981, 178373, 218432, 190478, 362001, 343446, 175843, 83954,
    179951, 17442, 206782, 84012, 74678, 162418, 377328, 286705, 377349, 74778, 306066, 198993,
    230954, 263882, 183518, 336231, 177671, 166562, 328128, 341845, 309856, 325168, 377362,
    228684, 340160, 332737, 220946, 363235, 275916, 366109, 377390, 377401, 41885, 168033, 377411,
    247493, 328971, 276564, 207739, 377432, 377453, 138236, 284247, 45083, 377463, 265232, 249355,
    134477, 77879, 377473, 354298, 342675, 282234, 291213, 175276, 377500, 282058, 122522, 377508,
    141792, 242736, 217199, 204993]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 3, 3) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [3, 69629, 45163, 66781, 34491, 27008, 320560, 78960, 64605, 281612, 103173, 49579, 361410,
    10242, 303758, 158903, 37717, 126114, 163747, 199714, 28467, 1112, 101570, 196106, 115943,
    189545, 1817, 280399, 105261, 80450, 61774, 112373, 28434, 344046, 344233, 74298, 223583,
    187436, 29689, 2165, 29744, 53027, 113155, 284888, 171011, 43388, 377524, 369865, 377538,
    237912, 155305, 247446, 245986]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 7, 7) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34510, 27008, 166778, 34491, 27319, 78921, 266345, 26958, 161260, 34583, 178755, 361410, 10242,
    94934, 266334, 104155, 248206, 247941, 10283, 66339, 34780, 210880, 49579, 70716, 109238,
    53846, 96096, 28102, 115943, 61599, 12254, 199241, 321879, 158903, 293037, 280399, 95513,
    105261, 61774, 112373, 28434, 179059, 108295, 280885, 250211, 12851, 161551, 28875, 193680,
    74298, 187436, 201675, 175888, 299486, 261400, 53011, 36321, 54601, 242444, 72456, 235557,
    123823, 230023, 250544, 144474, 103831, 278393, 336296, 366187, 76619, 245986, 240551, 281990,
    319112, 135707, 319229]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 5, 5) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [66781, 45163, 34510, 27008, 166778, 34491, 48451, 157770, 205447, 161260, 361410, 266334,
    64605, 248206, 281612, 103173, 210880, 49579, 196106, 37717, 53846, 96096, 1817, 72033,
    261297, 268625, 126114, 254480, 321879, 1112, 158903, 95622, 61774, 112373, 28434, 250211,
    123313, 193662, 344233, 12851, 74298, 255521, 187436, 201675, 299486, 164192, 80840, 142984,
    54601, 223353, 130697, 284888, 278220, 30357, 123823, 242918, 230023, 144474, 117258, 103831,
    331342, 43388, 182957, 278393, 377524, 336296, 155305, 342086, 76619, 281990, 342662, 319112,
    135707]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 7, 5) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [3, 48107, 69629, 266334, 64605, 124449, 247941, 96096, 70716, 260954, 124583, 101069, 158903,
    266475, 115943, 189545, 82928, 315712, 112708, 190054, 16621, 279345, 163639, 113155, 245986,
    187720]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 5, 7) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [49200, 63951, 9980, 68, 34510, 26636, 208495, 10047, 94392, 124424, 78921, 26958, 127365,
    61599, 69757, 64479, 169396, 266334, 252726, 63963, 248206, 282303, 111564, 94837, 43712,
    49248, 79129, 64517, 42632, 94099, 107179, 66882, 111549, 312791, 79106, 247941, 61575, 34780,
    94015, 70209, 53430, 69978, 37761, 268006, 277841, 228, 10908, 377300, 101246, 26999, 66339,
    222460, 301768, 39592, 359954, 49563, 112098, 94934, 140332, 311575, 40565, 11888, 11780,
    210880, 10550, 261019, 27545, 266669, 280969, 180291, 26991, 39273, 659, 52638, 158161,
    112209, 248814, 180212, 169444, 48874, 10535, 109238, 28121, 104596, 268144, 95065, 177934,
    247666, 70571, 64900, 79650, 104130, 45949, 37749, 308894, 179059, 12254, 136611, 198637,
    28421, 161872, 195833, 158008, 96096, 95199, 70803, 70716, 140110, 108868, 80412, 115727,
    11103, 222184, 266598, 277909, 14823, 273308, 315607, 68484, 44598, 42725, 100998, 2281,
    199241, 287234, 27940, 142173, 95120, 1760, 115943, 1832, 95513, 12042, 208183, 37911, 176012,
    127395, 187045, 270012, 108843, 82928, 96405, 82052, 350432, 201675, 292370, 128664, 14239,
    81537, 268176, 236440, 161948, 217840, 84509, 278086, 74534, 235557, 153418, 31665, 290984,
    150768, 1627, 268469, 38223, 72803, 377560, 185796, 250211, 116236, 82887, 344048, 104696,
    247993, 128785, 55650, 13133, 229477, 112708, 261237, 96546, 61911, 292471, 229368, 116431,
    12561, 164473, 268604, 195695, 162091, 168587, 73224, 281017, 294754, 273052, 115042, 280104,
    131783, 162169, 16634, 374436, 180999, 73780, 268393, 38407, 236285, 261705, 188555, 132164,
    166056, 327224, 229808, 18054, 55290, 55484, 222691, 206816, 278230, 241082, 248016, 74043,
    51258, 5649, 209417, 1093, 35111, 54035, 28733, 35317, 81139, 12851, 294183, 221490, 81274,
    223213, 158496, 321348, 72896, 196165, 249720, 254975, 255902, 211847, 236556, 177403, 14094,
    97606, 136583, 72166, 158694, 125746, 212463, 46433, 40147, 72249, 195404, 109002, 83060,
    117490, 131633, 117586, 278099, 212268, 277989, 97751, 270026, 242444, 117675, 212313, 239698,
    40842, 73453, 226659, 72456, 270176, 169277, 73643, 278198, 83568, 72515, 107153, 137296,
    377570, 170925, 242180, 67050, 113337, 113344, 126300, 55208, 278026, 110234, 222068, 286856,
    152777, 261715, 242448, 56085, 15805, 262161, 61981, 55318, 41213, 190478, 85171, 117122,
    236941, 54684, 97008, 85816, 252924, 187532, 97027, 15978, 261810, 227839, 337892, 144474,
    103831, 270821, 294984, 261480, 304996, 152100, 5234, 377589, 363878, 278272, 283308, 287086,
    198993, 278313, 7304, 41707, 119565, 278373, 377611, 278393, 41743, 334706, 270310, 267464,
    179686, 358468, 231501, 183518, 278421, 336231, 115322, 214598, 99179, 377623, 292703, 296833,
    99231, 224982, 377642, 124233, 347198, 377649, 89476, 283712, 377677, 377689, 89585, 89613,
    103948, 196360, 22541, 352946, 377710, 285834, 377718, 341960, 306930, 76307, 238024, 168033,
    114488, 366187, 348285, 247493, 76619, 76653, 90480, 76810, 155829, 289529, 270326, 102815,
    366328, 307266, 192943, 276383, 23672, 174190, 281856, 365396, 377735, 362020, 377745, 207675,
    156188, 269328, 156207, 278649, 361845, 91089, 328945, 346156, 292848, 276564, 216037, 377763,
    165426, 227540, 242640, 377784, 246539, 290579, 240197, 216478, 249355, 278768, 377796,
    156817, 354298, 308167, 33836, 92700, 377808, 207855, 278957, 377837, 279036, 366935, 271971,
    374511, 289916, 93201, 377508, 319229, 217197, 330781, 329477, 226302, 138636, 26219, 284494,
    61395, 43529]
private theorem eq7c0 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 1, 1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat := [129123,93829]
private theorem eq7c450 : m7c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 1, 1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 1, 1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat :=
  [267836, 48143, 166778, 93962, 69686, 50, 100638, 27008, 10001, 157808, 298914, 10159, 208472,
    157807, 26900, 279276, 109300, 100793, 210, 69804, 161260, 27206, 178755, 150527, 112168,
    39463, 79080, 38924, 79045, 66328, 150356, 161525, 52727, 161247, 208647, 279856, 79501,
    46089, 282188, 112373, 108295, 10700, 115821, 1196, 280363, 28434, 258384, 196061, 193350,
    242121, 34729, 35044, 128714, 150737, 279583, 1141, 268107, 70983, 11432, 48618, 52910, 28137,
    898, 286201, 72858, 97488, 74298, 50057, 112352, 53011, 36321, 153165, 206640, 103491, 104738,
    35858, 189311, 260954, 115933, 269888, 168457, 321879, 35093, 300571, 80600, 226548, 208816,
    49941, 158419, 167023, 44805, 61774, 70645, 180437, 170718, 68583, 71206, 189145, 355303,
    198556, 164061, 279605, 13954, 35604, 65024, 36342, 201245, 128685, 239656, 164489, 31105,
    375278, 346739, 164514, 14358, 180876, 143861, 239693, 329991, 17930, 72404, 35713, 304417,
    140397, 212028, 198733, 130821, 110169, 55145, 171171, 68747, 105091, 362001, 132547, 141003,
    31837, 377851, 162418, 377328, 281106, 172297, 20868, 280569, 360701, 183639, 336296, 22674,
    120610, 351268, 207739, 377432, 361151, 77803, 134467, 253461, 207828, 210545, 92838, 291213,
    280716, 282058, 319112]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 3, 3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [48143, 100648, 166778, 26692, 279247, 27135, 45721, 69736, 123053, 272135, 107789, 260684,
    233540, 260668, 10155, 248848, 79510, 45739, 123092, 27206, 139335, 79332, 279276, 136361,
    208472, 161260, 38892, 103087, 94175, 293780, 320567, 322198, 27057, 107026, 66328, 279251,
    267984, 79080, 94320, 37579, 69880, 150326, 39327, 115654, 38809, 78977, 280, 72776, 52641,
    260992, 236087, 70245, 26839, 38924, 642, 70899, 261043, 187732, 28202, 196061, 72349, 80501,
    128714, 150737, 161504, 321879, 300273, 79539, 199738, 147434, 258384, 52727, 189188, 268560,
    80847, 206581, 73917, 96943, 288336, 37705, 377864, 12290, 129933, 269888, 46244, 150992,
    48920, 104763, 80436, 1458, 158419, 79805, 266483, 70645, 199693, 108295, 81909, 209063,
    40005, 198229, 377873, 168510, 346189, 235307, 30968, 330795, 107380, 161835, 201245, 40171,
    286968, 239669, 15075, 327212, 273075, 304417, 279372, 127636, 279649, 74470, 65229, 377890,
    255792, 53178, 279392, 362001, 123816, 226698, 327359, 236980, 16248, 181222, 31925, 193867,
    3649, 186072, 377851, 354010, 172297, 377918, 165084, 377928, 192134, 336296, 377949, 120182,
    377963, 22674, 377976, 59436, 377986, 289487, 248794, 378010, 227505, 278689, 378030, 252224,
    350718, 149691, 378040, 377473, 92869, 290793, 93860]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 1, 1) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [267836, 100648, 93962, 166778, 100638, 50, 10001, 69686, 279247, 27135, 48451, 196404, 123053,
    10159, 298914, 280, 79045, 69804, 79510, 320567, 38892, 161247, 157807, 161260, 27214, 279251,
    26839, 38924, 66328, 150356, 282190, 266458, 642, 49579, 1196, 112373, 258384, 242121, 34729,
    72776, 12131, 1477, 321879, 115821, 28434, 199693, 361410, 898, 2091, 226811, 163622, 72349,
    35044, 80102, 115933, 128714, 95386, 95653, 167023, 199738, 28137, 266483, 127421, 187732,
    378048, 288102, 97488, 164061, 50057, 13954, 261400, 80847, 280089, 206581, 31060, 330795,
    143147, 268337, 279354, 37705, 103491, 269888, 46122, 46244, 1141, 104763, 49941, 54016,
    158419, 61774, 12092, 70645, 52727, 27754, 180437, 170718, 209063, 40126, 81460, 201245,
    128685, 239656, 159168, 164514, 46893, 14358, 171136, 50686, 35713, 304417, 319378, 280143,
    279649, 212028, 4263, 198733, 74470, 110169, 239714, 377890, 241366, 171171, 105091, 96943,
    131113, 280163, 362001, 123816, 294706, 141003, 331342, 74678, 281106, 354010, 172297, 260064,
    346123, 183364, 192134, 280573, 360701, 183641, 336296, 22674, 120610, 283934, 289487, 174096,
    276328, 314236, 174192, 102903, 252224, 134467, 378040, 175081, 291205, 282058, 240937]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [48143, 166778, 43570, 93962, 26692, 10001, 279247, 50, 208503, 157808, 10159, 266345, 107789,
    260668, 45739, 123092, 222480, 208472, 108285, 109300, 161247, 260992, 112168, 161438, 94175,
    79332, 267984, 94320, 37579, 320567, 279276, 52641, 63190, 210, 79080, 150356, 279856, 279877,
    178755, 78977, 208647, 26839, 38924, 46089, 150326, 268107, 1196, 222574, 108295, 147197,
    70245, 193358, 27307, 70899, 150737, 71060, 115821, 242121, 66479, 43911, 128714, 290029,
    70983, 205695, 11432, 48618, 199738, 147434, 70645, 27754, 97488, 229348, 80847, 261302,
    330795, 201245, 40171, 206640, 30349, 37705, 35858, 377864, 260954, 44673, 269888, 161504,
    1141, 266473, 104763, 208816, 1458, 158419, 45257, 124529, 200109, 286201, 38231, 1994,
    193680, 282511, 198229, 279605, 268548, 65024, 378078, 304306, 375278, 143861, 239693, 170272,
    304417, 279372, 241334, 279649, 110169, 255792, 311460, 68747, 96943, 279923, 188529, 362182,
    53178, 280163, 188377, 30370, 377851, 162418, 354010, 377928, 245509, 378084, 279951, 106404,
    120180, 377963, 354530, 313959, 120610, 285183, 59436, 283941, 281910, 377432, 174469, 378030,
    377473, 92869, 233335, 378103, 26482, 378114, 284570]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [49200, 267836, 9980, 166778, 100638, 100648, 10001, 157770, 34510, 93962, 48451, 50, 48475,
    69686, 298914, 61599, 124424, 64479, 266334, 69804, 127365, 169396, 161247, 248206, 157807,
    161260, 205416, 111564, 312791, 94103, 66339, 34780, 69978, 27214, 66882, 66328, 61575, 79045,
    277855, 235144, 100793, 52742, 321879, 150356, 281612, 301768, 317038, 95199, 39592, 52727,
    222460, 112139, 361410, 64579, 37684, 210880, 112209, 266669, 180212, 281552, 12131, 115933,
    161533, 280969, 11780, 205626, 123061, 147215, 49579, 280357, 27545, 308894, 242121, 63986,
    12254, 96096, 61787, 28121, 95653, 168457, 1141, 115821, 140332, 28434, 104134, 158175,
    360383, 898, 34729, 299060, 125704, 123213, 115727, 12092, 112373, 258384, 72858, 226811,
    35044, 100998, 266583, 199241, 287234, 27940, 142173, 1112, 70540, 140110, 1834, 150992, 1196,
    226548, 205695, 11432, 104596, 198637, 158419, 127399, 222184, 127421, 28421, 193662, 97488,
    2091, 198556, 239788, 13954, 292370, 292310, 128664, 205751, 116431, 142289, 35858, 158008,
    28543, 269888, 1093, 1627, 28361, 108810, 167023, 52910, 61774, 37911, 11095, 158150, 45949,
    170718, 96268, 377560, 189145, 222622, 280437, 74298, 72896, 255521, 344048, 268301, 96405,
    164061, 50057, 161903, 201675, 299486, 229368, 31081, 161948, 128685, 239656, 116840, 171136,
    299533, 112734, 117563, 268337, 190032, 268625, 127280, 162169, 220559, 137296, 140435,
    239714, 206640, 268393, 113337, 236285, 313035, 235557, 256099, 153412, 31665, 362001, 378139,
    322240, 103491, 46122, 196121, 300571, 108868, 54016, 79805, 250211, 377326, 12851, 294183,
    209063, 158496, 255902, 201029, 128785, 54430, 13125, 322312, 14094, 147396, 266783, 164473,
    158694, 164489, 304306, 346739, 14358, 247182, 153122, 218285, 212225, 130697, 239689, 329991,
    97751, 50715, 83378, 319378, 195429, 72456, 126190, 270176, 212028, 198733, 74470, 44306,
    110169, 83568, 374436, 137403, 105590, 118090, 14512, 170925, 51032, 167205, 110234, 105091,
    378157, 201344, 286856, 188555, 167573, 85787, 36653, 109033, 102232, 327224, 171212, 31575,
    4921, 61981, 236941, 278220, 187532, 281706, 30357, 65696, 337892, 242918, 101496, 141003,
    144474, 103831, 331342, 74678, 162418, 377349, 74778, 172297, 165031, 360615, 278372, 367691,
    278393, 41743, 280556, 378162, 336231, 280573, 166562, 47518, 289190, 360701, 183641, 336296,
    318439, 22674, 378191, 306873, 378202, 225182, 377718, 354245, 76307, 168033, 120610, 366187,
    342086, 90480, 177168, 59739, 378216, 155825, 174096, 314236, 307266, 281856, 102819, 174192,
    365396, 373198, 378228, 165426, 207739, 377432, 378253, 141435, 138236, 377463, 265232,
    249355, 287173, 378266, 77803, 134477, 342607, 265293, 281990, 156817, 92598, 378285, 92700,
    210545, 291213, 282058, 319112, 122522, 377508, 149805, 242740, 135707, 308674]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [30, 93899, 45163, 125120, 34368, 111549, 68278, 49519, 235276, 34447, 186584, 315703, 142063,
    11241, 279276, 79501, 37717, 193474, 248814, 163357, 180179, 38924, 193350, 452, 52570,
    196007, 282188, 95386, 136611, 266598, 1238, 112168, 325266, 104738, 169227, 176012, 266483,
    344233, 378290, 112352, 72033, 40765, 14239, 80840, 280089, 143120, 142984, 209214, 170831,
    140397, 55814, 4217, 311192, 144122, 331722, 280163, 17518, 263882, 234352, 378307, 247493,
    111013, 276564, 282234, 280716, 141792, 217199, 100396]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 7, 3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [68, 139064, 125120, 27135, 78921, 282303, 111549, 42632, 123053, 68278, 100702, 235276, 126931,
    247941, 94934, 79510, 186584, 261019, 11241, 177934, 52570, 69360, 180179, 49248, 10535,
    268144, 199693, 11857, 123150, 282190, 266598, 142984, 64517, 37749, 158373, 95120, 95386,
    79650, 176012, 49651, 28137, 177355, 226799, 108937, 280931, 31060, 143147, 268176, 273052,
    239867, 35713, 72776, 254480, 46244, 95529, 266483, 27965, 273308, 267027, 280089, 159168,
    170782, 164514, 117490, 46893, 223353, 189745, 50686, 277989, 239698, 280143, 279649, 130821,
    278198, 68699, 107153, 241366, 4665, 31495, 242180, 170084, 152777, 144273, 56085, 280163,
    279411, 153515, 283308, 32688, 378324, 260064, 346123, 183364, 374920, 183691, 247493, 289487,
    23664, 267542, 346526, 377745, 197383, 377784, 342662, 378341, 138945, 280716, 26188]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 5, 1) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30, 93899, 45163, 125120, 34368, 68278, 195236, 49505, 235276, 186584, 11241, 37717, 139943,
    123053, 49308, 163357, 199693, 288019, 78939, 180179, 258427, 123150, 52570, 64517, 104739,
    150888, 95386, 205518, 142984, 48163, 158373, 254480, 95529, 49651, 266483, 72033, 378079,
    80840, 280089, 143120, 209214, 143349, 55814, 4217, 83504, 130821, 55919, 144273, 299982,
    280163, 97000, 117877, 374920, 58464, 345244, 378363, 247493, 111013, 197383, 378370, 282234,
    157150, 280716, 100396]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 7, 1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [34368, 125120, 107876, 282303, 128483, 78921, 252726, 111549, 26958, 26900, 68278, 235266,
    94837, 142063, 94934, 247941, 43635, 315703, 452, 79501, 279276, 248814, 10535, 38924, 193350,
    279856, 282188, 176012, 28137, 266598, 268199, 196007, 128714, 150737, 95386, 48618, 1238,
    112168, 270012, 112352, 35604, 143120, 143147, 268176, 153117, 273052, 104738, 115943, 280399,
    208816, 189124, 81274, 82887, 67399, 14239, 130064, 142984, 201245, 209214, 375278, 164514,
    46892, 189745, 153165, 117675, 140397, 130821, 278198, 107153, 36546, 55996, 331722, 242448,
    56085, 15805, 102287, 83954, 278272, 377328, 306066, 251688, 41705, 370870, 377611, 285834,
    378394, 366109, 364108, 351268, 377411, 247493, 76655, 102815, 23664, 111013, 267542, 378401,
    377745, 278649, 276564, 377784, 378341, 168226, 207828, 238925, 207855, 282234, 280716,
    217199, 204993, 279125]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 5, 3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [49200, 48143, 9980, 93962, 50, 48219, 48479, 69686, 208472, 10159, 243484, 266345, 124424,
    157808, 26958, 266334, 61599, 127365, 252726, 66918, 208647, 69757, 108735, 205447, 248206,
    161247, 48502, 63963, 66882, 243495, 10242, 79129, 161230, 61575, 94837, 247941, 26999,
    272008, 282303, 70209, 38924, 123092, 142063, 298961, 260814, 104391, 94175, 222480, 688,
    311575, 189529, 79884, 210, 111549, 279276, 277841, 10535, 109300, 161438, 68278, 222574,
    189514, 27733, 312791, 279856, 178755, 150326, 169446, 322450, 266669, 247977, 193474, 69387,
    39592, 10283, 39273, 42756, 68245, 659, 112168, 35447, 94934, 46089, 109238, 247674, 161525,
    280969, 48861, 196033, 193358, 158161, 248814, 242121, 28336, 71060, 158903, 268107, 1196,
    70983, 70645, 45257, 108295, 161504, 205695, 49941, 271379, 280363, 179059, 124529, 14823,
    66479, 104738, 261019, 96096, 279583, 163827, 70716, 28102, 266475, 136611, 1832, 28121,
    79650, 167023, 222184, 280976, 223271, 36342, 81541, 292501, 39126, 189311, 260954, 150737,
    290984, 142173, 294033, 1627, 70522, 48618, 208183, 79805, 176012, 11095, 266598, 14753,
    166023, 2612, 250232, 97488, 107921, 35604, 13133, 128813, 201167, 140347, 175888, 61911,
    14239, 53011, 66532, 292471, 206580, 236440, 201245, 15055, 40813, 278086, 268199, 70759,
    108358, 35858, 43911, 199241, 209417, 269888, 27940, 1093, 124583, 70837, 196121, 293037,
    1141, 108868, 115943, 272419, 11432, 280399, 95517, 208816, 158419, 68388, 28421, 200109,
    170718, 286201, 68583, 197590, 127758, 71206, 71643, 1994, 189145, 28875, 193680, 270012,
    84360, 82928, 13954, 96464, 55650, 112352, 54460, 188141, 96492, 209524, 72027, 46416, 13280,
    36321, 222258, 136583, 12561, 233715, 147471, 15006, 281017, 217848, 282521, 153165, 124717,
    190054, 131783, 123738, 107228, 137383, 126241, 15383, 206640, 31440, 268393, 320107, 229808,
    179393, 190478, 15849, 117122, 30349, 179947, 110316, 253562, 206816, 62509, 73972, 304996,
    378424, 147570, 137665, 220561, 141054, 220872, 5125, 325321, 46122, 150768, 54035, 28733,
    38223, 222782, 280885, 151277, 280911, 206363, 96318, 304208, 223192, 321348, 12927, 343927,
    82887, 344048, 254975, 3980, 341067, 29645, 247993, 279605, 128785, 325266, 54430, 177403,
    294484, 112708, 128843, 268548, 211715, 65024, 162075, 116002, 261400, 12553, 125746, 103759,
    212463, 40155, 268604, 170736, 72249, 53027, 375278, 46892, 140662, 72334, 193721, 143861,
    117586, 239693, 273052, 280104, 212268, 242444, 151672, 72362, 228263, 84571, 117675, 4121,
    304417, 113155, 241334, 40842, 73449, 262050, 195429, 140397, 362153, 212028, 102166, 278179,
    378440, 44310, 110169, 74542, 107153, 351940, 15353, 62304, 15428, 55145, 255792, 151795,
    171171, 242180, 49189, 311460, 113372, 126300, 280527, 279923, 236285, 153337, 188529, 144168,
    17211, 327224, 137494, 31606, 18054, 36729, 261820, 142440, 250544, 55484, 139167, 270821,
    181624, 103855, 31880, 62011, 85452, 233827, 262258, 315583, 152100, 5649, 102360, 50414,
    357492, 245144, 378449, 162418, 362813, 377328, 198993, 7308, 317412, 179252, 154302, 41705,
    119565, 281148, 377611, 32858, 378465, 278393, 176364, 259202, 176398, 7792, 183518, 378084,
    378482, 341845, 289232, 336314, 292703, 367000, 347198, 279951, 106404, 234397, 89476, 225036,
    38666, 215069, 306813, 377963, 257227, 377691, 328335, 89585, 89613, 22541, 219386, 283778,
    366109, 378511, 89949, 324272, 41902, 366187, 280921, 283941, 247493, 76810, 280621, 47624,
    269256, 360989, 378517]
private theorem eq17c0 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 1, 3) (0, 1, 1)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [286486, 187720, 121170, 204006, 174322, 276564, 377763, 377432, 297570, 378537, 378557, 24205,
    286510, 69304, 378575, 378583, 174697, 91711, 378599, 265145, 225719, 232644, 240197, 216478,
    356525, 134467, 240551, 77879, 253461, 234658, 377473, 185252, 359010, 168226, 122332, 207828,
    378608, 378632, 378649, 135130, 188195, 378664, 377808, 342950, 378676, 92838, 378698, 282058,
    157418, 271971, 319229, 217197, 279116, 233335, 374584, 138636, 378103, 122795, 284494, 61395,
    217314, 227729, 78653, 129123, 378719, 93829, 378114, 78693, 378730, 334237]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 1, 3) (0, 1,
  1) c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 1, 3) (0, 1, 1)
  (c17c0 ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [3, 48107, 267836, 93891, 69629, 26628, 44733, 128481, 169396, 103087, 64579, 196404, 242107,
    107876, 389, 94103, 11780, 124449, 115727, 239778, 53979, 12309, 287234, 115856, 189545, 1238,
    198556, 55639, 220165, 82114, 315712, 236556, 4101, 247182, 162122, 17930, 162169, 279345,
    220559, 327207, 198733, 126214, 206782, 363235, 168033, 238257, 76655, 23284, 245986, 207739,
    165483]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 3, 7) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [26692, 34346, 10003, 26636, 68, 78921, 298914, 107789, 45739, 169396, 10047, 208495, 38808,
    228, 79080, 43676, 26741, 61664, 27057, 44627, 228031, 268144, 94320, 34583, 293647, 177934,
    104155, 63190, 27319, 10296, 44673, 147197, 205839, 260992, 45949, 27307, 66339, 222456,
    37705, 147434, 284703, 330795, 100983, 68484, 35084, 290029, 1760, 140332, 199738, 115727,
    35313, 81139, 72858, 377326, 116228, 101746, 315712, 201675, 229348, 175916, 80847, 261302,
    84509, 180724, 132547, 74043, 287234, 95120, 270032, 64900, 48920, 81274, 223213, 211102,
    96405, 236556, 261228, 14094, 96546, 243792, 108981, 46433, 40171, 294754, 170272, 17930,
    162169, 273075, 83568, 286240, 73780, 132164, 113404, 235557, 17235, 36753, 236941, 280163,
    31665, 188377, 144474, 327359, 132707, 63654, 194315, 153581, 68806, 84299, 354010, 286111,
    164997, 256826, 306381, 245509, 378744, 257067, 323971, 99231, 377640, 120180, 313959, 341960,
    314060, 155298, 281235, 59436, 66052, 281427, 189099, 225732, 53302, 308167, 279747, 240672,
    33910, 243431, 278957, 330781, 298722, 127228, 284570]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 1, 5) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [267836, 38844, 26628, 10001, 34510, 128483, 298914, 78921, 49248, 169396, 69804, 228, 94103,
    26900, 44733, 100793, 66328, 34583, 27214, 27319, 129716, 180212, 104130, 111564, 150356,
    210880, 44673, 150527, 177934, 898, 11780, 43704, 452, 1238, 45949, 104155, 377300, 107876,
    66339, 222460, 603, 52727, 43635, 115727, 180291, 72858, 81274, 201675, 84509, 190034, 17930,
    162169, 311192, 153418, 31665, 304913, 235445, 103491, 158207, 12254, 115933, 287234, 28361,
    70540, 64900, 80600, 140332, 226548, 37911, 81139, 377326, 72896, 196165, 198556, 164061,
    220165, 82114, 236556, 229368, 130064, 116431, 164473, 128685, 46433, 346739, 247182, 162122,
    329991, 50700, 72456, 198733, 83568, 36546, 73780, 304836, 63416, 36653, 113405, 235557,
    319396, 83954, 222691, 144474, 281519, 270310, 336231, 336296, 341960, 168033, 351268, 238257,
    76655, 245986, 207739, 249355, 279747, 210545, 207855, 278957, 135707]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 3, 5) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [3, 48107, 26636, 208495, 26692, 10003, 196404, 128481, 94483, 43676, 177934, 287973, 107789,
    287375, 103087, 315968, 44627, 175749, 107872, 94071, 66339, 61664, 26741, 260992, 100983,
    1238, 198556, 315712, 53979, 44673, 70879, 189545, 205839, 95279, 199738, 64946, 220165,
    261228, 185906, 4101, 84509, 17930, 162169, 220559, 189832, 280163, 175971, 132425, 152909,
    85384, 132707, 63668, 334612, 103872, 84299, 363235, 314060, 155298, 245986, 289476, 378761,
    66052, 285200, 378772, 281427]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 1, 7) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [40, 9980, 63056, 38764, 34386, 195204, 34379, 260646, 48475, 27057, 162, 45721, 260668, 78977,
    27135, 161303, 139064, 272135, 260697, 94041, 78921, 39084, 26771, 45739, 10242, 107004,
    69790, 69804, 37579, 199419, 69880, 445, 79064, 426, 27108, 293780, 10296, 94394, 10155, 338,
    49270, 44584, 69937, 243485, 567, 79208, 260812, 43733, 42958, 311428, 79510, 103275, 312154,
    748, 148676, 68268, 310733, 136377, 298942, 79332, 659, 169444, 70110, 28539, 129933, 158035,
    70803, 63684, 29281, 94906, 128581, 70245, 28733, 376020, 315691, 177920, 27588, 161438,
    378795, 1496, 199598, 142778, 11882, 169522, 35840, 290984, 895, 260842, 115867, 1645, 127395,
    1217, 260906, 39593, 136361, 195833, 68377, 260954, 158103, 80383, 64900, 260892, 115709,
    52641, 258384, 80625, 115761, 70638, 158150, 260988, 94756, 46244, 115943, 147434, 104130,
    1261, 44750, 101206, 101558, 162034, 71075, 28488, 53826, 52861, 49974, 63200, 261033, 95482,
    79702, 97330, 261043, 12042, 28102, 68570, 29384, 2427, 109640, 143048, 280119, 81371, 189160,
    209511, 163949, 168502, 81421, 30968, 163366, 151539, 125233, 1863, 303966, 64972, 28750,
    261059, 267848, 200842, 62126, 38152, 54100, 123294, 81733, 170699, 43006, 3829, 252805,
    261100, 142863, 258439, 39935, 30820, 54253, 228094, 2599, 159062, 268274, 270797, 211102,
    211542, 261178, 378808, 71355, 180618, 162052, 201675, 30931, 195311, 261237, 152149, 151477,
    83055, 96541, 261248, 123616, 261400, 17792, 130486, 80847, 244014, 236440, 161835, 143153,
    131601, 110127, 170272, 143269, 153315, 229726, 180690, 105675, 229592, 15520, 372516, 84978,
    189883, 85027, 152008, 370728, 261715, 69081, 132711, 36816, 48590, 16248, 193867, 259630,
    42987, 80915, 5321, 205909, 378817, 2460, 269988, 222730, 30814, 325769, 261504, 29518,
    178780, 280977, 151277, 261529, 108386, 39939, 223173, 236109, 205942, 261580, 95745, 209118,
    198229, 82052, 97580, 2827, 101384, 13133, 95830, 3034, 147376, 40708, 29855, 101428, 81462,
    46416, 97622, 367315, 261302, 138765, 54980, 31102, 123710, 73279, 84467, 160975, 261939,
    15075, 131725, 236798, 233892, 378833, 152298, 378852, 165871, 17919, 261996, 123730, 270157,
    178977, 229915, 107460, 56331, 137246, 40259, 74425, 137259, 127636, 193766, 40308, 74504,
    292331, 55041, 212539, 262105, 262115, 144012, 250474, 252864, 365426, 206003, 4380, 113243,
    291032, 170422, 377890, 218046, 147503, 201287, 255796, 249531, 261663, 51032, 62326, 55877,
    83654, 55228, 177948, 137463, 261685, 218077, 55923, 233925, 218082, 161012, 85008, 140932,
    261434, 177433, 261753, 206728, 53178, 236980, 39808, 85836, 188562, 178804, 302555, 144483,
    72688, 56511, 85459, 338215, 74230, 113572, 96190, 38223, 124624, 261151, 81272, 222622,
    261542, 13835, 68600, 56276, 28920, 14876, 2833, 96444, 176951, 136707, 96546, 110076, 272899,
    262335, 105388, 16464, 137065, 167414, 46893, 261593, 131633, 170260, 262015, 262047, 159269,
    131846, 40842, 105457, 46451, 116923, 131882, 16720, 189832, 188355, 65145, 262378, 111933,
    241266, 281033, 278173, 218331, 67209, 195903, 200403, 288223, 260279, 105683, 113301, 67050,
    98066, 262138, 82677, 259769, 356816, 62509, 105214, 170591, 262262, 17638, 140568, 85568,
    248244, 178428, 255686, 261315, 43024, 2576, 28875, 124690, 84625, 3073, 273100, 44310,
    107153, 82688, 4881, 260100, 132750, 348760, 262422, 309271, 262457, 250818, 262464, 218620,
    320203, 218633, 171379, 262502, 190728, 262540, 262563]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [262588, 236060, 196771, 378868, 132996, 317083, 137853, 287688, 260229, 221576, 144859, 378881,
    378909, 262659, 133127, 255010, 230212, 378919, 378932, 285006, 285008, 223857, 230332,
    237479, 262767, 145184, 378945, 230413, 19009, 378967, 201810, 262794, 6085, 86581, 256307,
    262867, 295629, 262890, 262902, 378987, 237571, 262924, 378994, 262931, 141235, 262975,
    262979, 32197, 263002, 65898, 288692, 145541, 237669, 41489, 57095, 362673, 47272, 344519,
    6575, 263043, 110542, 310811, 6660, 335096, 202631, 133903, 263372, 263408, 263434, 379010,
    62615, 251463, 332216, 379025, 171992, 62668, 191381, 379041, 379056, 194715, 210079, 6853,
    263495, 378449, 32623, 230906, 263590, 263621, 339719, 263679, 196910, 263680, 245243, 379073,
    263696, 88279, 313672, 263824, 281147, 165030, 379101, 32892, 58337, 269198, 231413, 379118,
    172760, 379130, 263923, 88804, 360649, 210163, 69522, 379138, 290476, 367096, 367802, 89305,
    264198, 264218, 173203, 324034, 379166, 264259, 89476, 335035, 245732, 41837, 264275, 196360,
    379182, 379184, 328373, 350586, 22624, 377710, 285151, 129034, 341960, 285165, 311378, 335051,
    89948, 320993, 283872, 238072, 379205, 240081, 320349, 179026, 264351, 90160, 379230, 247774,
    186260, 315908, 329838, 269230, 76510, 99523, 379235, 349448, 326171, 326801, 23231, 8711,
    264480, 8726, 264506, 242617, 276114, 155645, 23328, 219445, 264518, 264537, 355086, 353246,
    334066, 379259, 241808, 318605, 264579, 77038, 41982, 115342, 379265, 316661, 297336, 23764,
    379286, 349559, 221808, 215840, 328876, 264757, 264783, 162768, 264787, 264950, 363858,
    264985, 99899, 33754, 265008, 45699, 60586, 180126, 9632, 9683, 265068, 33778, 316529, 179903,
    265077, 265100, 359476, 221830, 9869, 265107, 77421, 317336, 265145, 225674, 265171, 100104,
    356462, 232623, 124281, 265200, 265221, 225795, 331470, 265286, 276981, 265302, 265350,
    122013, 363511, 379305, 265376, 280240, 379320, 238681, 246614, 134612, 216657, 92267, 51984,
    134658, 379330, 301361, 265433, 134698, 258988, 379349, 354600, 285343, 257891, 92476, 292068,
    379368, 247803, 157018, 185238, 353541, 258045, 277208, 265603, 265632, 265669, 324797,
    286146, 135204, 135279, 169123, 233047, 265750, 185437, 265786, 106825, 265818, 175277,
    185493, 315561, 265855, 265859, 265891, 157368, 329356, 308542, 379384, 93638, 324911, 236122,
    325121, 379405, 353669, 136017, 258356, 93765, 266166, 353772, 329591, 266233, 279190, 266266,
    266278, 78695, 284570]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [267836, 53384, 37520, 100648, 26692, 68, 34448, 169396, 79080, 78775, 267984, 94423, 233540,
    107766, 37558, 127365, 124416, 10047, 26753, 100798, 260684, 10213, 78909, 266458, 38892,
    42632, 63151, 208472, 79106, 282308, 268006, 10125, 268044, 94934, 208674, 320567, 208495,
    27871, 277841, 236141, 70059, 252726, 35173, 52638, 187045, 268076, 39536, 199790, 1012,
    310695, 53894, 79537, 39154, 235144, 127376, 104352, 125639, 169245, 11750, 68290, 63721,
    37883, 79805, 176012, 11109, 136345, 104377, 112244, 45984, 272367, 49495, 27754, 123180,
    208193, 104221, 255599, 249965, 179059, 199693, 107082, 42725, 1570, 1760, 150992, 1458,
    199738, 128738, 287453, 169580, 187732, 101540, 53887, 79940, 28137, 311575, 11888, 338097,
    44598, 377864, 128714, 95120, 70706, 1441, 268469, 266483, 1332, 114909, 293972, 158175,
    221455, 127014, 236425, 127043, 71171, 164012, 67160, 236556, 255677, 268332, 287803, 14094,
    82269, 36373, 36404, 217985, 30013, 170925, 268393, 110206, 243178, 176185, 15642, 68484,
    12201, 266848, 2281, 30717, 199241, 48920, 79650, 105322, 29319, 136947, 63336, 304378, 12726,
    12749, 36144, 325009, 3876, 81909, 71692, 158480, 82025, 322346, 267020, 294484, 346189,
    268559, 315607, 46433, 268604, 143774, 300433, 220531, 140670, 327212, 212313, 268678, 54997,
    188474, 149231, 83568, 65229, 14460, 243924, 242180, 341144, 5523, 143479, 143501, 3366,
    261705, 108322, 85090, 56085, 268214, 61706, 80622, 80513, 28208, 268144, 3745, 69225, 211592,
    272713, 46301, 116703, 35317, 177009, 176860, 379416, 28802, 189188, 223213, 201020, 71734,
    197264, 229477, 54447, 116729, 164156, 71409, 136737, 201222, 299486, 108965, 48361, 211564,
    72106, 268176, 270925, 72205, 222199, 72320, 268351, 278124, 355320, 104991, 169985, 83309,
    127311, 115079, 83365, 125886, 233768, 55800, 140390, 72456, 198712, 362158, 74485, 73588,
    140423, 73668, 379435, 73705, 113230, 267859, 268409, 131032, 167532, 250690, 132164, 319396,
    152813, 229808, 242448, 55290, 273720, 367247, 132804, 268704, 123935, 379445, 341204, 379471,
    86061, 171446, 290966, 44924, 171508, 268803, 259786, 149515, 242472, 315774, 196798, 316590,
    262735, 248295, 379472, 293327, 379493, 268915, 211188, 133327, 6006, 258607, 356910, 249075,
    290428, 244785, 379507, 379532, 115229, 268981, 244851, 319652, 191233, 237710, 267350,
    267366, 283125, 118981, 354010, 379544, 253273, 41707, 323864, 188818, 32932, 58323, 362978,
    280548, 253692, 338792, 328390, 89702, 379553, 173502, 379581, 366141, 339154, 283865, 192544,
    120584, 379592, 321019, 379610, 110942, 264358, 166911, 379629, 339219, 379643, 337792,
    336459, 289321, 99611, 289331, 173896, 59708, 238427, 289487, 192881, 33494, 90731, 379657,
    99743, 379665, 264663, 269321, 90980, 367197, 160173, 379686, 91801, 379704, 350718, 156809,
    281988, 135119, 207855, 302116, 238965, 277341, 258164, 379714, 100246, 33956, 66178, 269523,
    269545, 298452, 269576, 314728]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -1, -1) (0, 1, 1)
  c23 = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [48451, 157752, 26636, 266334, 63968, 111549, 157945, 280, 26958, 64517, 37536, 69757, 228,
    123092, 69819, 61575, 66882, 78860, 193335, 34564, 10179, 248206, 10487, 312791, 27214,
    301768, 322198, 211476, 123053, 43712, 43874, 157977, 269961, 103016, 94320, 150326, 158379,
    80436, 303128, 260992, 266561, 158010, 269888, 70571, 64930, 236087, 42572, 48189, 80578,
    140110, 136611, 205869, 70377, 111829, 3802, 72803, 55650, 292370, 28973, 54477, 270176,
    73917, 17100, 249557, 53948, 12184, 97309, 80102, 1275, 107071, 39390, 209417, 1627, 1164,
    198637, 74285, 311101, 185746, 222574, 11375, 46137, 272528, 2371, 81665, 180520, 181234,
    299197, 36207, 209063, 220482, 96492, 112708, 128664, 140158, 31060, 159153, 161948, 294754,
    270124, 237113, 233880, 16484, 84509, 178280, 218005, 239698, 304417, 84601, 83429, 273413,
    117716, 374436, 270953, 30161, 286856, 229768, 236921, 40391, 159534, 198783, 111709, 320759,
    18792, 282944, 191145, 87784, 256775, 327955, 270310, 225182, 336356, 379736, 33939]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -1, -1) (0, 1, 1)
  c24 = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26581, 52544, 48451, 64517, 534, 228, 127259, 123088, 272232, 69622, 34510, 266345, 208154,
    69819, 94320, 27214, 322198, 104331, 49283, 150283, 100857, 220329, 338059, 79521, 38820,
    266403, 27307, 379757, 150326, 107143, 44782, 107130, 179232, 180277, 111811, 193335, 180179,
    80578, 39530, 185746, 53913, 44563, 48189, 70658, 158010, 158379, 70856, 163777, 12092, 28437,
    222574, 258407, 107918, 111829, 193933, 84362, 166802, 46382, 151613, 131616, 161568, 73899,
    270614, 27038, 195344, 70571, 40549, 28596, 170625, 223104, 177389, 196499, 29495, 71152,
    187069, 308948, 294216, 292397, 61877, 3993, 161874, 343384, 5340, 112469, 379771, 211861,
    29810, 140158, 237113, 124721, 188481, 198750, 83670, 40391, 152024, 271637, 379776, 267290,
    267980, 191145, 269733, 87784, 162465, 323855, 327955, 21599, 159883, 22821, 186247, 207545,
    348003, 349513, 360099, 379807, 225721, 350724, 308004, 326236, 377044, 319044, 138408,
    269808, 135452]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -3, -3) (0, 1, 1)
  c25 = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [26581, 52544, 166778, 266334, 48451, 64517, 280, 228, 69622, 69757, 208154, 266345, 52570,
    61575, 45360, 34510, 322198, 10179, 66882, 49283, 123053, 43712, 150283, 260771, 115902,
    104331, 27214, 68506, 198637, 220390, 107143, 248206, 48236, 39390, 80436, 279572, 53913,
    269961, 111811, 48598, 80578, 39530, 321879, 136611, 115915, 70856, 185746, 161374, 112373,
    180245, 107918, 379811, 193654, 209063, 151613, 131616, 115101, 132087, 67293, 85086, 45216,
    80102, 195344, 140110, 70571, 260850, 205884, 303128, 236087, 170625, 272528, 223104, 81665,
    180520, 127068, 196499, 54358, 313163, 61877, 128785, 293233, 103344, 379771, 201688, 48983,
    31060, 161948, 294754, 270124, 152254, 117712, 188481, 171172, 243962, 162000, 315050, 40391,
    159534, 270614, 354197, 312285, 267980, 191145, 270633, 269733, 87162, 20945, 197968, 256775,
    58468, 270310, 155265, 207545, 379824, 350724, 168192]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -1, -3) (0, 1, 1)
  c26 = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [111268, 26581, 52544, 10080, 48213, 26636, 69622, 111545, 78860, 123092, 248206, 66882, 150283,
    61575, 312791, 193335, 266345, 136312, 48200, 115902, 26816, 38820, 150326, 107130, 179232,
    108295, 293736, 94320, 104331, 379757, 160792, 39390, 39530, 266598, 27307, 44673, 129997,
    35111, 64940, 53913, 61642, 107310, 109672, 188254, 196499, 72803, 84362, 65213, 131063,
    37604, 12184, 195344, 1164, 136611, 44782, 163777, 28437, 222574, 43813, 170625, 177389,
    299197, 130403, 39693, 187069, 46382, 29810, 272874, 31009, 206601, 81574, 40155, 237113,
    180883, 242444, 124721, 101446, 270203, 67295, 152538, 73899, 220191, 162342, 18054, 85999,
    171360, 379844, 87784, 162465, 75276, 256775, 270310, 21599, 270527, 378084, 159883, 350724,
    326236, 319044, 269808, 234830]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -3, -1) (0, 1, 1)
  c27 = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [26581, 63950, 43538, 37509, 66873, 160675, 52544, 43566, 69622, 127259, 43570, 94423, 34510,
    94245, 534, 208502, 266352, 34655, 109172, 266335, 64529, 37558, 27072, 107789, 111811, 10283,
    150283, 38839, 49293, 266345, 63594, 94443, 69836, 112084, 111326, 103045, 139842, 142072,
    195999, 79106, 42571, 104331, 38892, 260729, 220329, 44563, 233548, 379757, 10347, 303768,
    205470, 208678, 252726, 125587, 35292, 69819, 70008, 27758, 299957, 107016, 104352, 11109,
    266540, 104377, 107082, 303062, 266403, 39442, 112252, 199547, 205626, 78909, 63151, 150350,
    115933, 53894, 28292, 53702, 70318, 107143, 63190, 272232, 127376, 1308, 35225, 115829, 12092,
    196021, 107918, 64664, 44021, 28670, 70706, 222574, 169572, 258407, 158379, 70775, 39385,
    39530, 95199, 195344, 1332, 158958, 68290, 78939, 28065, 12201, 266848, 35410, 1615, 53887,
    39536, 11502, 70856, 11103, 266483, 49590, 53913, 128738, 170625, 193933, 302504, 152279,
    127087, 70662, 54057, 268214, 45216, 1289, 28222, 35980, 1760, 28187, 79634, 11835, 150992,
    70976, 125780, 199771, 40549, 266886, 292424, 180547, 196499, 36143, 285503, 242026, 3876,
    13580, 29495, 71152, 294216, 12975, 161872, 293257, 28973, 301808, 267027, 267052, 299486,
    187768, 371278, 163423, 266783, 127823, 180832, 72227, 131616, 130603, 83088, 143810, 290070,
    83241, 104991, 248966, 137367, 126268, 211012, 4635, 15542, 54658, 188529, 15789, 242448,
    270614, 101540, 35924, 80527, 1441, 196093, 193886, 70571, 188392, 95271, 208183, 185746,
    317746, 270059, 221441, 223104, 177389, 12651, 29405, 80655, 256047, 116667, 189702, 12726,
    325009, 80771, 130171, 71548, 272720, 54319, 179439, 197264, 268271, 158327, 101173, 240747,
    61877, 291558, 267005, 294484, 338097, 82269, 208928, 164156, 65031, 351043, 43083, 288281,
    136737, 379858, 65335, 39771, 140188, 317601, 82445, 217695, 266764, 130028, 335587, 180636,
    151603, 233715, 104944, 294498, 17825, 222199, 195404, 130627, 228365, 83114, 196609, 112764,
    244309, 16621, 130877, 161568, 188481, 30013, 16945, 31395, 16976, 15468, 250394, 171172,
    159445, 5523, 280427, 73899, 14551, 273476, 195709, 176184, 147822, 273220, 83739, 107541,
    152710, 190435, 152743, 85060, 166408, 85090, 229618, 248016, 266842, 233827, 200663, 68794,
    315130, 143680, 138859, 285452, 85522, 5277, 74219, 112872, 98404, 84315, 379886, 123931,
    144658, 36896, 348860, 331747, 284960, 86061, 124818, 331799, 379776, 182185, 317303, 133332,
    106059, 267308, 379892, 379507, 270656, 269048, 267366, 271055, 148315, 354774, 115262,
    172101, 379905, 353954, 263558, 379922, 162465, 354010, 37059, 379945, 172573, 323868, 176372,
    379955, 207400, 286055, 379553, 324191, 89929, 333041, 360099, 271935, 165373, 207704, 138935,
    318891, 134279, 350724, 281990, 174857, 326236, 353561, 377044, 157501, 354633, 267625,
    378114, 271317]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -3, -3) (0, 1, 1)
  c28 = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [267836, 37520, 78775, 48213, 100648, 208472, 123088, 34448, 26692, 27307, 208495, 268044,
    10213, 357738, 42632, 94934, 293972, 199693, 35173, 266458, 320567, 150326, 243517, 124416,
    64752, 95331, 208193, 1458, 136345, 49495, 212480, 123180, 28361, 53799, 199790, 158161,
    29319, 140221, 348732, 12749, 36144, 81091, 116703, 35317, 193654, 81909, 189188, 71692,
    158480, 319445, 143231, 284851, 113230, 267859, 132087, 44901, 5564, 152813, 132859, 132927,
    351124, 118981, 379969, 339154, 379657, 339320, 90980, 379995, 378599, 258057]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -5, -5) (0, 1, 1)
  c29 = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [69606, 34329, 303, 27307, 123088, 26692, 129664, 26999, 61575, 44615, 107810, 101237, 26747,
    1477, 784, 199404, 69723, 150326, 267674, 243517, 104115, 221079, 27564, 267658, 95331,
    128730, 1689, 284651, 205920, 142866, 379816, 96507, 236185, 259256, 131578, 179481, 212480,
    64769, 12184, 150844, 43683, 101571, 53799, 247116, 270873, 130384, 223158, 189188, 71820,
    14044, 40059, 319445, 269674, 360300, 101914, 147653, 140673, 284851, 187183, 285751, 65540,
    49189, 351968, 139563, 351124, 267770, 173406, 257249, 379995, 185034, 93845]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -7, -7) (0, 1, 1)
  c30 = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [267836, 26594, 37520, 34329, 48451, 208154, 94201, 100648, 208495, 64517, 69723, 44615, 1477,
    199404, 129664, 94934, 320567, 266621, 42632, 287984, 10125, 266458, 161483, 64752, 267658,
    128714, 68506, 267674, 379816, 179481, 304835, 30179, 64769, 123180, 95331, 70837, 1689,
    227849, 28137, 220390, 299094, 149926, 29319, 270873, 12749, 116703, 176855, 266725, 189188,
    220485, 71820, 158539, 236185, 101912, 259256, 14332, 29890, 250513, 85086, 351968, 139563,
    132859, 351124, 380004, 257249, 108148, 379995]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -5, -7) (0, 1, 1)
  c31 = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [69606, 111268, 9955, 37520, 78775, 48213, 208472, 34329, 26692, 27307, 82, 61575, 268044,
    64448, 129664, 26999, 123088, 380, 784, 199404, 26747, 150326, 208193, 147197, 95331, 1423,
    53799, 35123, 199790, 1458, 136345, 284651, 379816, 212480, 68484, 12184, 267658, 43683,
    111853, 311575, 247116, 81325, 269674, 40155, 143214, 143231, 151670, 282199, 67295, 139563,
    132859, 351124, 353838]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -7, -5) (0, 1, 1)
  c32 = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [267836, 26581, 43546, 26594, 100648, 37520, 52544, 48451, 64517, 534, 69622, 52570, 127259,
    69723, 44733, 266345, 208154, 111811, 34510, 266458, 64529, 100857, 27038, 79106, 220329,
    357738, 320567, 180179, 42632, 79521, 104331, 38892, 94934, 322198, 208495, 150281, 94423,
    27072, 44563, 49293, 266403, 52638, 70059, 123053, 107016, 115933, 12092, 10125, 272232,
    49248, 185746, 112252, 287984, 70318, 220390, 293972, 123180, 158958, 28292, 272370, 199693,
    107918, 107082, 78909, 28361, 1332, 303866, 187732, 235144, 70662, 68506, 293034, 70856,
    176012, 28137, 128738, 258407, 78939, 45216, 48598, 279572, 70837, 79650, 53894, 53913,
    271484, 71171, 158327, 152024, 270614, 64752, 128714, 80622, 80513, 28208, 321879, 1441,
    288041, 39536, 150992, 227849, 79537, 271380, 49590, 161374, 111829, 196499, 71152, 271500,
    379416, 179356, 189188, 294216, 71734, 209099, 61877, 236185, 136737, 317601, 266783, 151613,
    127823, 180840, 131616, 179481, 355320, 83241, 132097, 131032, 198750, 271600, 83771, 152743,
    166408, 40391, 113416, 15731, 56085, 80578, 53887, 1760, 195344, 79940, 95386, 70571, 125780,
    42868, 74285, 199738, 266483, 205884, 300248, 149926, 136449, 170625, 317746, 221441, 29319,
    260170, 266873, 193933, 2371, 223104, 196472, 45426, 136547, 189702, 12726, 29483, 36143,
    3876, 13580, 81119, 116703, 259703, 193654, 71643, 272720, 50439, 81909, 71692, 158480,
    201020, 3942, 271557, 36269, 268271, 2031, 101173, 313163, 67160, 350432, 163131, 13072,
    103344, 290149, 54447, 287803, 194104, 164156, 82312, 54507, 288281, 267027, 29810, 175888,
    268560, 201222, 299486, 48983, 187768, 82445, 211564, 101912, 104944, 222199, 195404, 14332,
    84406, 143810, 161568, 317700, 126268, 359344, 151794, 171172, 243962, 380024, 44901, 186933,
    5578, 14551, 181087, 85068, 85086, 123931, 379445, 132927, 86061, 290966, 354197, 379532,
    189388, 267980, 191145, 270633, 267338, 244837, 380043, 255135, 380004, 270656, 269733, 87162,
    118981, 354010, 172328, 253273, 45659, 323855, 251938, 176372, 58468, 21896, 379955, 207400,
    254858, 361259, 339154, 379592, 379610, 333041, 380048, 379657, 259503, 349619, 379995,
    380065, 160169, 350724, 168192, 290624, 281988, 252276, 157067, 78492, 138408, 66178, 279013,
    217024]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -1, -3) (0, 1, 1)
  c33 = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [166778, 108708, 68, 34448, 34525, 69686, 280, 37558, 27289, 10179, 180212, 26753, 10213,
    104352, 199241, 198424, 27214, 260771, 208674, 161483, 252726, 63151, 48236, 147235, 150933,
    27754, 12201, 287234, 199790, 112373, 49495, 161948, 103459, 176185, 140110, 61774, 127043,
    95708, 226744, 127068, 36144, 325009, 176860, 339655, 206478, 54358, 247160, 128785, 268333,
    269610, 48361, 29890, 270124, 118023, 170925, 152792, 317844, 379471, 380091, 256775, 108148,
    183995, 120584, 378599, 207855, 258114, 308308, 239077]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -1, -5) (0, 1, 1)
  c34 = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [160675, 108708, 45774, 10283, 38839, 43566, 43570, 69686, 94201, 103045, 111326, 205470,
    233548, 252726, 260729, 104352, 69819, 63151, 260771, 208674, 28304, 1477, 196021, 42571,
    94443, 28065, 39385, 267674, 266540, 107130, 27758, 69836, 44615, 161483, 64664, 104430,
    12201, 268214, 35410, 112547, 199771, 112373, 107143, 68290, 266725, 12973, 103459, 250513,
    102192, 176184, 54057, 39530, 28670, 35988, 193886, 95271, 103385, 1689, 380100, 116671,
    226744, 348732, 38177, 270873, 325009, 187069, 339655, 220485, 240747, 266995, 301808, 379858,
    259256, 17825, 29890, 44255, 290070, 104991, 228372, 137367, 30179, 284960, 331799, 379776,
    249973, 74991, 257249, 108148]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -3, -7) (0, 1, 1)
  c35 = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [108708, 68, 78960, 34525, 100685, 45774, 94201, 69686, 280, 109229, 27214, 112228, 26753,
    37644, 27289, 48236, 266605, 199436, 198424, 1477, 150933, 42571, 101045, 260771, 96096,
    112547, 103385, 266540, 27754, 69836, 161483, 147235, 104430, 80541, 39385, 287234, 112373,
    267697, 266725, 12973, 103459, 372239, 176185, 27308, 53968, 1093, 299012, 39619, 61774,
    161350, 38177, 194003, 270873, 36144, 271512, 101322, 168884, 321359, 240747, 54358, 101199,
    247160, 322312, 268333, 301808, 46383, 170200, 130463, 168444, 29890, 270124, 44255, 290901,
    17892, 118007, 228372, 4635, 250513, 170981, 102192, 30179, 144567, 357240, 74991, 224580,
    291119, 380117, 108148, 120584, 257504, 378599, 221895, 308308, 239077, 330128]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -1, -7) (0, 1, 1)
  c36 = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [160675, 68, 34448, 26692, 124416, 37558, 10047, 198424, 27214, 233548, 193335, 205470, 26753,
    10213, 208678, 104352, 252726, 63151, 260771, 266540, 69819, 69836, 70706, 27758, 64664,
    12201, 158379, 199790, 103385, 28437, 169572, 107143, 68290, 49495, 12822, 12975, 269610,
    130603, 176185, 242448, 38820, 35173, 54057, 268214, 39530, 1093, 28670, 1458, 104377, 158175,
    142998, 127043, 116667, 36144, 325009, 187069, 54319, 339655, 240747, 3993, 301808, 266739,
    48361, 268604, 17825, 104991, 4635, 250513, 195709, 261705, 317868, 379471, 331799, 379776,
    267366, 249973, 263558, 58323, 349513, 378599, 174857, 319044]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -3, -5) (0, 1, 1)
  c37 = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [111268, 26581, 66873, 37520, 69622, 26692, 78775, 82, 127259, 48213, 27038, 124416, 169396,
    34448, 266345, 34655, 193335, 10283, 178918, 208472, 180179, 37558, 107789, 26999, 61575,
    63151, 252726, 104331, 123092, 38820, 139842, 142072, 380, 27307, 208678, 236141, 268044,
    136312, 150326, 48200, 136345, 26786, 125587, 104352, 11109, 107130, 112252, 784, 147138,
    26747, 270736, 127376, 35225, 27758, 108295, 147197, 28202, 111811, 294033, 1308, 35980,
    199790, 104377, 63190, 78939, 379757, 208193, 187045, 61642, 222574, 94320, 37883, 1423,
    53894, 28596, 53913, 311575, 107076, 49495, 35818, 39530, 269888, 42725, 1332, 158161, 64664,
    70658, 68484, 12184, 266848, 125639, 70706, 28187, 35111, 53799, 1164, 68526, 1458, 79537,
    199738, 266483, 196499, 375451, 315607, 229874, 143231, 282199, 46500, 97309, 80527, 270032,
    195344, 80386, 150992, 208183, 44782, 187732, 188163, 170625, 221441, 177389, 63336, 292424,
    81091, 136650, 39693, 259742, 71171, 379416, 12822, 187069, 81909, 116257, 84362, 81325,
    72106, 40155, 17825, 131616, 130603, 217989, 72362, 327212, 212313, 130877, 65229, 126268,
    83595, 31395, 31440, 84937, 142409, 131063, 147822, 220191, 315050, 18054, 218166, 268214,
    2281, 35924, 80622, 35084, 28208, 70976, 163777, 11095, 28437, 105322, 2371, 127014, 136947,
    127043, 80655, 81724, 240480, 247116, 29487, 325009, 130171, 127736, 71548, 300393, 2011,
    308948, 223213, 46169, 46382, 379858, 29810, 39771, 201222, 299486, 254935, 140188, 317601,
    272874, 268604, 237113, 130627, 180876, 72320, 180883, 196609, 104991, 212480, 16621, 267859,
    31280, 16945, 67295, 152538, 268409, 15542, 5564, 73899, 200522, 181087, 271600, 267888, 4853,
    108322, 85090, 221435, 162342, 15789, 242448, 62379, 312916, 248016, 68794, 252990, 270858,
    5277, 322700, 278260, 330011, 273720, 47196, 85999, 268704, 320413, 374655, 380142, 380157,
    379844, 137799, 351124, 18953, 230428, 267308, 379507, 106113, 362644, 380172, 145396, 86913,
    319652, 380190, 267366, 271055, 380207, 380212, 274703, 172101, 379905, 341609, 353992,
    162465, 197968, 263780, 180061, 21211, 355951, 58323, 231407, 330494, 380227, 380252, 21646,
    380258, 270527, 338792, 159883, 160173, 318891, 350724, 308004, 324604, 326236, 269456,
    359003, 298176, 207855, 260620, 302116, 319044, 269808, 135349, 234830, 314728, 176924,
    266111, 127228, 298798, 157501, 78675, 104046, 378114, 353838]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -3, -1) (0, 1, 1)
  c38 = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [69606, 267836, 52544, 79080, 68, 26636, 94423, 10080, 26753, 235260, 66882, 38892, 79106,
    42632, 64448, 10125, 43813, 78860, 94934, 180175, 39536, 128738, 80068, 166802, 222199, 78951,
    199712, 28073, 160792, 44673, 129997, 111853, 266598, 36144, 3876, 151310, 152224, 222881,
    113230, 242180, 86061, 354010, 311822, 154403, 238965, 78496]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -5, -1) (0, 1, 1)
  c39 = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [69606, 52544, 68, 9955, 34510, 282303, 64529, 208502, 266352, 63594, 38892, 310, 64448, 103045,
    150283, 267639, 94319, 293736, 284651, 79884, 42571, 70008, 220329, 79106, 35123, 12092,
    266524, 199547, 43813, 38839, 44563, 35410, 111853, 115829, 128738, 344226, 151310, 266783,
    151670, 69836, 54057, 28073, 160792, 95331, 150844, 266473, 39536, 12651, 180572, 242026,
    205739, 294216, 166802, 28886, 197264, 269674, 351043, 136737, 267052, 223326, 151603, 222199,
    127087, 143214, 15370, 316552, 130980, 132859, 284960, 86061, 331799, 379922, 154403, 377015,
    353561]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -7, -3) (0, 1, 1)
  c40 = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [267836, 37509, 52544, 94423, 534, 208502, 26753, 79080, 68, 49293, 34510, 64529, 38892, 180175,
    103045, 70318, 79106, 150283, 220329, 179059, 42632, 94934, 266403, 114909, 10125, 123180,
    39536, 70856, 79805, 243517, 199693, 69836, 160792, 28670, 128738, 43813, 293972, 193933,
    71152, 166802, 110198, 44563, 1570, 53887, 185746, 28292, 258407, 223104, 36144, 242026, 3876,
    116703, 189188, 71692, 294216, 197264, 151603, 124721, 113230, 15642, 152024, 271637, 270614,
    132859, 86061, 331799, 258607, 379922, 354010, 253273, 21599, 253692, 379969, 207400, 156809,
    281988, 353561, 377044]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -5, -3) (0, 1, 1)
  c41 = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [69606, 34346, 26753, 68, 26636, 9955, 34510, 79080, 249, 282303, 208502, 63588, 310, 266352,
    303690, 64448, 103045, 94319, 293736, 66882, 39536, 284651, 48452, 78860, 220329, 193371,
    35123, 36144, 180175, 54057, 28073, 44673, 38097, 111853, 199547, 80068, 266916, 73914,
    193322, 69836, 160792, 45230, 52811, 129997, 266473, 12092, 43813, 13520, 242026, 3876,
    200950, 151310, 269674, 351043, 272668, 222199, 105395, 315731, 132859, 182638, 127953,
    283363, 379922, 311822, 238967, 78545]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -7, -1) (0, 1, 1)
  c42 = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [267836, 53384, 166778, 63056, 100648, 195204, 48451, 34510, 63107, 127365, 103016, 123053,
    52570, 27135, 69757, 69804, 64479, 272135, 64517, 78909, 10125, 94392, 10155, 10179, 26938,
    268006, 139064, 280, 66339, 94099, 34780, 27289, 161260, 66882, 43712, 49248, 111564, 39074,
    26771, 104074, 48236, 27214, 69941, 38809, 79208, 260812, 277855, 125624, 136258, 42958,
    260771, 248848, 79510, 79521, 287961, 243160, 94768, 621, 125568, 322198, 70059, 243126,
    64064, 61787, 300571, 127395, 28137, 1093, 28208, 150561, 112209, 53682, 199241, 1012, 268144,
    220390, 221987, 11888, 288019, 12092, 129802, 39154, 11750, 49122, 80436, 176012, 52727, 1477,
    287234, 28539, 288041, 79650, 266483, 249965, 199693, 125704, 321879, 95199, 1760, 71085,
    74285, 185746, 187732, 111829, 63721, 80102, 80622, 70837, 112373, 287984, 235144, 80578,
    53887, 150992, 27754, 195835, 68506, 140110, 1689, 49590, 158958, 12254, 11156, 80412, 266554,
    227849, 12290, 95386, 70571, 260850, 79805, 61774, 11502, 130105, 96190, 126969, 44828,
    288067, 288063, 29487, 39947, 223173, 299406, 201020, 96428, 2211, 277948, 201084, 292370,
    189627, 61831, 81665, 127043, 288083, 142192, 45426, 127068, 222730, 272713, 30814, 12726,
    142130, 176860, 250211, 12839, 288102, 299380, 272121, 209063, 2644, 176030, 71668, 71692,
    72865, 97521, 54358, 360417, 67160, 377873, 211847, 128785, 64995, 201062, 2886, 175884,
    103344, 322312, 95830, 54447, 4070, 163618, 235307, 272636, 40126, 266783, 103447, 164473,
    268176, 158694, 200383, 130571, 195404, 14332, 162091, 46893, 15075, 85658, 72515, 113228,
    374436, 137296, 73867, 62326, 50202, 28625, 132164, 291687, 212613, 235557, 85171, 271654,
    271580, 166454, 227839, 97108, 303966, 69225, 242386, 95708, 54808, 288149, 211742, 198657,
    36144, 300312, 112342, 379811, 195657, 43024, 151414, 71630, 96318, 28827, 294183, 158494,
    158496, 112660, 321396, 197264, 268274, 211542, 164061, 40040, 13072, 293233, 151205, 261363,
    379771, 346189, 236185, 151547, 272874, 125237, 130502, 229368, 206581, 31060, 180649, 151613,
    304306, 294754, 270124, 220541, 131661, 171136, 268337, 325787, 15092, 97712, 152298, 50686,
    355320, 45336, 270153, 112783, 35713, 105424, 218300, 129347, 282670, 105445, 46451, 226678,
    299563, 222931, 338253, 270176, 153264, 117699, 117712, 262115, 4380, 15303, 229726, 179521,
    241366, 365511, 53135, 249531, 67293, 108056, 151794, 242180, 105683, 243962, 167195, 51032,
    159454, 67050, 113372, 29063, 4808, 144131, 273498, 218073, 212757, 189883, 176185, 218082,
    162000, 312983, 152678, 273200, 167573, 300679, 85787, 30247, 331723, 17270, 97008, 278222,
    102287, 153515, 380279, 288336, 380296, 267156, 206816, 144474, 149331, 208235, 36804, 256047,
    266709, 81720, 248904, 81274, 81288, 46347, 168502, 250147, 272812, 254512, 272668, 96556,
    201222, 299486, 292471, 147396, 315607, 44228, 228365, 282458, 115042, 16529, 83309, 84601,
    288299, 83405, 40875, 233770, 83442, 288201, 222964, 212028, 98033, 140423, 137267, 44306,
    159333, 16834, 4318, 212539, 188481, 113243, 377890, 288223, 260279, 170925, 31495, 45547,
    143479, 82688, 320107, 40391, 152792, 18036, 159534, 152813, 69081, 56085, 15805, 181700,
    303280, 85816, 206766, 47079, 55422, 84012, 273593, 82758, 54430, 211715, 123371, 54980,
    71492, 164501, 170260, 131886, 261621, 83477, 72456, 49189, 241418, 54684, 62454, 325248,
    171300, 190600, 305076, 244404, 365563, 355393, 309271, 273856, 380318, 288415, 352049,
    262540, 195494]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [354197, 268803, 337429, 367431, 196798, 248674, 268847, 380324, 147994, 18557, 237291, 288524,
    144971, 329702, 378919, 148036, 288550, 270246, 284992, 379472, 18854, 380342, 211188, 230361,
    5947, 6006, 380358, 282995, 145322, 372454, 201862, 288617, 19156, 356910, 249085, 283041,
    6332, 268981, 380377, 288645, 202074, 270633, 244851, 133528, 288677, 288692, 177610, 368423,
    380386, 57148, 87074, 6513, 380004, 380404, 267350, 288720, 288745, 57305, 271771, 47324,
    98766, 145857, 256488, 274571, 344760, 288810, 288821, 224071, 118717, 148270, 149626, 271779,
    344818, 142516, 213851, 228466, 356950, 380420, 74678, 74696, 153708, 274860, 380439, 291739,
    230923, 159677, 380449, 281106, 288905, 380477, 74834, 20800, 339719, 380491, 288927, 219230,
    228553, 128075, 119160, 7008, 274977, 99036, 380503, 362906, 251635, 275028, 380522, 119272,
    327909, 318237, 338466, 380537, 323694, 154207, 380557, 301028, 245300, 340429, 289040,
    289061, 380574, 354092, 75329, 253273, 311834, 45659, 183252, 380579, 32892, 321518, 323873,
    380604, 380617, 188826, 159806, 58337, 21534, 7739, 289110, 283581, 380628, 380641, 263947,
    154557, 379138, 252156, 88934, 380663, 119710, 214626, 376562, 360686, 33103, 380673, 22062,
    289215, 360701, 166600, 289232, 289253, 380702, 367815, 275573, 380706, 89249, 186153, 99287,
    183995, 102707, 249904, 377718, 354245, 380735, 341941, 339151, 341980, 155265, 237970,
    242225, 22833, 339154, 283872, 76307, 380747, 120584, 379610, 245851, 376747, 366187, 173655,
    264351, 215360, 380752, 186262, 168052, 380773, 339962, 166917, 380793, 59551, 310011, 289308,
    380801, 215548, 289331, 380827, 377986, 246046, 59739, 240889, 360930, 380833, 380849, 289429,
    59775, 241786, 289487, 232024, 207559, 121097, 184404, 156021, 259659, 47672, 366328, 380867,
    23659, 23664, 281856, 380889, 380907, 257502, 289580, 297336, 203736, 174243, 380925, 346526,
    264783, 90980, 351597, 276490, 187668, 289603, 111047, 328945, 289631, 204028, 342405, 216037,
    184732, 376872, 91185, 289647, 91226, 156319, 121388, 376888, 91303, 289663, 324484, 380930,
    379995, 134074, 225674, 276860, 134104, 279490, 246539, 232640, 257789, 289734, 24844, 77730,
    281990, 276981, 156817, 379368, 175081, 92612, 289795, 285374, 135119, 377044, 78492, 135279,
    333431, 234788, 100246, 239077, 289827, 380946, 298366, 335361, 289861, 25895, 289894, 289916,
    266000, 204809, 135707, 135760, 380970, 298603, 135814, 289923, 380990, 333581, 308674,
    326635]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [49200, 26577, 100621, 68, 100638, 37536, 78783, 157770, 48163, 10001, 69686, 78852, 169396,
    34448, 34525, 157815, 10207, 125523, 100702, 42572, 78939, 266334, 139833, 61599, 63151,
    61575, 248206, 126931, 34564, 69808, 27194, 49308, 66328, 272227, 34873, 128606, 301768,
    222460, 375998, 281612, 45949, 199386, 180212, 316923, 229048, 361410, 266561, 11780, 103146,
    140003, 150356, 39236, 123213, 42799, 104134, 34905, 37890, 69723, 44598, 1141, 49608, 150888,
    208702, 299101, 180179, 242121, 42725, 95105, 898, 95286, 147108, 254480, 282190, 115933,
    53799, 49651, 272368, 158175, 11375, 63986, 11076, 28434, 96096, 208193, 49493, 158373, 1570,
    61706, 115867, 95359, 1423, 1112, 291510, 198147, 1834, 68528, 67002, 140332, 53756, 104596,
    115727, 261151, 313163, 2099, 127280, 31423, 28647, 4906, 100998, 107071, 290026, 46244,
    12004, 123252, 95529, 150935, 258384, 35163, 54274, 177355, 50057, 13954, 2908, 108937,
    236556, 288181, 226805, 380997, 247746, 129337, 136737, 270814, 280089, 82454, 143147, 161948,
    29890, 17854, 117527, 143846, 102013, 220559, 278004, 137325, 137403, 15464, 63379, 139497,
    268393, 31506, 286856, 236285, 273507, 338277, 255956, 256099, 144273, 331342, 66468, 80501,
    39521, 1599, 63684, 115838, 150912, 311101, 222184, 158150, 108386, 12851, 179338, 101322,
    285688, 12885, 222622, 261542, 3935, 206438, 104696, 280119, 96405, 236531, 239788, 96440,
    151140, 340955, 338087, 201675, 103666, 287803, 14094, 71437, 267027, 96576, 48361, 142984,
    128685, 109002, 72259, 170782, 273347, 31120, 223353, 16484, 194122, 211940, 268625, 118023,
    228372, 262103, 267869, 61938, 270216, 140435, 239714, 381022, 15445, 268411, 73876, 170981,
    295047, 3316, 280153, 188555, 137483, 229768, 69060, 327224, 61981, 187145, 190512, 175843,
    247144, 85238, 65234, 273234, 337892, 274828, 381025, 214262, 32688, 376452, 256775, 263752,
    260064, 278372, 381043, 21252, 183392, 381064, 374920, 58464, 291859, 280573, 347078, 381083,
    326026, 289190, 183641, 336296, 22183, 22200, 281782, 192534, 225182, 332853, 371440, 186213,
    155368, 186240, 381088, 378216, 381115, 381128, 198093, 99680, 33545, 267542, 174192, 291967,
    307367, 276460, 156233, 378228, 381144, 197383, 215937, 276549, 227495, 342416, 24071, 232375,
    91756, 91763, 257751, 134331, 24822, 91864, 51914, 149691, 100183, 342662, 279527, 248531,
    359049, 42384, 381156, 291205, 62892, 280733]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [30, 50, 10213, 37520, 157752, 45163, 260646, 34685, 129708, 312791, 279246, 125120, 45198,
    157780, 94290, 150241, 195236, 160727, 204, 426, 279572, 139939, 34368, 124424, 163357, 64579,
    49915, 82052, 27159, 168457, 115821, 161533, 280357, 28421, 109376, 112163, 143120, 36546,
    68984, 298914, 1496, 142173, 28121, 1196, 42870, 158427, 142785, 103618, 126075, 28920,
    350432, 279602, 329636, 292310, 209214, 68699, 313035, 229791, 41695, 208389, 292259, 23957,
    381174, 277270, 290730, 377179]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [40, 111281, 108708, 208495, 45774, 279246, 10213, 129708, 37520, 150281, 260646, 101045, 42632,
    27159, 150241, 161350, 49283, 266458, 163357, 317099, 38892, 161483, 52638, 70377, 78921,
    123180, 261033, 279572, 70856, 109401, 136361, 68984, 128714, 46694, 1196, 27568, 142785,
    35625, 201194, 381188, 74542, 157851, 260954, 115943, 199738, 199648, 289951, 261531, 82052,
    350432, 279602, 163140, 151500, 40708, 268560, 261400, 136583, 278060, 217825, 152254, 261922,
    229590, 67509, 263696, 381213, 381229, 269184, 376775, 90783, 379657, 292259, 77637, 138236,
    377784, 146359, 324797, 290730, 66178]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [30, 108708, 37520, 45163, 260646, 312791, 101045, 279246, 157780, 125122, 42632, 45198, 150241,
    195236, 49283, 94559, 160727, 204, 108776, 139939, 208467, 10332, 163357, 266458, 1496, 49915,
    185736, 112163, 142785, 78847, 157851, 268209, 128714, 168457, 272170, 258439, 292310, 81610,
    170974, 68984, 142173, 279572, 123192, 28251, 115821, 1196, 161533, 292182, 261531, 81909,
    222808, 103618, 126075, 236504, 272467, 279602, 166259, 151500, 201194, 327310, 40708, 339680,
    295026, 248044, 98135, 144214, 229791, 381213, 58255, 90783, 379657, 184500, 292259, 377003,
    290730]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [30, 40, 108708, 129708, 37520, 157752, 100772, 208495, 10213, 205416, 426, 42632, 38892,
    266458, 195236, 78921, 142785, 124424, 52638, 27159, 128714, 279572, 109376, 201194, 229791,
    157807, 39390, 168457, 28121, 1196, 161533, 226548, 28421, 82052, 350432, 292310, 252864,
    229590, 63445, 170516, 378324, 41681, 379657, 377003, 277270, 66178]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [40, 26577, 26594, 43546, 38764, 68, 108708, 34379, 78977, 45774, 100638, 162, 48163, 111811,
    10025, 34525, 220082, 69723, 260646, 79106, 101045, 109229, 69686, 266458, 163357, 27871,
    310706, 78939, 38892, 43733, 126931, 42632, 298942, 52638, 94423, 49293, 112228, 208495,
    157851, 150281, 94934, 161483, 659, 45721, 199436, 1496, 53913, 78921, 27308, 27108, 260954,
    94756, 229048, 27568, 161350, 161438, 101206, 70856, 11270, 272370, 199648, 107082, 136361,
    94041, 96096, 95261, 42738, 260988, 258384, 123180, 128714, 290984, 129933, 12018, 162034,
    67006, 289951, 180179, 260842, 282190, 115933, 39536, 115761, 42868, 161374, 300248, 130463,
    143147, 278060, 152254, 158373, 112272, 52861, 44750, 48598, 279572, 46244, 63684, 80383,
    1645, 268469, 125780, 128738, 158150, 150933, 52641, 267697, 258439, 261529, 81909, 12885,
    236109, 313163, 151500, 376126, 43107, 268560, 381188, 101912, 161948, 130536, 103459, 127823,
    168444, 262335, 40171, 280476, 131633, 196597, 278124, 290070, 228372, 55228, 67533, 67069,
    152743, 85068, 255956, 64752, 45216, 1570, 68377, 39852, 115867, 95120, 97330, 261043, 115943,
    123252, 64900, 147434, 271484, 136449, 1863, 80956, 2371, 196472, 149132, 54100, 136547,
    269988, 38177, 196499, 261100, 3876, 271500, 271512, 2011, 101322, 189188, 123604, 45484,
    327257, 222622, 220783, 261542, 54851, 36269, 206478, 211102, 280115, 261359, 350432, 46839,
    247160, 163131, 180618, 101818, 288181, 101407, 43070, 290149, 226805, 255714, 268333, 35625,
    287803, 163140, 164156, 30968, 38334, 72033, 288281, 82423, 254503, 136737, 261400, 81460,
    290163, 124964, 243311, 136583, 272111, 269694, 180840, 84406, 302353, 137138, 143263, 118023,
    250474, 355328, 365426, 255788, 179537, 48992, 15468, 197492, 325044, 270602, 229791, 315108,
    152008, 370728, 85086, 144567, 181771, 86061, 369605, 381236, 267980, 378994, 65898, 360211,
    43393, 371988, 354010, 270300, 313672, 58195, 287092, 269184, 176372, 21536, 58468, 210163,
    21797, 280573, 379184, 227383, 108148, 378385, 339122, 285165, 379581, 155282, 364817, 231923,
    178584, 238024, 379592, 174190, 379265, 219527, 379657, 381251, 379665, 236268, 381275,
    381282, 138236, 350720, 290624, 221895, 271946, 265603, 324797, 381308, 66178, 381313]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [48123, 37520, 169396, 37536, 78852, 266334, 284599, 37644, 49270, 63976, 10207, 186886, 26753,
    10213, 180212, 128606, 248206, 61575, 103275, 247976, 38819, 68984, 1834, 104134, 44598,
    80541, 39521, 53756, 198637, 79539, 11178, 44655, 158175, 53856, 270871, 261554, 270814,
    16484, 131725, 256099, 10129, 69808, 61706, 29281, 46694, 115821, 115838, 28434, 299101,
    49495, 194003, 127725, 223213, 54123, 168884, 96405, 82052, 187683, 201675, 198542, 243775,
    30983, 280089, 72349, 290901, 340921, 301923, 295047, 327224, 338277, 194429, 32688, 332557,
    291119, 225182, 90783, 250036, 264663, 23800, 149691, 176721, 175342]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [52544, 37520, 26852, 266345, 94201, 534, 100685, 27038, 107004, 100857, 49270, 27072, 198424,
    10213, 44584, 445, 39385, 107016, 37644, 80513, 1217, 208467, 64529, 103275, 80541, 140315,
    1332, 104130, 247976, 68984, 266403, 80625, 299078, 115915, 103385, 266605, 260906, 270873,
    61877, 209217, 131725, 83771, 68759, 272232, 53968, 79702, 1275, 29281, 299012, 70318, 64972,
    266873, 194003, 43006, 12775, 13580, 206439, 163852, 168884, 158327, 101173, 240747, 12973,
    82052, 65031, 301808, 29810, 211564, 290901, 17892, 196609, 356843, 301923, 250513, 102192,
    161007, 271600, 17159, 166408, 315050, 206728, 317844, 262924, 270656, 379073, 224580, 231168,
    323855, 291119, 336604, 259503, 378599, 381329, 308359, 330128]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [48123, 52544, 125523, 534, 78847, 48806, 93962, 27038, 100685, 150241, 34694, 186886, 63976,
    248206, 93997, 180212, 38819, 61575, 320148, 103275, 128602, 1217, 357137, 208467, 69907,
    44018, 161525, 266605, 104134, 247976, 361410, 68984, 94479, 266403, 104739, 80625, 140315,
    299078, 53756, 115838, 198637, 272170, 11178, 44655, 270873, 209217, 131724, 290901, 17892,
    83771, 70767, 80541, 1261, 70966, 46694, 129888, 115821, 28434, 294123, 147441, 194003,
    103596, 179338, 168884, 101173, 12973, 96405, 187687, 359980, 167080, 71872, 243775, 280089,
    356843, 267887, 198750, 295047, 271600, 17159, 338277, 315050, 381349, 270656, 90783, 250036,
    184500, 308359, 176721]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [34386, 52544, 37520, 169396, 266345, 27038, 107004, 266334, 445, 45739, 104352, 26753, 10213,
    180212, 28733, 37644, 49270, 266403, 103275, 128602, 248206, 44584, 61575, 80513, 115915,
    104130, 44598, 80625, 198637, 260906, 158175, 379416, 131725, 83771, 79702, 101558, 266873,
    81733, 189702, 43006, 13580, 223213, 261554, 96405, 82052, 359980, 378808, 101384, 201675,
    243775, 236440, 105388, 67209, 181087, 315050, 206728, 262924, 270656, 263043, 379073, 256775,
    381370, 231168, 291119, 99667, 264663, 257504, 207855]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [26577, 34310, 26602, 111281, 100621, 48123, 108708, 48806, 100638, 48163, 93962, 208495,
    260646, 49505, 45774, 279246, 157780, 157815, 61552, 37559, 101045, 112228, 266334, 139833,
    69723, 125523, 49283, 78847, 150281, 34525, 125122, 69907, 68984, 136208, 34694, 150241,
    27194, 49308, 139975, 266458, 208467, 126931, 93997, 42632, 163357, 157851, 63976, 242121,
    10451, 186886, 266428, 128606, 248206, 316923, 27688, 38819, 10332, 104134, 27441, 199436,
    180212, 272370, 199710, 299101, 247976, 266561, 161483, 1074, 311066, 229048, 112163, 94041,
    61575, 104342, 282190, 53913, 44655, 208702, 49470, 199648, 161350, 27308, 150356, 268209,
    1496, 49608, 123213, 11270, 357137, 46694, 1834, 53756, 267665, 289951, 53856, 95286, 101206,
    96096, 158103, 123252, 79539, 124623, 266605, 28434, 11178, 180179, 123180, 44750, 115933,
    128714, 1591, 115867, 279572, 28102, 158247, 115943, 161525, 104596, 198637, 272170, 14908,
    226805, 35625, 313023, 98135, 66468, 104739, 64752, 69441, 46244, 108810, 70819, 150888,
    63686, 198147, 64900, 115821, 67006, 115838, 42868, 127421, 255545, 29405, 112948, 270871,
    258439, 14807, 2011, 222808, 45484, 71254, 261542, 168884, 71307, 313163, 261351, 294247,
    350432, 101807, 247160, 279602, 294478, 2908, 151500, 381188, 152254, 223353, 16484, 143861,
    15146, 301923, 381022, 105040, 267887, 15464, 198254, 198750, 67533, 295047, 65620, 270602,
    304587, 152743, 85060, 255956, 256099, 70767, 272092, 107071, 260954, 70966, 261043, 205705,
    268469, 54016, 150912, 150935, 272432, 130293, 196472, 109620, 236429, 294121, 247870, 38177,
    194003, 267697, 80811, 124648, 261531, 250648, 277928, 320079, 12851, 81909, 179338, 285688,
    12885, 125799, 327257, 321359, 126075, 36269, 280451, 206478, 211102, 96405, 236531, 222843,
    187683, 166259, 108937, 293257, 338087, 176951, 101818, 288181, 161907, 163140, 239591, 82423,
    40708, 130463, 30983, 124964, 142984, 127823, 180832, 168444, 109002, 152256, 151619, 167425,
    112734, 117563, 143846, 131724, 143263, 130720, 340921, 355328, 140435, 170417, 180683,
    288307, 137403, 46468, 126264, 41082, 15445, 139497, 325044, 113301, 111609, 170981, 248648,
    140865, 280153, 259769, 294866, 137483, 101482, 229791, 338277, 301995, 315108, 370728,
    187145, 47067, 252924, 290240, 381379, 152883, 208540, 281706, 273234, 15999, 16004, 85298,
    294706, 337892, 226698, 17531, 250809, 118183, 293292, 123947, 369605, 357517, 374151, 191247,
    291045, 263696, 381213, 269198, 332557, 374920, 58468, 291859, 154527, 363119, 381405, 326026,
    347089, 183641, 328157, 108148, 245772, 225182, 378216, 291920, 381115, 356307, 155776,
    381421, 189039, 90783, 250036, 289562, 379657, 184500, 381428, 291979, 90824, 381450, 381251,
    193030, 215937, 276549, 121294, 91235, 349718, 24071, 381275, 138236, 290624, 33832, 270553,
    337019, 290685, 290730, 291205, 66178, 378698, 175342]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [30, 49200, 45163, 68, 78783, 10001, 42572, 34365, 37536, 272227, 157770, 63151, 301768, 195236,
    49220, 61599, 34564, 66328, 11780, 27272, 140003, 375998, 42725, 34905, 44598, 61706, 49915,
    1423, 28251, 53799, 45949, 139939, 2828, 3316, 168457, 150875, 68528, 293874, 140332, 11375,
    103618, 104696, 129337, 262103, 31423, 170974, 28647, 144214, 273515, 289190, 99680, 292259,
    302083]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [40, 43546, 68, 34365, 34379, 220082, 100685, 38764, 94423, 78977, 111811, 94479, 1217, 27272,
    49220, 27871, 52638, 39353, 38892, 94756, 78921, 79106, 266403, 44018, 162034, 293874, 125780,
    128738, 2828, 123723, 356843, 67069, 1261, 52861, 129933, 28251, 115761, 293893, 70856,
    104382, 161438, 147441, 170152, 189715, 271500, 103596, 236109, 82025, 12973, 101407, 43070,
    268560, 136583, 236447, 209217, 84406, 290901, 152008, 315050, 381349, 270656, 210163, 379184,
    99680, 292259, 381460, 302083]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 34365, 129143, 272227, 34564, 37536, 49220, 61599, 63151, 94479, 277818, 330897, 140003,
    1217, 11780, 111811, 27272, 375998, 44018, 109401, 331595, 125688, 293999, 1261, 150962,
    28251, 293874, 139939, 103596, 180595, 236109, 2828, 169722, 272772, 3316, 67069, 98146, 1423,
    123192, 150875, 169227, 140332, 293893, 116081, 147336, 221459, 170152, 271490, 71656, 103618,
    104696, 12973, 299412, 268560, 61934, 107153, 212560, 261639, 15567, 40379, 132273, 132309,
    177638, 381349, 260578, 210163, 381473, 99680, 381460, 302083, 381490]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [40, 68, 78783, 10001, 38764, 42572, 34564, 169396, 37536, 272227, 94423, 301768, 26753, 310706,
    38892, 52638, 136361, 27568, 10129, 79106, 27871, 375998, 109401, 78852, 42725, 61706, 28251,
    125780, 158175, 45949, 3316, 44598, 1423, 95261, 70856, 49493, 116081, 82025, 82052, 177355,
    167080, 293513, 101407, 136737, 268560, 261400, 81460, 81537, 136583, 269694, 137065, 270207,
    270216, 179537, 229590, 268411, 40379, 28647, 381516, 262464, 86061, 65898, 381533, 210163,
    291119, 99680, 219527, 292259, 77637, 381313]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [40, 9980, 68, 38764, 37536, 37520, 169396, 34448, 129708, 78783, 228, 63968, 208495, 26958,
    266334, 78852, 27057, 284599, 10213, 53430, 69736, 26753, 94041, 79106, 42632, 38892, 61575,
    42572, 266458, 45360, 69790, 78921, 301768, 52638, 27871, 128602, 94423, 565, 659, 34873,
    320567, 10129, 248206, 94934, 95105, 303128, 44598, 279572, 177920, 39327, 158373, 282190,
    260988, 11882, 180212, 150356, 261017, 115727, 11178, 199598, 115709, 261033, 290984, 49651,
    11540, 236311, 104130, 158175, 299101, 229040, 266561, 45949, 42725, 70856, 272370, 269961,
    317099, 39593, 136361, 236087, 1570, 61706, 128714, 46244, 64900, 208193, 199738, 258384,
    187497, 53864, 129933, 95120, 115943, 54016, 376020, 11375, 130293, 96096, 115867, 1441,
    79940, 1834, 268469, 199790, 44796, 128738, 70377, 49495, 27568, 149033, 266872, 2371, 127014,
    236425, 63336, 261100, 277905, 378048, 201675, 288183, 14094, 82269, 128664, 143147, 261922,
    131725, 67209, 65229, 74542, 187794, 111609, 144277, 53948, 260842, 68528, 104596, 198637,
    28585, 311101, 28733, 272432, 84343, 5321, 180520, 181234, 12749, 261151, 185762, 211102,
    82025, 96405, 82052, 350432, 236556, 340955, 103666, 101407, 136737, 261400, 81460, 109002,
    131633, 194122, 72349, 16601, 262015, 217870, 239698, 115079, 279649, 140782, 83568, 252864,
    14460, 180683, 243924, 268393, 341144, 286856, 236285, 327224, 218117, 362182, 15765, 177435,
    144254, 63684, 115838, 1458, 158150, 150933, 27588, 1863, 3745, 116061, 196472, 30820, 281657,
    292297, 271512, 54274, 81909, 222622, 310193, 261542, 223213, 196165, 270797, 209129, 13133,
    229477, 96492, 30968, 376126, 40708, 268560, 48361, 81537, 136583, 292501, 236440, 161948,
    35386, 159168, 137065, 97700, 117490, 16484, 170272, 278124, 178280, 279354, 169985, 262047,
    127312, 73453, 279376, 226659, 273100, 55804, 140390, 198716, 241276, 362158, 4263, 74485,
    281033, 149231, 73649, 278198, 267869, 229590, 268411, 131032, 55228, 295047, 233927, 69060,
    229791, 43357, 262464, 381545, 379445, 356855, 379471, 86061, 292563, 144788, 213043, 198845,
    195515, 144859, 253788, 194515, 322891, 18665, 316590, 248295, 237479, 372165, 376174, 251224,
    376259, 230500, 376275, 262924, 267980, 106134, 378994, 191145, 256393, 86941, 65898, 295822,
    182430, 291045, 374230, 274828, 283308, 110624, 153755, 159661, 354010, 172297, 248400,
    292208, 196910, 87978, 88279, 256775, 41681, 260064, 381229, 269184, 270310, 280569, 381565,
    47486, 183564, 286053, 89718, 377710, 225182, 376705, 335051, 371440, 238024, 257321, 379201,
    264358, 166911, 315908, 337735, 120743, 8561, 90450, 292716, 264419, 292720, 326171, 342150,
    8726, 289352, 23429, 376775, 264518, 264539, 381115, 281259, 241808, 77038, 121143, 307262,
    376792, 174190, 379657, 381255, 379665, 379824, 264663, 276460, 207655, 269328, 378228, 91756,
    377784, 187984, 265248, 149691, 354298, 33836, 157018, 92700, 324797, 33939, 66178, 381313]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [49200, 26577, 108708, 100772, 10001, 157752, 100638, 157949, 124424, 34564, 252726, 282303,
    426, 49283, 63151, 10207, 34525, 222460, 281612, 70422, 196404, 69808, 375998, 42799, 361410,
    377300, 204, 126931, 147108, 242121, 39390, 1196, 266598, 28434, 272227, 158008, 115933,
    95359, 28121, 28421, 898, 272758, 313163, 273308, 292886, 247746, 130203, 220559, 4665, 69360,
    100998, 80501, 39521, 1112, 1627, 123252, 140332, 95286, 142785, 326669, 163982, 108386,
    300325, 101322, 206438, 247993, 2091, 50057, 108937, 226805, 280089, 17854, 170782, 117527,
    262103, 61938, 140435, 132083, 63432, 217902, 67509, 188555, 273507, 61981, 214262, 32688,
    376452, 374920, 58464, 174192, 365396, 197383, 242640, 91763, 257751, 350718, 146359, 381576,
    207855, 291205, 146828]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [26581, 108708, 34386, 37558, 34379, 107004, 78977, 267984, 100638, 260697, 220082, 34525, 162,
    63151, 282308, 260646, 298942, 45739, 426, 150283, 45721, 49283, 293780, 103275, 70422,
    126931, 49270, 12201, 162034, 44655, 161438, 252726, 44584, 35840, 266598, 115933, 39536,
    104221, 69723, 147235, 123180, 260954, 48598, 80625, 1627, 80383, 161374, 147434, 28434,
    11270, 266497, 261529, 2827, 83055, 269694, 84406, 262105, 270207, 268425, 255956, 95482,
    39848, 101558, 261043, 123252, 42868, 70638, 255599, 268076, 80915, 13468, 205909, 54100,
    81733, 43006, 196499, 267697, 261504, 379416, 220783, 313163, 378808, 267020, 226805, 112708,
    163140, 261237, 29890, 262335, 167414, 152254, 378852, 355328, 365426, 255796, 113301, 206728,
    53178, 270614, 341204, 312285, 32197, 287092, 58468, 378385, 339122, 285165, 379581, 379592,
    207545, 379265, 350718, 350724, 207855, 100229, 381156]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [26577, 108708, 34379, 78977, 45774, 267984, 48163, 34564, 27308, 100638, 260646, 34525, 220082,
    38819, 49270, 147108, 298942, 126931, 49283, 150283, 109229, 43733, 292403, 163357, 69808,
    161483, 272227, 375998, 242121, 44655, 100998, 136289, 361410, 377300, 69723, 78939, 10207,
    260954, 115933, 147434, 28434, 157851, 150393, 123180, 80501, 1496, 39521, 67002, 64930,
    79539, 11270, 52641, 289951, 95286, 261529, 206438, 35625, 247746, 201194, 152254, 140435,
    325044, 255956, 69686, 254480, 69441, 261043, 123252, 301864, 80915, 69393, 337169, 12636,
    112954, 267697, 127725, 101322, 255382, 313163, 101807, 108937, 226805, 163140, 151500,
    108025, 96576, 280089, 381188, 262335, 278060, 217825, 290070, 130750, 113301, 67509, 61981,
    381591, 123947, 194429, 312285, 251067, 362655, 67665, 280184, 32688, 376452, 270300, 263696,
    183392, 374920, 58468, 231501, 378385, 379581, 379592, 257410, 250036, 91763, 146359, 381611,
    221895, 291205, 146828]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [34379, 26636, 157752, 37558, 233540, 157949, 111549, 107004, 107766, 78977, 26692, 267984,
    260697, 34564, 38819, 63151, 426, 124424, 10207, 123092, 252726, 45739, 103087, 282303, 49270,
    268044, 298942, 70480, 45721, 293780, 103258, 301789, 104221, 260668, 147108, 375998, 35840,
    79539, 94660, 11109, 268076, 158010, 261043, 64930, 11076, 255599, 208472, 150393, 209417,
    101558, 1627, 147434, 114909, 52641, 68570, 130121, 255545, 3802, 55650, 130203, 280104,
    127636, 36553, 115473, 12201, 2281, 68377, 260954, 1112, 136611, 140332, 48920, 95529, 39619,
    208183, 70638, 205869, 266598, 311575, 95286, 272528, 211592, 147450, 261504, 158981, 379416,
    255382, 164012, 247993, 322346, 267020, 381629, 112708, 287803, 261237, 83055, 96615, 262335,
    167414, 180876, 84509, 218005, 327212, 282689, 222993, 188474, 181429, 278173, 270429, 255796,
    15520, 167532, 30161, 236921, 242448, 206728, 53178, 61981, 178156, 282944, 18988, 267366,
    41707, 379581, 336356, 59436, 276105, 90575, 377735, 350718, 381611, 207855, 146828]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [68, 9980, 48143, 78783, 26636, 26692, 285425, 180175, 266345, 124416, 26958, 10080, 260668,
    10047, 208495, 27045, 293736, 26753, 193335, 208472, 45739, 94394, 10155, 169396, 107789, 204,
    35173, 66882, 61575, 66339, 49319, 293647, 61664, 26741, 268006, 103087, 79080, 123092, 27307,
    112098, 111545, 94320, 208674, 10628, 109238, 43733, 282308, 320567, 312154, 284615, 66357,
    222456, 49424, 659, 270736, 169446, 10765, 272321, 688, 150326, 150350, 236141, 79332, 175731,
    381646, 46089, 178755, 94768, 37705, 53564, 247674, 35111, 249557, 236390, 314926, 147125,
    49608, 198147, 115943, 268469, 54035, 114909, 39446, 104377, 158161, 266669, 259152, 40565,
    282345, 290029, 199738, 125656, 52641, 268144, 222574, 43813, 311575, 179059, 233571, 236311,
    177934, 260992, 11888, 101039, 11109, 849, 266506, 168419, 241194, 161438, 378795, 147197,
    63190, 94906, 63686, 1458, 142087, 217573, 46071, 108295, 359954, 28202, 42725, 158393,
    209417, 187045, 107076, 261019, 128714, 150768, 124914, 79650, 11432, 35447, 70282, 189311,
    11103, 266598, 147434, 228038, 44606, 158010, 260954, 1423, 44081, 48920, 68484, 268214,
    299316, 163827, 80527, 95120, 208816, 208183, 269888, 95517, 39511, 1093, 28222, 1308, 270032,
    2281, 79967, 267848, 229325, 294140, 269988, 188254, 43006, 143048, 205739, 270090, 66532,
    105322, 29319, 136947, 288062, 81724, 240480, 222730, 304378, 29487, 97417, 29495, 36203,
    127510, 124655, 308948, 270012, 82887, 151097, 196165, 255902, 338097, 96492, 185906, 272788,
    4070, 169923, 46382, 29810, 378078, 272874, 206601, 72174, 304081, 1863, 149033, 40590, 28750,
    69393, 123538, 116040, 376059, 170699, 272713, 82834, 211742, 12749, 46301, 377560, 282495,
    67092, 38231, 1994, 176030, 223192, 223213, 222627, 97506, 68615, 84362, 103634, 28920,
    169627, 268284, 220482, 270797, 198229, 101199, 2917, 290131, 151346, 116355, 13133, 294484,
    168510, 112708, 268332, 14094, 3034, 164146, 351895, 72027, 81460, 46416, 158642, 266764,
    31009, 136591, 292501, 96615, 13349, 101895, 81574, 158694, 54976, 16464, 181329, 15075,
    143231, 280104, 365409, 313111, 15428, 250386, 113293, 113301, 171192, 181137, 282607, 304996,
    152971, 262415, 84299, 167645, 377864, 136448, 270064, 178065, 72803, 71557, 151277, 43028,
    179300, 221490, 282639, 13835, 68600, 236109, 101337, 185781, 205940, 112068, 2211, 178798,
    261363, 261237, 129475, 108965, 261302, 152210, 128684, 212463, 46433, 195695, 109787, 16448,
    281017, 217840, 282521, 236798, 233892, 110125, 229889, 282458, 131783, 278124, 270157,
    217870, 239698, 73509, 363929, 44310, 55041, 54615, 61939, 229527, 159362, 181691, 15473,
    170925, 242180, 105071, 268409, 5523, 250501, 3299, 278026, 152599, 309028, 164342, 98185,
    144227, 18054, 230056, 190267, 41209, 188377, 29146, 47045, 175843, 117156, 261807, 262202,
    262397, 65234, 30351, 132486, 261820, 152914, 56148, 322376, 85298, 62476, 381663, 30370,
    206816, 327359, 270821, 97141, 39808, 113512, 62532, 220561, 282467, 259630, 50414, 124813,
    357492, 272057, 2599, 268294, 282511, 211838, 35598, 262318, 40155, 168587, 287901, 40171,
    286968, 180876, 84509, 72334, 282543, 189750, 193721, 131702, 325787, 170260, 112737, 278133,
    72362, 339673, 218005, 84571, 104991, 123730, 273075, 107445, 262016, 131827, 105425, 128899,
    279372, 188350, 211991, 65059, 97870, 137246, 137259, 233768, 282689, 53101, 299563, 83466,
    72456, 3150, 300139, 4161, 129210, 250461, 292329, 177423, 83568, 267859, 14460, 360525,
    281055]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [170422, 117802, 67295, 108056, 270953, 152538, 139532, 240726, 84978, 167532, 38407, 248646,
    153337, 193807, 312983, 66611, 209653, 113404, 147518, 220191, 218430, 85027, 152777, 229808,
    17235, 242448, 206728, 36729, 5611, 36753, 190478, 280163, 17289, 97027, 17376, 190543,
    132591, 290062, 267156, 208235, 210791, 62509, 294984, 63654, 117271, 72688, 281100, 65772,
    262262, 74574, 302578, 16248, 223080, 282622, 31925, 5234, 68806, 85568, 278260, 282725,
    71734, 104926, 195841, 101446, 169985, 116494, 5383, 282681, 55800, 126216, 4318, 113230,
    74542, 153311, 270936, 67233, 125951, 62326, 273461, 17119, 143479, 140903, 270589, 152739,
    320107, 312916, 15805, 361647, 54684, 175832, 273680, 381379, 97068, 129519, 270858, 273720,
    365563, 282741, 250818, 381668, 312711, 320413, 295253, 18310, 282778, 262553, 292545, 282821,
    250939, 196775, 44924, 312258, 282847, 381681, 133082, 320747, 352135, 111709, 213043, 282870,
    86331, 118389, 256121, 320759, 223694, 282901, 327538, 223745, 255029, 329702, 86458, 145055,
    191040, 282924, 262735, 282944, 248295, 18893, 268915, 262767, 270442, 381703, 63521, 381726,
    309386, 247319, 365716, 86673, 375943, 213395, 352318, 325881, 254026, 258605, 251197, 287538,
    295629, 234101, 244783, 283045, 381742, 148141, 309474, 331917, 381758, 141235, 262975,
    218864, 263002, 244837, 65898, 369713, 288694, 381763, 295748, 6502, 6538, 6588, 237689,
    237710, 283125, 351710, 133654, 288754, 360312, 318030, 274518, 237772, 381782, 133711,
    381797, 19937, 207008, 352360, 376349, 381822, 381830, 335985, 202421, 148270, 381845, 263295,
    211272, 376352, 325077, 202509, 373896, 20172, 227895, 381856, 305828, 283145, 213909, 349073,
    283171, 263372, 57619, 149632, 283194, 138183, 171992, 62668, 305928, 283210, 230822, 329757,
    381878, 127953, 271137, 381897, 248349, 381916, 381922, 283289, 191537, 74700, 283322, 98915,
    283340, 381949, 323484, 283363, 186782, 119040, 159661, 283391, 354010, 20800, 364239, 306123,
    20912, 167759, 306142, 381962, 263696, 381976, 21002, 7267, 311822, 88349, 38654, 283401,
    381984, 41681, 41707, 382012, 382029, 119550, 21142, 119597, 164997, 172531, 278373, 58255,
    21185, 21211, 267430, 21312, 231310, 191971, 108576, 306381, 75576, 256859, 377611, 281462,
    355951, 75640, 154403, 231362, 32932, 41724, 259202, 235583, 345166, 252006, 382045, 283532,
    283551, 21651, 291859, 275324, 280548, 270527, 283631, 263947, 183518, 69522, 290476, 367096,
    382048, 21852, 283632, 382076, 338851, 192176, 382089, 346454, 325168, 119825, 264079, 382105,
    99179, 22117, 224963, 22155, 338888, 219285, 245661, 119938, 326957, 154889, 126749, 173182,
    367000, 75700, 173203, 283692, 155020, 347198, 203277, 219339, 165237, 89476, 192415, 376654,
    120180, 257212, 22407, 376670, 283712, 89585, 89613, 283744, 382116, 228716, 317323, 197063,
    283788, 283797, 89864, 283814, 366119, 377976, 382142, 22821, 155298, 366141, 283839, 382158,
    241581, 283865, 320993, 227440, 76368, 247446, 382162, 120584, 379592, 321019, 76407, 319814,
    382187, 247699, 314103, 382207, 302822, 283941, 109129, 269230, 340253, 59495, 382216, 99504,
    76568, 283996, 372311, 51701, 358626, 336463, 173906, 241681, 382227, 155635, 284063, 382254,
    382270, 187012, 231961, 238419, 197337, 382277, 47624, 51716, 379736, 232007, 269254, 203554,
    334084, 269270, 281844, 59868, 33494, 378513, 361381, 60174, 121164, 264842, 328915, 381491,
    382303, 382305, 23891, 297502, 345634, 324412, 292874, 336748, 289647, 276623, 362044, 66052,
    382321, 382351, 382356, 174440, 121388, 264892, 382371, 307637]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1,
  1) c64c450 = m64c450 := by decide +kernel
private noncomputable def c64c900 : List Nat :=
  [204176, 382399, 264936, 378529, 225563, 297666, 232436, 284117, 281427, 378561, 60617, 77204,
    284149, 284160, 24504, 24560, 77518, 265171, 284192, 363447, 284239, 232640, 284252, 126752,
    293400, 376939, 253434, 300156, 278768, 259126, 240551, 319876, 376974, 24966, 232725, 375764,
    219759, 382412, 53336, 382425, 255392, 349998, 265433, 382433, 372396, 382450, 382479, 240287,
    269748, 308167, 382481, 25290, 260515, 308206, 336975, 146631, 346482, 382506, 279747, 298215,
    106731, 78425, 33910, 78440, 381571, 141616, 284426, 238967, 78525, 278957, 366766, 278966,
    66173, 269808, 216989, 234830, 265818, 359175, 25753, 382514, 382541, 364299, 265859, 269523,
    382552, 330716, 157368, 93083, 146837, 314728, 329372, 217107, 382574, 291254, 280273, 382584,
    277542, 34182, 382594, 330781, 248556, 298603, 382615, 49092, 374584, 329507, 343146, 205133,
    284480, 127228, 382625, 78545, 239374, 66283, 163008, 247724, 337121, 53345, 100516, 382651,
    284550, 382658, 355213, 329591, 147066, 325606, 377284, 93829, 266278, 378114, 78693, 284570,
    157727]
private theorem eq64c900 : m64c450 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0,
  1, 1) c64c900 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  ((c64c0 ++ c64c450) ++ c64c900) = m64 := (fastChain (fastChain eq64c0 eq64c450) eq64c900)
private noncomputable def c65c0 : List Nat :=
  [111268, 102999, 53384, 43570, 34346, 10003, 63111, 27038, 42572, 26775, 38808, 34525, 78860,
    34644, 107766, 37558, 26999, 27057, 248206, 69854, 108735, 260697, 208647, 260719, 252726,
    48887, 161230, 52579, 426, 783, 26938, 108285, 48502, 63151, 69921, 70209, 61599, 43676,
    312791, 247941, 340024, 34560, 359, 199221, 79206, 279855, 94071, 254324, 109300, 108776,
    11375, 11389, 157949, 129690, 565, 109256, 270735, 222480, 220390, 34766, 66385, 199602,
    95286, 282303, 247739, 375998, 351828, 64078, 1034, 109443, 266541, 249964, 180314, 11657,
    125523, 38849, 66381, 315968, 70059, 211519, 199548, 259181, 179934, 42778, 52638, 28065,
    79821, 95029, 236329, 193358, 222246, 49493, 379757, 66479, 160792, 150737, 1507, 125760,
    11044, 205839, 42799, 64109, 100983, 150721, 112283, 38099, 108868, 317099, 288005, 329631,
    260842, 43911, 35084, 142163, 70716, 1627, 129997, 196139, 39543, 11502, 1832, 70983, 199770,
    169235, 1332, 35313, 177009, 127758, 284703, 206580, 35858, 261033, 107071, 39390, 290984,
    1599, 1141, 266473, 70546, 136611, 160814, 44103, 176012, 185746, 70645, 130277, 285712,
    69225, 64809, 38223, 280976, 176860, 286201, 68583, 206363, 376032, 123604, 291635, 168495,
    194055, 229348, 175916, 13280, 108981, 73135, 61967, 30222, 3431, 212393, 272043, 35900,
    71511, 70916, 242861, 52811, 44673, 27940, 161504, 294033, 53887, 49631, 29281, 45389, 115761,
    12025, 112302, 95279, 48618, 167023, 205869, 11076, 68384, 28733, 266676, 382680, 255657,
    211592, 189956, 3802, 304180, 136650, 116703, 280885, 2612, 185813, 13706, 112660, 193680,
    261155, 211715, 209524, 247756, 105336, 244221, 29826, 14239, 50590, 36342, 291582, 290163,
    12553, 130214, 201245, 272899, 97700, 278004, 65229, 180724, 50965, 339903, 126015, 335624,
    149086, 233791, 273498, 55945, 200569, 190236, 164669, 50231, 137494, 301995, 351677, 179393,
    190509, 290837, 273573, 325062, 304956, 15978, 110316, 273593, 250544, 17488, 84130, 178804,
    378424, 97187, 285465, 5125, 55558, 153581, 193850, 199241, 139355, 206228, 64946, 80899,
    272528, 193939, 272432, 84336, 293226, 255686, 81733, 12707, 222712, 81769, 299197, 242017,
    200109, 71594, 35335, 37946, 71692, 2707, 321348, 28875, 65024, 66455, 74335, 13188, 104943,
    303639, 200324, 46412, 53011, 36359, 97622, 140262, 292471, 12561, 180649, 268604, 15006,
    375278, 17854, 140653, 143861, 43149, 273052, 17859, 73335, 117675, 212313, 73374, 116907,
    226652, 131886, 125901, 140397, 189832, 362153, 170337, 382701, 181429, 255419, 241358, 73709,
    16834, 73722, 117716, 250475, 355339, 252868, 286240, 107153, 291032, 15336, 230032, 250381,
    267060, 49189, 110198, 311645, 113344, 113384, 17100, 63432, 170972, 31506, 105711, 46515,
    279923, 188529, 286234, 3405, 131117, 144168, 69062, 197511, 273515, 327224, 304605, 194292,
    17259, 31606, 144254, 69080, 29104, 325804, 273542, 31685, 62400, 35767, 55418, 137537,
    196663, 14668, 55484, 206119, 187539, 17531, 85384, 261468, 73972, 31880, 144536, 197825,
    86493, 65825, 113881, 18974, 220897, 86540, 274252, 133458, 57001, 86804, 262979, 317958,
    133529, 315289, 295767, 57154, 362698, 382719, 327629, 237751, 237788, 350279, 209965, 111977,
    382729, 230694, 87450, 382748, 355019, 172060, 382762, 354682, 287568, 382782, 353954, 306002,
    162418, 263714, 263739, 7308, 110717, 317412, 285804, 278320, 154286, 154302, 382784, 338596,
    256826, 58256, 346104, 32794, 278393, 287115, 286351, 364977, 172714, 245509, 32959, 179686,
    332625]
private theorem eq65c0 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -1, 3) (0, 1, 1)
  c65c0 = m65c0 := by decide +kernel
private noncomputable def c65c450 : List Nat :=
  [88800, 231503, 154557, 291119, 289179, 231543, 89017, 378482, 341865, 326026, 231585, 33089,
    382805, 376582, 22171, 110835, 275546, 377640, 371308, 279951, 75823, 296904, 286377, 210249,
    377963, 225732, 77558, 242640, 382824, 276938, 356525, 53302, 382834, 37315, 286597, 278921,
    289800, 378632, 210544, 377808, 33949, 92838, 92869, 382857, 162948, 289861, 382876, 157418,
    253507, 382883, 271971, 62967, 277477, 61193, 217161, 277522, 330873, 266041, 135760, 382905,
    382920, 242092, 175494, 233335, 93520, 298722, 161783, 258356, 378730, 26545]
private theorem eq65c450 : m65c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -1, 3) (0, 1,
  1) c65c450 = m65 := by decide +kernel
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -1, 3) (0, 1, 1)
  (c65c0 ++ c65c450) = m65 := (fastChain eq65c0 eq65c450)
private noncomputable def c66 : List Nat :=
  [48107, 3, 157752, 94423, 37536, 48219, 26816, 52613, 193435, 272008, 1014, 11329, 139833,
    270567, 10487, 42756, 79147, 27329, 169412, 94175, 140001, 34596, 199419, 94660, 136446,
    205695, 147268, 130440, 70759, 1570, 46122, 158093, 158903, 28679, 299011, 28421, 254890,
    189640, 188273, 124945, 212028, 131063, 382930, 131085, 236921, 98224, 322644, 290227, 227835,
    50304, 85452, 103481, 186747, 5211, 123517, 218682, 237472, 382957, 376298, 218904, 310827,
    303371, 382964, 254752, 241152]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [40, 78840, 157744, 48213, 260646, 52619, 193322, 10125, 27108, 34448, 139064, 267984, 37583,
    108736, 10025, 53437, 380, 10367, 49278, 107168, 479, 104352, 27754, 10296, 303796, 127376,
    28421, 1014, 61642, 784, 233591, 128496, 53452, 136446, 136345, 179232, 42659, 169412, 199419,
    114947, 48200, 895, 142731, 125639, 281579, 127043, 96546, 200386, 50700, 382930, 131085,
    50218, 236921, 284786, 152085, 112853, 53633, 199712, 12184, 30700, 254351, 1760, 95261,
    150904, 281643, 10951, 49974, 53913, 260906, 63336, 124945, 189994, 130440, 325769, 180468,
    178780, 54253, 30839, 300393, 71409, 95892, 206566, 330795, 143153, 159168, 190025, 153129,
    123712, 241244, 180937, 273100, 73744, 243924, 73914, 311192, 136879, 170502, 375458, 218117,
    152827, 188562, 382987, 126410, 218682, 237301, 127143, 6336, 145445, 57148, 336035, 256775,
    179253, 186473, 7339, 68899, 264275, 279487, 350718, 371959, 176924]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [37536, 50, 48219, 157752, 37520, 10125, 193322, 139833, 10179, 34448, 94423, 284599, 243484,
    267984, 129708, 272008, 140001, 34596, 127365, 79147, 68343, 27588, 10367, 147108, 34615,
    1014, 42659, 208702, 111564, 479, 28421, 34905, 158903, 94660, 136345, 272227, 199419, 376013,
    48204, 80578, 81139, 223271, 12184, 1570, 125639, 80393, 64900, 68528, 205695, 222184, 147268,
    127043, 12839, 71630, 250232, 97488, 136762, 243792, 206566, 81541, 330795, 200386, 206640,
    236921, 132547, 74043, 53948, 1760, 12004, 79940, 260906, 189640, 127014, 63336, 12726,
    325009, 14753, 116228, 81274, 96546, 48361, 143153, 109803, 190024, 170272, 73744, 243924,
    311460, 3355, 382930, 131085, 132164, 218117, 15731, 53178, 15849, 15886, 290227, 227835,
    344206, 113475, 188562, 171127, 131557, 159593, 152085, 186747, 74205, 18792, 305259, 376298,
    57148, 218904, 19679, 256467, 303371, 241152, 376510, 286111, 186473, 7339, 58228, 32831,
    176398, 7792, 376562, 336314, 22200, 275753, 377473, 48777, 359010, 60977, 243431, 66178,
    377200, 382999, 279116, 383019, 168348, 241955]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [48107, 3, 40, 93899, 100633, 157744, 10025, 52613, 34448, 10487, 193371, 26816, 34739, 169412,
    94353, 37583, 784, 123061, 125639, 127738, 136446, 158093, 49713, 299011, 266484, 260906,
    188273, 147268, 63336, 124945, 189994, 130440, 286943, 180937, 273678, 131063, 286863, 382930,
    250693, 131085, 170502, 375458, 96086, 218656, 218682, 237301, 127143, 145445, 310827, 197891,
    336035]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [111268, 40, 53384, 34386, 69622, 38764, 48213, 82, 260646, 43570, 34379, 34346, 63107, 27038,
    193322, 26999, 78860, 161303, 37558, 139064, 27057, 34448, 48887, 252726, 78951, 79064,
    235260, 10296, 282303, 37583, 199419, 69880, 107026, 49278, 426, 380, 100753, 63151, 567,
    260988, 53437, 49374, 80383, 27494, 268044, 136312, 127376, 158103, 249964, 895, 43859, 48200,
    107130, 193371, 277824, 303796, 70245, 11657, 279876, 104352, 28073, 150619, 53913, 79821,
    784, 1074, 124449, 168391, 38097, 284659, 255613, 379757, 35818, 10550, 161489, 158035,
    129997, 49974, 1332, 54057, 12184, 39530, 294033, 111853, 61642, 49495, 158071, 27758, 49357,
    1496, 80625, 125639, 35225, 36016, 260892, 187732, 170627, 200386, 199712, 100983, 160792,
    12201, 266848, 35900, 52811, 1289, 44673, 28543, 35084, 101558, 70706, 46244, 266473, 1164,
    150904, 108368, 44782, 101647, 68384, 28733, 260906, 68570, 130403, 136650, 130440, 127736,
    30839, 284805, 206351, 151310, 164012, 229348, 269686, 3702, 43911, 79702, 254351, 80622,
    1599, 29281, 79634, 95261, 136611, 48618, 64940, 127399, 11076, 136345, 127043, 101671, 68425,
    325009, 39693, 325769, 178780, 379416, 13613, 250060, 300393, 261542, 13188, 39602, 95892,
    226581, 244221, 201222, 38353, 130214, 40136, 54588, 143153, 130603, 105395, 212313, 65229,
    239885, 180724, 372516, 73899, 200522, 46500, 131063, 131085, 233925, 50212, 4853, 151961,
    152710, 190435, 140932, 348700, 252964, 179955, 284784, 152085, 117333, 101540, 261033,
    161504, 70803, 45389, 281643, 64946, 69217, 64972, 127014, 255686, 81733, 81782, 96241,
    124624, 258439, 54253, 228094, 83055, 39771, 29855, 101428, 206566, 161835, 268604, 248271,
    113112, 237113, 280813, 153129, 320701, 84467, 162156, 378833, 180883, 268642, 97769, 239867,
    152324, 327212, 180937, 343694, 131882, 125901, 273100, 65078, 127636, 189832, 170337, 82666,
    66570, 290084, 67209, 4380, 15313, 31395, 117822, 143394, 243924, 15520, 108435, 96943,
    170485, 267117, 131117, 136879, 170502, 36650, 300553, 344077, 261434, 152827, 36718, 158836,
    248016, 46684, 4974, 363939, 188562, 218166, 262255, 16264, 85522, 383025, 159593, 74232,
    268704, 369590, 171360, 379844, 383044, 282810, 300792, 378868, 383067, 218644, 383076,
    244526, 383093, 262867, 267308, 378987, 337482, 262979, 145445, 41489, 253850, 191271, 383117,
    267366, 110542, 355618, 141369, 6730, 336035, 382748, 306002, 383132, 162473, 379544, 179253,
    313710, 7369, 383139, 251954, 214481, 159801, 269198, 231413, 283511, 287113, 306436, 68899,
    183487, 58707, 207400, 264218, 264275, 383154, 285120, 59305, 178532, 279487, 160173, 246490,
    187992, 265194, 356525, 301319, 298176, 343667, 285375, 265631, 277341, 233153, 383170,
    308542, 157418, 176924, 226367, 157501, 266233, 106950, 353838]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [48452, 63588, 169408, 312791, 52619, 10125, 248206, 157945, 107766, 108736, 34766, 279562,
    69921, 359, 52638, 70209, 285647, 142731, 128496, 109256, 272249, 222246, 270735, 340024,
    193358, 351828, 39390, 290984, 129933, 53896, 61967, 35858, 136446, 97330, 44767, 128738,
    70645, 199548, 285712, 266676, 266916, 71171, 30820, 105336, 144168, 47033, 71511, 70916,
    53887, 199770, 70448, 62159, 180468, 71548, 286201, 200950, 68583, 104943, 96546, 261593,
    131633, 16484, 290824, 261938, 96001, 125886, 362153, 49189, 73914, 279923, 55945, 3381,
    108858, 31606, 69080, 338215, 126410, 273749, 126461, 380142, 287813, 383191, 132996, 334641,
    197825, 127143, 223819, 6336, 305448, 315289, 383202, 269730, 287568, 194744, 228514, 256775,
    382784, 338617, 32794, 192049, 253692, 285813, 120017, 210247, 37315, 219998, 359516, 33949,
    48010, 162948, 383220]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [69606, 93891, 9955, 63588, 48452, 34766, 64448, 94245, 279560, 45820, 49341, 284655, 139873,
    45721, 142072, 220329, 315691, 136361, 78939, 180179, 280755, 208710, 162, 78977, 97330,
    35980, 199771, 285478, 71548, 127259, 97309, 37883, 115867, 79537, 28596, 266916, 200950,
    12844, 187069, 272615, 271557, 217989, 170311, 268660, 96001, 40862, 212525, 147745, 73937,
    186747, 31958, 108108, 85999, 334641, 197825, 126499, 20218, 194744, 228514, 224550, 75672,
    383240, 350724, 326236]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [37520, 69804, 63588, 272135, 10125, 312791, 157945, 38892, 45721, 34766, 279560, 178918,
    104331, 70209, 52638, 45820, 42958, 169235, 49341, 1014, 162, 78939, 37604, 27108, 270735,
    286069, 208710, 136361, 27588, 39390, 53894, 71548, 78977, 37761, 260842, 290984, 129933,
    37883, 97330, 79940, 79537, 105307, 177389, 12359, 81091, 261504, 71171, 30820, 105091,
    261685, 144168, 97309, 44665, 115867, 150992, 39148, 28596, 109672, 187069, 2011, 223341,
    131633, 217989, 327264, 96001, 125886, 54997, 188474, 127655, 65213, 252864, 195903, 218046,
    315731, 49189, 83654, 346545, 3381, 319396, 108858, 162342, 15789, 69081, 55290, 85459,
    195451, 186747, 262422, 273749, 85999, 380142, 132996, 197825, 237479, 194744, 286085, 330494,
    192049, 253692, 338936, 383248, 326236, 156947, 302116, 78496, 319044, 269576, 356659]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [69606, 93891, 9955, 63588, 48452, 157945, 34766, 94247, 279560, 27015, 285647, 45820, 359,
    109256, 49341, 272249, 1034, 222246, 139873, 220329, 78939, 340024, 128496, 193358, 162,
    39390, 136446, 97330, 1627, 44767, 53896, 199548, 293226, 290984, 115867, 101571, 199770,
    266676, 266916, 71548, 200950, 12844, 187069, 68583, 271557, 159081, 81613, 52762, 261938,
    50700, 244034, 40862, 212525, 362153, 108423, 316182, 186747, 334641, 197825, 287568, 194744,
    228514, 75672, 210247, 76068, 141467, 221860, 383266]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75c0 : List Nat :=
  [111268, 34311, 53384, 37520, 260646, 157752, 94423, 284599, 39084, 78860, 10125, 107766, 27057,
    26999, 161303, 260697, 34448, 37558, 248206, 52579, 252726, 69921, 10296, 312791, 27108,
    293780, 108285, 78977, 38892, 37579, 129715, 426, 157945, 282303, 266458, 70209, 63151,
    139335, 69880, 247941, 100798, 107026, 37749, 69790, 565, 267984, 27384, 179232, 330902,
    61599, 199419, 268044, 48200, 249964, 10979, 272410, 94266, 52638, 12184, 376020, 784, 11375,
    303713, 308894, 303796, 169235, 79821, 281579, 255613, 11657, 26839, 66381, 94934, 70059,
    222246, 49493, 70245, 179934, 270735, 642, 104352, 64064, 266848, 129997, 1014, 27588, 210733,
    42778, 260842, 261043, 1760, 136345, 27754, 10550, 37761, 317099, 12201, 44673, 1627, 49974,
    112948, 28488, 39390, 1591, 125639, 35084, 161504, 101558, 300571, 158103, 1832, 71085, 64940,
    1332, 109672, 261151, 329631, 36369, 242861, 254351, 107071, 12290, 95105, 290984, 28539,
    53887, 70716, 266473, 79940, 64900, 68528, 208193, 199790, 44782, 311101, 68384, 28733,
    260906, 68570, 127043, 304180, 40659, 36144, 325009, 3876, 35317, 176860, 379416, 30820,
    68583, 164012, 105336, 143153, 110206, 30222, 190228, 236921, 284786, 152085, 1441, 206228,
    136611, 176012, 3745, 69225, 272528, 81665, 3802, 81733, 247116, 299197, 38223, 178780, 54253,
    30839, 280885, 81274, 168495, 13188, 104943, 243800, 292471, 130203, 54588, 209584, 161835,
    268604, 17854, 97700, 117490, 143804, 72349, 180883, 170272, 82575, 212313, 65229, 73744,
    161599, 15520, 233791, 262138, 17100, 170466, 131085, 144168, 327224, 273523, 98172, 320711,
    261715, 351677, 53178, 30306, 31685, 132547, 337892, 293538, 178804, 382987, 31880, 116590,
    199241, 139355, 95359, 29281, 205869, 80899, 127014, 63336, 81782, 142863, 116703, 116190,
    228094, 71594, 383294, 65024, 71409, 95892, 282444, 303639, 96546, 39771, 29855, 14218,
    101428, 48361, 81537, 330795, 162091, 223341, 261593, 131633, 239669, 237113, 16484, 46924,
    268642, 187154, 83248, 327212, 83321, 102115, 125886, 273100, 127636, 188474, 379435, 73705,
    16834, 67209, 252864, 351940, 15336, 377890, 239885, 261418, 243924, 105675, 49189, 372516,
    113384, 68747, 63432, 346545, 96943, 351650, 279923, 236285, 286234, 197511, 273515, 218117,
    304605, 287456, 370728, 85090, 55290, 56085, 29104, 181530, 137537, 136892, 17488, 325308,
    132711, 248016, 188562, 262255, 144538, 147570, 16264, 376107, 30622, 55558, 228121, 193850,
    159593, 193867, 348760, 112872, 113572, 178428, 147888, 273749, 132804, 362248, 287475,
    357361, 18263, 126461, 171360, 198783, 181966, 362397, 383191, 362407, 282810, 236060, 273943,
    378868, 290966, 133004, 218644, 110419, 197825, 127145, 287497, 383089, 133458, 378987,
    379532, 6364, 262979, 145445, 344490, 57148, 383202, 267350, 110542, 98864, 6730, 355019,
    379041, 336069, 6853, 214068, 383304, 287568, 214104, 352543, 187865, 379544, 256775, 317412,
    186473, 32831, 323864, 220228, 154416, 231413, 362978, 179686, 68899, 332625, 253692, 263923,
    202859, 378084, 289179, 326941, 231585, 203139, 376582, 22171, 296833, 296904, 214934, 275753,
    286377, 210249, 377963, 120199, 33397, 196360, 285120, 225721, 77558, 77569, 279487, 216478,
    51888, 350718, 134396, 356525, 301319, 92154, 37315, 298177, 278921, 378636, 258109, 33939,
    92869, 360273, 383326, 383220, 269576, 265926, 135545, 382893, 277477, 354328, 289916, 61193,
    217161, 326986, 353604, 135760, 61269, 382999, 279106, 383342, 329477, 175494, 383357, 160575,
    161783, 277747]
private theorem eq75c0 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -1, 1) (0, 1, 1)
  c75c0 = m75c0 := by decide +kernel
private noncomputable def c75c450 : List Nat := [285970,124414]
private theorem eq75c450 : m75c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -1, 1) (0, 1,
  1) c75c450 = m75 := by decide +kernel
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -1, 1) (0, 1, 1)
  (c75c0 ++ c75c450) = m75 := (fastChain eq75c0 eq75c450)
private noncomputable def c76 : List Nat :=
  [102999, 34386, 93962, 43570, 37536, 48213, 208503, 34346, 279247, 34644, 26775, 34525, 139833,
    103016, 10179, 34564, 109300, 42572, 79129, 222480, 48887, 94660, 199548, 220390, 94071,
    125568, 228, 147108, 94099, 109256, 27871, 208702, 111829, 129690, 129708, 247739, 351828,
    127376, 281553, 64517, 340024, 26991, 108735, 259181, 375998, 160792, 1507, 42799, 34905,
    112209, 95286, 193358, 272227, 54057, 125760, 104763, 70645, 379757, 66479, 100983, 35858,
    35900, 1570, 80578, 150737, 80393, 70983, 167023, 128738, 104130, 81139, 286201, 12839, 71630,
    97488, 229348, 180724, 15731, 285465, 376013, 70899, 70916, 52811, 61706, 142173, 294033,
    108868, 48618, 44796, 11076, 185746, 28421, 64109, 288005, 84336, 198657, 130423, 242017,
    272614, 321348, 209524, 29826, 272863, 12553, 201245, 143774, 294754, 143861, 278099, 97751,
    117675, 125901, 54997, 181429, 241358, 170376, 117716, 286240, 188529, 131117, 132164, 261434,
    31606, 105818, 186747, 74205, 18792, 5855, 65825, 337482, 19679, 241098, 182641, 382748,
    57774, 198993, 245509, 192134, 58730, 376562, 326026, 279951, 75823, 242640, 265276, 377473,
    66178, 277443, 157418, 271971, 377200, 233335, 93520]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [40, 38764, 43570, 34386, 69622, 34346, 48213, 27038, 208503, 272135, 34379, 26816, 45721,
    193322, 26775, 107004, 100753, 139064, 27871, 42958, 42632, 48887, 78951, 49278, 79064, 70091,
    340024, 26991, 380, 127376, 53894, 79106, 48874, 160792, 80625, 284659, 187732, 379757, 49357,
    54057, 39530, 80383, 39148, 150619, 1217, 61642, 107130, 136361, 170627, 200846, 130403,
    261705, 161489, 43911, 1570, 1289, 129933, 115867, 97330, 108368, 70638, 53913, 128738,
    258384, 136650, 39693, 325769, 261504, 280977, 71171, 81139, 12839, 187069, 71692, 229348,
    244014, 36404, 250690, 233925, 376013, 150721, 70899, 52811, 101540, 79702, 1496, 150737,
    294033, 150992, 281643, 11076, 64946, 104130, 895, 286201, 250060, 300393, 158480, 159062,
    83055, 35665, 130214, 239693, 97751, 239867, 180937, 343694, 127311, 125901, 54997, 189832,
    181429, 82666, 127655, 355339, 218046, 67050, 200522, 83654, 261685, 140932, 319396, 108858,
    36718, 69081, 266842, 363939, 218166, 144524, 186747, 117333, 379844, 383044, 137820, 300792,
    5814, 237479, 337482, 253850, 306002, 162465, 379101, 287115, 165084, 253711, 21924, 203341,
    160173, 378030, 383248, 156947, 302116, 277341, 265786, 66178, 308542, 176924, 157501, 266233]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [102999, 38764, 34386, 37536, 208503, 272135, 123053, 260684, 45721, 27135, 139833, 69736,
    63968, 103016, 26771, 42958, 311428, 10179, 49278, 34564, 94015, 125568, 109256, 199693,
    42572, 42632, 79064, 10487, 94071, 43712, 27871, 298942, 127365, 69978, 380, 70091, 129708,
    228, 147108, 94099, 34780, 375998, 310695, 27838, 243485, 107004, 64517, 39148, 94660, 255599,
    112209, 111829, 340024, 26991, 48874, 70571, 104763, 258384, 37890, 151577, 261705, 158379,
    1570, 80578, 35093, 108868, 80383, 163777, 128738, 70645, 895, 187732, 280977, 12839, 189188,
    268560, 97751, 36553, 236980, 376013, 53948, 35840, 70899, 52811, 261033, 61706, 150737,
    115867, 46244, 150992, 12042, 44796, 11076, 28137, 42799, 136361, 96190, 261059, 5321, 252805,
    198657, 62161, 81139, 286201, 116192, 250211, 201020, 136737, 83055, 294754, 343694, 54997,
    270176, 181429, 170376, 117716, 268393, 67050, 286856, 3355, 189883, 15731, 15756, 262161,
    46622, 341025, 85171, 98213, 51100, 271580, 288336, 229618, 171127, 144524, 163652, 117333,
    18792, 237479, 262890, 57068, 253850, 139701, 383365, 221762, 274754, 198993, 58323, 165084,
    245509, 270310, 192134, 21924, 264016, 377949, 378030, 378040, 265276, 277341, 100214, 66178,
    277443, 271971, 377214, 290793, 176924]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [40, 102999, 34386, 43570, 27038, 34346, 69622, 34436, 48213, 34644, 193322, 26775, 42572,
    78951, 108736, 109256, 222480, 129690, 53437, 139064, 79064, 49278, 247739, 199548, 11215,
    233591, 129708, 340024, 100753, 380, 127376, 28065, 895, 48887, 108735, 259181, 272249,
    351828, 80625, 53896, 42799, 27928, 54057, 160792, 39530, 38099, 187732, 151577, 193358,
    379757, 49357, 66479, 35858, 35900, 3702, 129933, 294033, 1507, 39543, 108368, 128738, 70645,
    61642, 266676, 39693, 206363, 185813, 39602, 229348, 201245, 200386, 180724, 55945, 199712,
    30700, 150721, 70916, 52811, 112513, 43911, 79702, 150737, 70803, 300273, 111853, 80383,
    281643, 199770, 48618, 44103, 11076, 185746, 53913, 285712, 200911, 242017, 136650, 130440,
    325769, 286201, 250060, 300393, 127758, 321348, 244221, 14239, 291582, 35665, 130214, 278099,
    239867, 180937, 96001, 125901, 189832, 362153, 181429, 355339, 250381, 284896, 261685, 382930,
    188529, 131117, 136879, 229768, 344077, 36677, 108858, 31606, 152827, 36718, 363939, 113529,
    74043, 117333, 337482, 6336, 253850, 245047, 336035, 382748, 306002, 194744, 383132, 162473,
    179253, 154302, 382784, 383139, 287115, 364977, 160173, 383376, 277341, 265786, 162948,
    277443, 157418, 176924, 157503, 266233]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [111268, 40, 93891, 102999, 53384, 69622, 48213, 48452, 43570, 34346, 10003, 78840, 63111,
    52619, 108735, 34448, 27038, 193322, 161230, 52579, 340024, 26775, 169412, 312791, 78860,
    38808, 63588, 27015, 157945, 48502, 26816, 37583, 248206, 27057, 48887, 108285, 34739, 69921,
    34766, 380, 199221, 359, 129690, 279562, 53437, 567, 109256, 49360, 282328, 128496, 179232,
    11657, 282303, 193385, 48200, 266541, 272368, 11215, 249964, 895, 127376, 49110, 193371, 1034,
    104547, 45933, 49278, 66381, 124449, 168391, 784, 222246, 100753, 49357, 53913, 79821, 199548,
    193358, 12184, 129997, 150904, 28065, 290984, 38097, 70716, 1627, 205869, 260906, 127736,
    200386, 112853, 100983, 272043, 35858, 52811, 3702, 43911, 254351, 44673, 136446, 28543, 1599,
    125639, 35084, 27940, 294033, 158905, 125760, 266473, 39543, 11044, 95261, 70546, 49713,
    64940, 101647, 127399, 266484, 68384, 70645, 285712, 266676, 62159, 242017, 379416, 300393,
    68583, 291635, 159081, 244221, 50139, 201245, 130603, 46515, 131063, 271611, 273490, 131085,
    50218, 30222, 152710, 152827, 363939, 153581, 152085, 199712, 66479, 70916, 261033, 39390,
    80622, 161504, 70803, 1141, 206228, 79634, 45389, 115761, 136611, 281643, 44767, 108368,
    10951, 48618, 36016, 70638, 11076, 69225, 64809, 293226, 255686, 124945, 189994, 81733,
    299197, 286918, 136650, 39693, 130440, 325769, 180468, 38223, 178780, 266916, 250203, 54253,
    30839, 284805, 286201, 250060, 200950, 35335, 127758, 194055, 65024, 13188, 95892, 38353,
    50590, 53011, 36342, 291582, 206566, 97622, 81541, 130214, 40136, 73131, 180649, 31102, 17839,
    15006, 17854, 237113, 140382, 190025, 153129, 261938, 43149, 239693, 124717, 123712, 241244,
    50700, 239867, 212313, 180937, 131886, 125901, 65078, 189832, 212525, 362153, 108423, 66570,
    113384, 131032, 311192, 279923, 284896, 286863, 55945, 3381, 131117, 144168, 136879, 200569,
    170502, 67559, 36650, 375458, 212393, 327224, 194292, 137494, 108858, 14586, 31606, 69080,
    96086, 284922, 140568, 97191, 126410, 304657, 55558, 347860, 74142, 117333, 330011, 197825,
    223819, 365757, 137929, 145445, 274390, 171800, 315289, 310827, 336035, 382748, 287568,
    296195, 167656, 306002, 288904, 162473, 228514, 287113, 362978, 245509, 7643, 32959, 306436,
    68899, 192111, 383395, 183487, 235833, 207400, 285813, 210247, 383154, 285120, 178532, 76068,
    77558, 279487, 24607, 246490, 383266, 287410, 92869, 48010, 383413, 233153, 383170, 162948,
    308542, 157418, 138661, 168298, 122906, 383432, 383444, 52516, 26545, 373508, 227796]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [48107, 3, 100633, 37558, 287209, 123061, 70209, 1832, 1332, 142163, 158093, 53887, 49631,
    123529, 205839, 185746, 272528, 147268, 304180, 255419, 149086, 280153, 315103, 250693,
    218682, 172060]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [63129, 9955, 260646, 34436, 34386, 34707, 34379, 82, 260719, 79064, 107130, 37558, 287209,
    252726, 136312, 37953, 303796, 48898, 284659, 139873, 150861, 36046, 1332, 71621, 271557,
    4853, 30234, 79702, 39530, 80625, 1164, 80383, 109998, 205839, 28596, 127043, 211640, 71548,
    346541, 12844, 158452, 261542, 39602, 226581, 39771, 271413, 161835, 269686, 81613, 83212,
    267117, 15789, 4974, 40495, 153554, 188562, 218166, 262255, 144519, 383025, 74232, 110419,
    244526, 376301, 383132, 269198, 330494, 264275, 383456, 356525, 375577, 383480, 176924]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [260646, 34436, 34386, 34707, 479, 10125, 34525, 107766, 79064, 10367, 247739, 107130, 26938,
    52638, 37558, 42659, 252726, 70209, 125523, 199419, 69880, 303796, 1832, 284659, 179934,
    53887, 11502, 36046, 1332, 26999, 129529, 71511, 242861, 79702, 39530, 80625, 80383, 12025,
    205839, 49974, 28733, 42799, 317099, 127043, 211640, 346541, 206363, 185813, 123604, 261542,
    71692, 211715, 209524, 39602, 39771, 357223, 12561, 161835, 143153, 273100, 63432, 40495,
    73972, 188562, 262255, 144519, 218682, 110419, 262979, 383132, 269198, 286351, 286377, 264275,
    356525, 176924]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [48107, 100633, 9955, 63129, 34707, 34436, 27860, 26852, 287209, 37953, 136312, 284659, 107130,
    26938, 94454, 205839, 139873, 30234, 150299, 129529, 35834, 71511, 79702, 39530, 80625,
    158093, 53887, 150861, 1164, 48898, 169226, 150987, 226554, 369332, 30797, 282385, 211640,
    39602, 82375, 312902, 81613, 83212, 255419, 17259, 74171, 218682, 335918, 376301, 383500,
    383456, 383480, 233482, 26541]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,0,3) (-2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,0,3) (-2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,0,3) (-2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (1,0,3) (-8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (1,0,3) (-4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (1,0,3) (-2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo8.R02.NegX
