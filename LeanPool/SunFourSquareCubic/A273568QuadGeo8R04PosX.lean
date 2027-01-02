/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R04Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R04.PosX
/-- Packed bitset 0 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask0 : Nat := sunMask% [
  "fd8988f1a106f1b5f0f3cf02f39931f5f564f1e10dfdcffcfffffff99999f98ffff5c74cf5cf44f1f115f1",
  "f111f58123f9999afffffffdd5f5ffefecf18f02f999d9f5c108g150/898b8f0fa326e1930301cf02c5c7e",
  "445f76411e30845c7c56bf3b299bb9d898bf8a1d3ff11af40018305ffffff91c322898bfa6dcfc55fdff5c",
  "dcfcc11832251f3538b8b8911cf1a8989b821a316f3bb3345cf56f999b975f57515c15847cfdf3befbff99",
  "b99898bf821811c01bf5201f11df7f776g12/0f9f9155f5f5ffffff33f733f19151898f9801f1f0abaffa9",
  "bbfffc99ff8ffffff898ff8cdfffc99cff8cdcffcefeffefd9fff898ff8abaffe898ffc998ffdf98ff8898",
  "ffa898ffa999ff9ffffffcdcffc999ffbf9dff989affcf9effa8d898805a106cd990005cf02858130fffff",
  "f15c1886fe7e6afe3b2bd99999f9bfd65c55c058f5045f115f58101ffffff8d8f9a0d8f8155dff5cdffcc1",
  "585f255d575fd890ff5c110ebebaaebabaeebbbaaebefaafbbbbfefffeefbebaaffffffebebaafbbbbbeba",
  "bfeebabefebfffaebfbaffbabbafffffffbafbag18/ebabaafbbbfbebabfaebebbaf9f989ffffffc5ff814",
  "1ff03ffffff55f5fdffffffcdffcd6ff7e7dbf99dd9fbfd61f52d63ff63c9f9cff5f101c1f163cdfddf6ff",
  "f8155f5ffcdffcd41f313d9f9d9fffffff3f733c98f9881a10ff59102ffffff81812045f56411f108cdcfc",
  "e2ff3a2fbb9f9898bf821810c018f4023a32ff989888f812289899a0d8f9555d5f7ddffcdffffffb191516",
  "5c54c01c1108989e867e766c1f14001cf43819160f5ff6691c148cdefcc2be3f2fbbffbffffff21815cf18",
  "f4001815ff18141c5c566ffffff898fc155d5f5ffffff0181f29999f90181c881c9509f999f8fa106ffb32",
  "20fff0fff91204ff5e4ffffff4fc7f4ffefb2bfbbbbcf8bf97fd55d0fff4f0f8105ff8100cfc7668f899b0",
  "f8fc17fd7f5ffdfcc8f81121f91714fc54cffffffafabaa67a326f7b322ffffffa7a32267f7673fe32b67e",
  "7f6fff7e6bffbbbfffffff7a32e37bf7b7ff337f7ab22f7a366afabba6fffe7ffffffffefeeafbbaf37b3f",
  "327a32af7f3338fa9ffc5f5f6e5b1f005eff3cda9ff55f5f4ffffffc5e7f42fe3f2ffffffafabfa25a1fcf",
  "fffff05b1f5f5e1f095a1f2ffffff0daff15ff5f5cdeffef5a1f215bbffa7a3fa15e1f8a9afa811b72ffff",
  "fff1fef2281a72045f7f4f9ffa845e7e42bf7b299ffbf89afff29b73d8dffe923a727f1a7208fa7228fafb",
  "a09afa155f7f5cdefecf1a7a255f77541a72801e730g146/8f8b37ebf6ffddced7cfc2f7c922ffffff57cd",
  "4f57cfd73feba29f999b9ffffb77cd4e17ff4217c967ff89839f892abfabba1f8f8f77ffffdfcfce1789f2",
  "17995317f9fb17d9138f89998fabffcf9121bfdf53af81a1cffdfdffc109dfe7c5afe3a3ffffff8f9bffaf",
  "938dcf8f438f8105ff810f8f83238ffb9b8fcf81ffd5f5dfffdd8f81039fd551ffffff8fd111998988d9af",
  "8fd19940ffffff918920f5fd64fffffff5cfc43beba299f99999cffc31890c5fff44318945f3ff3191893a",
  "9b899a3b8f81f5ddf5ddcfcc1f89021599f111890811d910abbbaafffffff1f1f101df0283912f45ff6631",
  "d19845d7d62bf3afdddfddcddffc29910c019f4021950ff1911881b12f89999e899fcf55d5f5cddfec0591",
  "8211b1f101910823f3f28d898f89a9ffc999ff89ff8ffb8dafcdfdefdbcb8fcdcfcfffffff99b9dfa9fbff",
  "f99bbf8f8fff89898ff9c98ff989af89f99g13/cdcfcf8b898fdddddf8bf98g13/a3a32ff1932fffffffc7",
  "cf6fcfff6f9fc52ff7c7efabe3af9f9fbfababffa1b1af858f6f85952ff1812ff1812fd98fbfcdcfefdddd",
  "ffcdcfef9191ff9595ff81c12fffffff999b9dffffffd1931111df13f3b33355f77511d31977f7f7ffffff",
  "9f9b99999bff319f1d919ff191931df1b3f1ff9333bbfbbf3f9f91fdd7f5dddfdd19931f999bd919b31911",
  "d311a9f98921a106f1911521cf4fa1f1f065f5f431c50865c7ccg12/efcffc23afaefffffff18105f989a8",
  "a1f122a9899a2f8f8f75d5f5ffffff65e54639915121810831c1f0898f8f11a50fc1950f2fef2ff9fdbf6d",
  "f56f19f51fffffff2be7ff9d9dbfcdcfff31951f118f4ff1f50fffffff898defffffff4dcfcf55d5ffedcf",
  "cf0185ff19955f45c54ff9cfffabafafababaeefb3aaffffffaba3a27ff7ff3be3bafff7e6abe7e2bbbbfb",
  "ababfaababae3bbff3ababaffbafaaaba3aaabebbe2fafa77ff7ffefefee2ba3a23fb3f32ba3aeffffff8b",
  "b99f0ba11fd7f55f4bef1f8ba9bfffffff13e11fdfefdf2bebbffbf99fcfeffffba99f13bf5f83f13ff3fb",
  "ffa3a93f8ba99f0baf9f77f5ffffffff8ba99f13bfff07a11ff7e7ff89f9ac89f9aec1f1240fffa6f9f9af",
  "47f564b9f9fc67f7e62bf3a6ddfdfdc9fbfcf1f12c01ff6401f12ff3ff2499f926f9f9be4dfff555f5f5ff",
  "ffff01f12691f975ffffff89fbfcfbabaaf3a336ffbb22f3efaff3e332f7f766fbe32afffffffbe3a2fbbb",
  "bbfffffff3a36ef3af7af3a367f3a332fbfbaafbabbffbafebf7f7ffffeffef3af22f3b373f3a32afbef32",
  "g144/cfcfcd45ef4ec5df45c5cf46cdcf7cg12/45ffc46fefe6dddfddcdcffc65cffff5cf4f65cf45f5cf6",
  "5c5cf67ffefff4dcfd57ddffdcddfcc47cf6755df7545ffcf45cf5c"]

/-- Packed bitset 1 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask1 : Nat := sunMask% [
  "f98988f1a106f191f0f1cf02f19131f5f564f1c108fdcffcfffffff99999f98bfff5c54cf5cf44f1f105f1",
  "9111f18122f9899afffffff5d5f5fdcfccf18f02f999d9f18108g150/898b8f0fa306c1930001cf02c5c76",
  "445f76411c30845c7c42be3a2999b99898bf82183ff018f40018305ffffff818322898b9a4dcfc555d7f5c",
  "dcfcc018302119351898b8801cf1089899801a116f3b33345cf569999b945f57411c11845c7df2be3bf999",
  "999898bf821811c018f5001f115f7e776g12/098f9155d5f5ffffff33b333f1915189899801c1f0abaffa9",
  "9bfffc99ff8ffffff898ff8cdfffc99cff8cdcffcefeffe999fff898ff8abaffe898ff8898ffdf98ff8898",
  "ffa898ffa898ff9ffffffcdcffc999ffb999ff9898ff8f9cff88d898805a106c5910005cf02858120fffff",
  "f15c10867e7e62fe3a29d99999d9bf965c54c058f4005f105f58100ffffff8d899a0d8f8155d5f5cdcfcc0",
  "581f255d555f5810ff5c110ebabaaebabaeebbbaaebefaafbbbbbefffeefbebaaffffffebebaafbbbbbeba",
  "bfaebabaeebafeaebabaffbabaaffffffebabbag18/ebabaafbbbfbebabfaebebbac9f989ffffffc1ff014",
  "1ff03ffffff55f575ffffffcdffcd6ff7e7d9f999c9fbf961f10d63ff63c9f98df1f101c1f123cdfddf49f",
  "f8155f5ffcdffcd41f103d9f9d9ffffff63f33389898801a10fc19100ffffff81812045f56411c108cdcfc",
  "c2be3a29999f9898bf821810c018f4023a327f989888f812289899a098f8155d5f5cdcfccffffff1191514",
  "5c54c01c1108989c867e766c1914001cf42818160f5f56411c148cdcfcc2be3e2bbbbfbffffff21814cf18",
  "f4001814ff18140c5c566ffffff098fc155d5f5ffffff0181f29999d901814801c1509f999f0fa106efb32",
  "20fcf0fff81204ff564ffffff4fc7f4ffe3a2bfbbbb8f8bf87fd55d0fff4f0f8105ff8100cfc5668f899a0",
  "f8f815fd5f5cfcfcc0f81021f91514fc54cffffffafabaa27a326e7b322ffffffa7a32267f76637e32a67e",
  "7e66fe7e6bfbbbbfffffff7a32e37bf7337b337f7a322a7a322afabba6fefe7ffffffefefeeafabaf37b37",
  "327a32a37f3338da9ff05a1f6c5b1f005eff28da9ff45f5f4ffffff45e7f42fe3f2ffffffafabfa25a1fcf",
  "fffff05a1f5f5a1f085a1f2ffffff0daff155f5f5cdeffcf5a1f215b1ff27a3fa05e1f089afa801a72ffff",
  "fff0fef2281a72045f7f499efa845e7e42be7a299bfbf89afff21a72c89afe823a727f1a7208fa72289afb",
  "a09afa155f7f5cdefecf1a72255f77501a72801e730g144/9f898a37abf6dfddce17cf02978922ffffff57",
  "cd4e57cfc63feba29f999b9ffbfa77cd4e17ff42178907f78902978922bfabba1f8f8f77fff7dfcfce1789",
  "f217995317f9fa17c9128f89898fa9ffcf91019fdf138f8121cffded9fc109cfc7c5afe3a3ffffff8f8bff",
  "af810d8f8f418f8105ff810f8f81238ff99b8f8f81dfd5f5dfdfdd8f81039f9151ffffff8fc11199898899",
  "a98ed19900ffffff91892055fd64ffffff55cfc43beba2999999998bf831890c55cf44118905f199119189",
  "2299899a198f8155ddf5ddcfcc1f89021199f111890811c910abbbaaffffffd191f101df0281912f45f564",
  "11d10845d7c42bf3afddddddcddffc21910c019f4001910ff1910081912f89999a099f8f55d5f5cddfcc01",
  "910211915101910823f3f289898f89a9ffc999ff89cf8ff989afcdfdef99c98fcdcfcfffffff99999f89fb",
  "ffb9999f898fff89898ff9898ff989af89f99g13/cdcfcf89898fdddddf89f98g13/a3a32fc1912fffffff",
  "c5c56fc5f56f9fc12fc5c7efabe3af9999bfababffa1812f818f6f81812ff1812ff1812f8989bfcdcfefdd",
  "ddffcdcfef9191ff91917f81812fffffff999b99ffffffd1931111df13b3b33355f77511d31977f7f7ffff",
  "ff999b99999bff31931d119ff1119315f193f19f9333bbbbbb199f9155d7f5dddfdd119313999bd9119319",
  "11d311a9f98821a106f1911121cf0fa1f1f065f5f431c10865c7c4g12/edcffc23a32efffffff18105f989",
  "88a1f122a9899a298f8f75d5f5ffffff65c54631915121810821c1f0898d8f01a50fc1950f23ef2ff9fdaf",
  "45f56f11c50fffffff2be7ff999d9fcdcfff31951f018f4ff1f50fffffff898dafffffff4dcfcf55d5ffcd",
  "cfcf0185ff11955f45c54ff1cfffababafababaeebb3a2ffffffaba3a27ff7f73be3aa6fe7e62be3a2bbbb",
  "bbababfaababae3bbff3ababaffba3a2aba3a2ababba2bafa37ff7f7efefee2ba3a23bb3f32ba3aaffffff",
  "8ba99f03a11fc7f55f03ef1f8ba9bfffffff13e11fcfefdf2be3bf9bb99fcfefffaba99f13bf5f03a11ff3",
  "a1ff83a13f8ba99f0baf9f57f5ffffffff8ba99f13bfff03a11f67e77f89f9ac89f9aec1f1240fff26f9f9",
  "af45f56499f9fc67f7e62bf3a6ddfdfd89fbfcf1f12c01ff6401f12ff1ff2481f126f9f9be4dffe555f5f5",
  "ffffff01f12611f175ffffff89f9bcfbabaaf3a326f3b322f3ef2ff3a322f7f766f3e32afffffffbe3a2fb",
  "bbbbfffffff3a32ef3af62f3a327f3a322fbabaafbabbffbafa3f7f7f7ffefeef3a322f3b373f3a32af3ef",
  "32g144/cdcfcc45ef46c5df4445cf46c5cf64g12/45cfc46fefe6dddfddcdcffc65cffff5cf4f45cf45f5c",
  "f44c5cf66efeffe4dcfc555dff5cdcfcc45cf4655df5545cf4f45cf54"]

/-- Packed bitset 2 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask2 : Nat := sunMask% [
  "f98988f1a106f1b5f0f3cf02f39131f5f564f1e10dfdcffcfffffff99999f98ffff5c74cf5cf44f1f115f1",
  "f111f18123f9999afffffff5d5f5ffefecf18f02f999d9f5c108g150/898b8f0fa326e1930301cf02c5c76",
  "445f76411e30845c7c52bf3b299bb9d898bf821d3ff11af40018305ffffff91c322898bfa6dcfc55fdff5c",
  "dcfcc11832211f3538b8b8911cf128989b821a316f3b33345cf56f999b975f57511c15847cfdf3befbff99",
  "b99898bf821811c01bf5201f115f7f776g12/0f9f9155f5f5ffffff33f733f19151898f9801f1f0abaffa9",
  "bbfffc99ff8ffffff898ff8cdfffc99cff8cdcffcefeffef99fff898ff8abaffe898ffc998ffdf98ff8898",
  "ffa898ffa999ff9ffffffcdcffc999ffbf9dff989affcf9effa8d898805a106c5910005cf02858130fffff",
  "f15c1086fe7e62fe3b2bd99999f9bfd65c55c058f5005f115f58101ffffff8d8f9a0d8f8155dff5cdffcc1",
  "585f255d575f5810ff5c110ebebaaebabaeebbbaaebefaafbbbbfefffeefbebaaffffffebebaafbbbbbeba",
  "bfeebabefebfffaebfbaffbabbafffffffbafbag18/ebabaafbbbfbebabfaebebbaf9f989ffffffc1ff014",
  "1ff03ffffff55f5f5ffffffcdffcd6ff7e7dbf99dd9fbfd61f52d63ff63c9f9cff1f101c1f163cdfddf6ff",
  "f8155f5ffcdffcd41f313d9f9d9fffffff3f733898f9801a10ff19102ffffff81812045f56411f108cdcfc",
  "e2bf3a2fbb9f9898bf821810c018f4023a327f989888f812289899a0d8f9555d5f7ddffcdffffff3191516",
  "5c54c01c1108989e867e766c1f14001cf43819160f5ff6611c148cdefcc2be3f2bbbffbffffff21815cf18",
  "f4001815ff18141c5c566ffffff098fc155d5f5ffffff0181f29999f901814801c1509f999f0fa106ffb32",
  "20fff0fff91204ff564ffffff4fc7f4ffefb2bfbbbb8f8bf97fd55d0fff4f0f8105ff8100cfc7668f899b0",
  "f8fc17fd7f5ffdfcc0f81121f91714fc54cffffffafabaa27a326f7b322ffffffa7a32267f76737e32b67e",
  "7f6fff7e6bffbbbfffffff7a32e37bf7337f337f7a322f7a366afabba6fffe7ffffffffefeeafbbaf37b3f",
  "327a32af7f3338fa9ff05f5f6e5b1f005eff38da9ff55f5f4ffffff45e7f42fe3f2ffffffafabfa25a1fcf",
  "fffff05b1f5f5e1f095a1f2ffffff0daff15ff5f5cdeffef5a1f215b3ff27a3fa15e1f0a9afa811b72ffff",
  "fff1fef2281a72045f7f4f9ffa845e7e42bf7b299ffbf89afff21b73d89ffe923a727f1a7208fa7228fafb",
  "a09afa155f7f5cdefecf1a72255f77501a72801e730g144/bf8f8b37ebf6ffddce17cf42f7c922ffffff57",
  "cd4f57cfd73feba29f999b9ffffb77cd4e17ff4217c967ff89039f8922bfabba1f8f8f77ffffdfcfce1789",
  "f217995317f9fb17d9138f89998fabffcf9121bfdf53af8121cffdfdffc109dfe7c5afe3a3ffffff8f9bff",
  "af930d8f8f438f8105ff810f8f83238ffb9b8fcf81ffd5f5dfffdd8f81039fd551ffffff8fd11199898899",
  "af8fd19940ffffff91892075fd64fffffff5cfc43beba299f99999cffc31890c5fff44318945f3ff319189",
  "329b899a3b8f81f5ddf5ddcfcc1f89021599f111890811d910abbbaafffffff1f1f101df0283912f45ff66",
  "31d11845d7d62bf3afdddfddcddffc21910c019f4021950ff1911081b12f89999e899fcf55d5f5cddfec05",
  "910211b17101910823f3f289898f89a9ffc999ff89ff8ffb8dafcdfdef9bcb8fcdcfcfffffff99b9dfa9fb",
  "ffb99bbf8f8fff89898ff9c98ff989af89f99g13/cdcfcf8b898fdddddf8bf98g13/a3a32ff1932fffffff",
  "c7c76fcfff6f9fc52ff7c7efabe3af9f9fbfababffa1b12f818f6f81952ff1812ff1812f998fbfcdcfefdd",
  "ddffcdcfef9191ff9595ff81c12fffffff999b9dffffffd1931111df13f3b33355f77511d31977f7f7ffff",
  "ff9f9b99999bff319f1d119ff1119315f1b3f1ff9333bbfbbf3f9f91f5d7f5dddfdd119317999bd911b319",
  "11d311a9f98921a106f1911521cf4fa1f1f065f5f431c50865c7c4g12/efcffc23af2efffffff18105f989",
  "a8a1f122a9899a2f8f8f75d5f5ffffff65e54631915121810831c1f0898f8f11a50fc1950f2fef2ff9fdbf",
  "65f56f11f51fffffff2be7ff999dbfcdcfff31951f118f4ff1f50fffffff898defffffff4dcfcf55d5ffed",
  "cfcf0185ff11955f45c54ff1cfffabafafababaeefb3a2ffffffaba3a27ff7f73be3bafff7e62be7e2bbbb",
  "fbababfaababae3bbff3ababaffbafa2aba3a2abebbe2fafa77ff7ffefefee2ba3a23fb3f32ba3aeffffff",
  "8bb99f03a11fd7f55f03ef1f8ba9bfffffff13e11fdfefdf2be3bffbf99fcfeffffba99f13bf5f03f13ff3",
  "f3ffa3a13f8ba99f0baf9f77f5ffffffff8ba99f13bfff07a11ff7e7ff89f9ac89f9aec1f1240fff26f9f9",
  "af47f564b9f9fc67f7e62bf3a6ddfdfd89fbfcf1f12c01ff6401f12ff3ff2491f126f9f9be4dfff555f5f5",
  "ffffff01f12611f175ffffff89fbfcfbabaaf3a336ffb322f3ef2ff3e332f7f766f3e32afffffffbe3a2fb",
  "bbbbfffffff3a36ef3af72f3a367f3a332fbfbaafbabbffbafebf7f7ffffeffef3af22f3b373f3a32af3ef",
  "32g144/cfcfcd45ef46c5df4545cf46c5cf74g12/45ffc46fefe6dddfddcdcffc65cffff5cf4f65cf45f5c",
  "f65c5cf67ffefff4dcfd575dff5cddfcc47cf6755df7545ff4f45cf54"]

/-- Packed bitset 3 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask3 : Nat := sunMask% [
  "ffdffbffbg14/eg14/effdg20/bg14/4fffff5fffff7fffff7g194/dfff6g11/bffffbg12/5ffffcffdffd",
  "fffff29g11/efdfff5ffff57feff7ffffffdffff3eg37/dfff5fcffefffbfe2g52/bbfbbffafbbff6ffff6",
  "fffffffff7g16/bffbg30/3ff3f7fffffabfbg27/9fdffbffeffeffeffeffdfffdfefffbfaffeff8ffedf9",
  "fffffdfffffbffag11/bffffffdfcg23/effaffffff3g29/5fffff7ffff7g12/dg11/9fbff95ffff5g17/b",
  "ffbff9g11/dg23/bg147/dg38/cffffdefffffdffdffdg11/effffbfffffffffdg11/dfffffff9ffffffcf",
  "fffdg21/7fbffdfffbg35/dfdfffbfffffffbdffbfbbffffbbff5fdfff7fffffffddffdfdg45/3ff1ffffd",
  "9f86fefffffffffbg16/69fd9f9efefff2fe7f2fffffbfffffffff9fcffcff2dfdfffffc7f7cfdff6fffff",
  "fffeg30/bfb9fdbffffd9ffffeg35/c7fcg14/8fffffffffcfffffdf9ffdffc7feg11/bffbff9g15/5g10/",
  "d5g11/bfbefag44/ebffbg10/afffffbffbffffffffeffefffffeeffbfag14/effeg14/bbfbg12/eg11/bf",
  "fffbfffffffff7f6ffffffcff7f42ff3f2g12/bffbfeffffff5ffff5fffffefffffag11/bg15/dg13/b3ff",
  "ffaffffffbg11/bffffbg18/efefffffffffbfffffafafffbfbfffaffffbffafffffffffefbffbeffffbff",
  "afffffffffefeg17/bffbafeffbg146/dfff3g31/ddg11/bffffbg15/1fffff5fdfffffdfffdfdffffffbf",
  "fffbg11/dffffffdg16/dbffffddg38/dffff7eff7ffffffffcfdfffffdfffcfdg11/d5ffcfdff7g42/cfd",
  "dg151/eg12/bffffbg11/6fffbfbfffff66fffffdg22/4g11/edfffffeffbfeg21/dg11/9f92ffbf2fffff",
  "fafbg33/cg14/dffbffbffffbbff9f8fffdfcg11/9g30/dg11/dg14/afbg36/7fffff3ffffffffafbbffaf",
  "b9ff8fffffffbffffff5ffffbg21/cffffffff5g167/dg41/7g16/cg36/dffffeg18/7g10/d5ffffcdg182",
  "/bffbfaffffffbffffabfbffbfffffebfbbfebfbffbffbffffffffefffffafffbg19/eg27/bg44/3ffbfff",
  "fffffcg11/1fbfffdg11/efbfffeff9g23/dg11/dfffff7g38/bfffffefffffag89/eg13/bg32/eg11/7g1",
  "4/bffeffffffffbffffffff6fffffeffffffffbg14/eg14/bffffffff6g288/"]

/-- Packed bitset 4 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask4 : Nat := sunMask% [
  "fffffbg32/effdg41/5g11/7g215/bg20/dffffffffbg14/dg11/eg14/7g38/dfffffdffffffbg56/bfbbf",
  "fffffff6ffff6g26/bffbg33/bfffffffbg50/dfffdfffffbfbffeff9ffeg29/bffffffdfdg26/bg47/7g1",
  "2/dg17/dffff5g17/bffbff9g11/dg23/bg198/dfffffdg16/bg21/dfffffff9g33/7fbg48/bg13/bbffff",
  "bg17/dg54/3fffffbfbg42/afeffag20/eff2ffffffffeg48/bffdffbg46/d7g16/afffffffffcfffffdf9",
  "fffffc7g46/d5g13/bg47/eg23/bg11/effffffeffffag32/bffbg41/6ffffffdffff5affffag12/bg11/5",
  "ffff5fffffeg47/bfffffbg23/bg36/afafffbfffffeffffbffefffffffffefffffefffffffbg29/bffbff",
  "fffbg195/bg20/bfffff7g20/bg41/bg44/dfffffeg11/cfdfffffdfffdfdg11/ddffeg232/6fffbffffff",
  "ffefffffdg22/6g11/effffffeffbfeg33/bfbfffbf3g57/dg22/eg54/dg53/7fffffbffffffffbfbbffff",
  "bdff9fffffffbffffffdg26/dg497/bffbffffffffbffffag11/ebfbffebffffbffbffffffffefffffffff",
  "bg47/bg56/eg11/9fffffdg11/eg44/dfffff7g38/bg148/eg29/eg17/eg342/"]

/-- Packed bitset 5 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask5 : Nat := sunMask% [
  "ffdffbg32/eg23/bg14/4fffff5g206/dfff7g16/bg12/7ffffdffdffffffffbdg13/dg65/dfffdfdfffff",
  "fbfe6g53/bfbbffaffbff6g31/bffbg33/3g193/7g26/bff9g23/bffbff9g183/dg44/efffffdffdg14/ef",
  "fffbg29/9g38/dg45/bg11/bfbbfffffbg16/dg54/3fffff9f86feg39/afeffag20/eff2dfffffffeff7g4",
  "5/bfbdfffffffdbffffeg35/d7g16/ag17/9fffffc7g16/bg29/d7g11/bfbefbg68/bg18/effffbg32/bbf",
  "bg12/eg28/effffffdffff5affbfag12/bffbfeg65/bg12/bg53/afefffbfffffeffffbg18/efffffffbg2",
  "9/bffbg156/3g44/bg20/3fffff7g62/bffffddg38/dfffffeg11/efdfffffdfffdfdg11/ddg235/6fffbf",
  "bg12/dg22/4g11/effffffeg44/bg10/bg48/dfffffbfffffbffffbg60/dg14/efbg36/7fffffbffffffff",
  "afbbffeff9ff8fffffffbffffffdg26/eg500/bfaffffffbffffag12/bffbfebffffbffbg66/bg44/bffbf",
  "fffffffeg11/1fffffdg17/effdg35/dfffff7g38/bg115/bg125/bg297/"]

/-- Packed bitset 6 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask6 : Nat := sunMask% [
  "ffdffbg32/eg23/bg20/5g11/7g194/dg20/bg17/effdg23/dg26/3g38/dfffffcffffffffeg54/bfbffff",
  "fffff6g31/bffbg41/ag38/effefffffeffffffdfefffbfaffeffbfffffbg11/bffag11/bffffffffeg23/",
  "effag47/7g35/5g17/bffbff9g35/bg198/dffdg19/bg21/dfffffff9g33/7ffffdg39/dfdfffbg11/bfbb",
  "ffffbfffffffff7fffffffdg54/3fffffbfag30/bff9ffefefff2feff2g20/eff2ffffffffefffeffff6g3",
  "9/bfbdfffffffdbg40/c7feg14/afffffffffcfffffdfbffdffcffeg11/bffbff9g15/7g10/d5g11/bg49/",
  "eg20/bffbffffffffeffffffffeeffffeg14/effeg14/bbg41/7f6fffffffff7f5g18/bffffeg23/eg27/d",
  "g13/bfffffag23/bg36/afafffbfffffeffffbffbfffffffffeffffbefffffffag29/bffbefeffbg216/3f",
  "ffff7g20/bg41/bffffdg39/dfffffeg11/cfdfffffdfffcfdg11/ddffeg202/eg29/6fffbffffffffefff",
  "ffdg22/6g11/effffffeffbg23/dg11/9f9effbf2g57/dg65/dg11/dg53/7fffff3ffffffffafbbffefbdf",
  "fafffffffbffffff5g26/effffffff5g226/cg36/dg23/7g10/d5g188/bffbffffffffbffffag12/bfbffe",
  "bfbffbffbffffffffefffffbfffbg47/bg56/cg11/9fbfffdg11/eg32/dg11/dfffff7g38/bfffffeg95/e",
  "g58/7g35/7g14/bg327/"]

/-- Packed bitset 7 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask7 : Nat := sunMask% [
  "g41/dg35/5fffff7g210/6g29/7ffffdg12/dg11/efffffdffffdg12/dg47/5g11/6g59/efffff6ffff6g6",
  "0/7ff7g193/7g30/dffffdg23/dg11/dg215/dffffffdg32/dg19/dffffffdffffdg96/dfdg11/dfffdg58",
  "/d6feg26/eg12/efeffeg15/dfcffcff6dfffffffc7f7g48/dfdg11/eg35/d7g16/dg17/dfffffc7g46/d5",
  "g14/eg89/eg53/eg26/7fefffffffff7f5effffeg35/eg48/7g65/eg11/eg23/eg197/7g31/ddg32/dffff",
  "f5fdfffffdfffdg25/dg75/eg11/efdfffffffffdfdg11/ddffcg232/6g18/dg22/6g12/dfffffeffffeg4",
  "1/7ffffffeg50/dg14/dfefffdfeg54/dg53/7g23/dffdg14/dg26/dg514/eg17/eg17/eg126/dfffffdg5",
  "6/dfffff7g578/"]

/-- Packed bitset 8 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask8 : Nat := sunMask% [
  "fd99cbf3fb6ff1fff0fffffffbf9f1fffffffde9ddfdfffcfffffff999fffbeffff5ef4ff5ff54fffff5f9",
  "fddffffffffdfddaffffffffddf7fffffff18f5ff999ddf5f9d9g150/9d9fcfbfafefffffebfffffbfffff",
  "ffdffef9fffd8fdffcdfffffbbdbfdffffffffddfffffefeeg18/ddfffafdcg11/cfccfddfffddffdbdf9f",
  "df9ddfdffbd9fd63a3fff3fff3f7fff7fbf9f9fffdg16/efffffbbfbabdbfa2fd1ff03bfff8ffffdf7f7f6",
  "g12/6f9ff157f5f5ffffff33f7fff391f3dbbff993f1g147/dbfdbf7ff6ffdffdff7ff73f7fffbfffffff5",
  "eff8ffffe6ffeff6fdbfdbfffffff5ef5cf5aff0g19/dffdaffafe1f5fff5fdffcffffffff5fff5fdbffff",
  "fffdg146/9f9f9fffffffdfff9fffff3g18/cdfffd6ffff7dff9ffddfbfdedf5fd7bfff3cffffffff7g19/",
  "15ff5ffedfffd69f3ffd9f9fbg13/b9ff8f3e36fffff7effffff99f3f945f76f91f379cdffefaffbfafbbf",
  "ffabeffe2de36c898fe86faffffbdbfdffffffcffffa4f8ffdf5dffffdffedffffffb1937975d77dd7d7ff",
  "abbbfa6fe7ffe7fff7b7ffffb3f3fbf7ffffb3e3faefffff2fe3f2fbbffbg14/aff2bfbffffbe3f7g19/7f",
  "7f7ffffff23a3fffbbbff7fb3fbffffffbf9bdfafe36fffff6abfff7ffffbff6ff7efffffff6ff7f4fffff",
  "7bfbbffefcff9ffffff2fff4f2f8ff5ffe7e6ffffffeffffb6f8fefffffffffdfcdaff35f3f9f79ffd75ff",
  "fffffbfbbff67a3fff7fffbffffffb7f3fb7ff7ff3fe7ffeffffffff7ffbffffbfffffff7ebfff7fffb7ff",
  "ffff7ebffffffffeffffb6g13/efffafbfff37bbfbffbbfbffffff9fbdffe7fffff5fff0bffff3ddf9ffdf",
  "fdffffffffc5fffcefebf2ffffffafeffbb7ebfeg13/dfff5g12/cdeff5fffdf5efeffef5b9ff95bbfff7b",
  "bfb95ffffafffefb7ffeg13/d5fff1d5g16/affff79dffff9dffffbfff7dcdffe9affff7f5ff65ffffffef",
  "fffbcdfff1d5fff5edffedf5ffffd5ff75d5ff7db7g150/bfeb37ebffffffeffffffbf7fbfbffffff77ef7",
  "fffffff3fefe3ffffffbffffb77ef6f77ff633feff7ffebe7g11/b7fffefffffffffefeff7abfff7bb7fff",
  "ffffb7fbffcfddfdeg10/7g24/dff7f5eff7g14/efdffddfdfffcfdffdfff5ffffffffcfffffdfdff5ffd7",
  "f5fffffdffd5ffdfd5fdffffffdfd5ffddddccffffffd9ff44ffffff99fbfdfdfdfffffffffdfff63ffbff",
  "ffffffdfcffcffffff7fff54ffaff5g15/ddefb8fedfddff5ffcfcc3f897f3fbbf759f95d99ffdg14/3fff",
  "3ffffffd3f1ff47ff6f3ff1f8c7f7d63ff3efdfffdffffffc2ff14c23ff662ffffff3f15dffffffcffddfe",
  "bg16/b7f1df13fff1ffffffb3f3ffaffdcfabbbffe9ffffbffffffbfdfffdfdffffebdfeg12/dfddfa9fbf",
  "ffdfbffafbfffafaffff9efffffffffedfddg13/edffffeba9fffdfddffbf9g14/ebbbeffdffefffffffdf",
  "ffffcfffef9fdg12/befffffffabfbffadf9ef8dffefff9fffffdfefffffffddffffcdffefffffffeddfef",
  "b999ff9dfdffd9f9ffffffffbffbdfffffffdfff53fffffffff3f37ff77f3ff37b7ffff7ffffff9f9bdf9f",
  "fbff3fdf5fdf9ff3df9ffffff3g14/7f9ff3ffdff7ffdfdf3f935f9f9bfb5fbf5b9fd3dff9f9ddf7e7eff1",
  "ff55f7ff7ff1f9fdfdf5fffffffff5ffccg14/dffcg14/8g16/dfddffffffff5d5f5fffffff5e55ff99155",
  "f1f15dfffffffddfcf7fe76ff5ff5fffff7ffdfdff6df56g13/6ff7ffddddffcdg10/dfcfcg25/cdcfef77",
  "f7ffedffcf75c5ff5dd7ff55df5ffddfffbbbfffbbabfffffffefffffffff7f77ff7ffffeffafff7f7bfe7",
  "f2g12/bfebff3fbff3bfafffffeg14/effaff77ff7ffffeffe7ba3ff3fb3ff7bf3ffffffff9ffbffffffff",
  "d7g10/bg12/7g10/2ffbffffffffcg11/1fffffdg17/cg11/7ff5ffffffffaff9ffdfffff57f1fff7f7ffb",
  "ffdffabffefe3ff6fbffffffbffff6ff5efbbffff6ff7ef3fffeffffdfffbg16/2ffffff3g22/77f5g15/3",
  "ff7fffffffbbfffffbfbffffb37fffff77fffffff3f3fffffffffbf37g14/bbbfffffffff7f77ff3bf7g10",
  "/3f7g13/bbffffff7fffffffff3bf7ff3b377f3b77g295/"]

/-- Packed bitset 9 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask9 : Nat := sunMask% [
  "fd99cbf3fb6ff1fff0fffffbf3f9f1fffffff9e9ddfdfffcfffffff999fffbeffff5ef4ff5ff54fffff5f1",
  "f95ffffffffdfddaffffffffddf7fffffff18f5ff999d9f5f959g150/9d9fcfbfafefffffebbffffbfdfff",
  "fddffef9fffd8fdffcdfffffb9dbfdffffffffddfffffefeeg18/ddfffafdcg11/cfccfd9fffddffdbdf9f",
  "df9ddfdffb99f923a3fff3fff3f7fff7fbf9f9fffdg14/7fefffffbbfb8bdbfa2fd1ff03bfff0ffffdf7f7",
  "f6g12/4f9ff157f5f5ffffff33f7fff391f3dbbff993f1g147/dbfdbf7bf6ffdffdff7ff73f7fff3ffffff",
  "f5eff8ffffe6ffeff6fdbfdbfffffff5ef5cf5aff0g19/dffdaffafe1f5fff5fdffcffffffff5ff75fdbff",
  "fffffdg146/9f9f9fffffffdfff9fffff3g18/cdfffd6ffff7dbf9ffd9fbfd6df5fd7bfff3cffffffff3g1",
  "9/15ff5ffedfffd69f3ffd9f9fbg13/99ff8f3a36fffff7effffff91f3f945f76f11f379cdffef2ff3fafb",
  "bbffabebfa25e36c898fe82faffffbdbfdffffffcffffa4f8ffdf5dffffdffedffffffb1937975d77dd7d7",
  "ffabbbfa6fe7ffe7fff7b7ffffb3f3f3f7ffffb3e3faefffff2fe3f2fbbffbg14/aff23fbffff3e3f7g19/",
  "7f7f7ffffff23a3fffbbbfb7fb3fbf7ffffbf9bdfafa36fffff62bfff7ffff3ff6ff7efffffff6ff7f4fff",
  "ff7bfbbfbefcbf9ffffff2fff4f2f8ff5ffe766ffffffeffffb6f8fefffffffffdfcdaff35f3f93717fd75",
  "fffffffbfbbff67a3fff7fffbffffffb7f3fb77f7ff3fe3ffeffffffff7ffbffffbfffffff7e3fff7bffb7",
  "ffffff7ebffffffffeffffb6g13/efffafbbff37b3fbffbbfbffffff9fb9ffe7fffff5fff0b7fff3ddf9ff",
  "dffdffffffffc5fff4afebf2ffffffafebfbb7ebfeg13/5fff5g12/cdeff5dffdf5efeffef5b9ff95bbfff",
  "7bbfb95ffffafffefb7ff6g13/95fff1d5g16/affff39dffff9dffffbfff7d8dffe9affff7f5ff65ffffff",
  "cffffbcdfff1d5fff5edffedf5ffffd5ff75d5ff79b7g150/bfeb37ebffffffeffffffbf7fbf3ffffff77e",
  "f7fffffff3fefe3ffffffbffffb77ef6f37ff633feff7ffebe7g11/b7fffefffffffffefeff7abfff7bb7f",
  "ffffffb7fbffcfddfdeg10/7g21/7ffdff7f5eff7f7g12/efdffddfdfffcfdffdfff5ffffffffcfffffdfd",
  "ff5ffd7f5fffffdffd5ffdfd5f5ffffffdfd5ffddddccffffffd9ff44ffffff99fbfdfdfdfffffffffdfff",
  "63ffbffffffffdfcffcffffff5fff54ffaff5g15/dde7b8fe5fddff5ffcfcc3f897f3fbbf759f95d99ffdg",
  "14/3fff3ffffff93f1ff47ff6f3ff1f847f7d63ff3efdfffdffffffc2ff14c03ff622ffffff3f15dffffff",
  "cffddfebg16/37f1df13fff1ffffffb3f3ffafb9cfabbbffe9ffffbffffffbfdfffdfdfffbebdfeg12/dfd",
  "dfa9fbfffdfbffafbfffafaffff9efffffffffedfddg13/edffffaba9fffdfddffbf9g14/abbbeff9ffeff",
  "fffffdfffffcfffef9fdg12/befffffffabfbffadf9ef8dffefff9fffffdfefffffffddffffcdffeffffff",
  "feddfefb999ff9dfdffd9f9ffffffff9ffbdfffffffdfff53fffffffff3f35ff77f3ff37b7ff7f7ffffff9",
  "f9bdb9ffbff3fdf5f9f9ff39f9ffffff3g14/7f9ff3ffd7f7ffdfdf3f935f9f9bfb5fbf5b9fd3dff9f9ddf",
  "7e76ff1ff55f7ff7ff1f1f5f5f5fffffffff5ffccg14/dffcg14/8g16/dfddffffffff5d5f5fffffff5e55",
  "ff99155f1f15dfffffffddfcf77e76ff5ff5fffff7ffdfdff6df56g13/6ff7ffddddffcdg10/dfcfcg25/4",
  "dcfef77f7ffedffcf75c5ff5dd7ff55df5ffddfffbbbfffbbabfffffffafffffffff7f77ff7fffbeffafff",
  "7f7bfe7f2g12/bfebff3bbff3bfafffffeg14/effaff77ff7ffffeffe3ba3ff3fb3ff7bf3ffffffff9ffbf",
  "fffffffd7g10/9g12/7g10/2ffbffffffffcg11/17ffffdg17/cg11/77f5ffffffffaff9ff9fffff57f1ff",
  "f7f7ffbbfdffabffefe3ff6fbffffffbffff6ff56fbbffff67f7ef3fffeffffdfffbg16/2ffffff3g22/77",
  "f5g15/3ff7fffffffbbfffffbfbffffb37fffff77fffffff3f3fffffffffbf37g14/bbbfffffffff7f77ff",
  "3bf7ffffffff3f3f7g13/bbffff7f7fffffffff3bf7ff3b377f3b37g295/"]

/-- Packed bitset 10 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask10 : Nat := sunMask% [
  "ff9fcbg32/efdffffffdffffffffbg13/effffff4fffff5ffffdg33/df5g163/9f9fdg18/bg10/efdffffd",
  "fffffdfffffbbfffdfffffffffdg47/efefffdfffdfffdfffdfff9fdfdfffd9fd6g50/bfbafdbffafd9ff4",
  "fffffbffffffff7feg14/bff1g20/91f3fffffffff1g148/bfdbg16/7bg17/afffff7g26/bff1g23/affbf",
  "f1g10/cg12/5g10/dg148/9f9g17/bg24/effff7dffdffdffbffeffffdfffff3fffffffff7g19/1ffffffe",
  "ffffdefffffdffbfbg14/9ffbg28/7g13/bffbfbffbfffbffffffffbg16/dbfdg12/dffffdg11/dffffffb",
  "f9bf9ffffffdff7fffffbfa6feg39/2feff2g20/effabfffffffe3f7g30/6fe7fffffbfffffbfbffffffbf",
  "9bdfafeg25/eg10/7fffffff7bfbbg14/6fffff3f9ff5ffe7e6g11/b7fbg11/dfddeff75f3f9f7fffd7fff",
  "fffffbfbbffefag45/bffffbffffffffeffffffffbffffffffebffffffffeg19/efffefffffffbbfbffbbf",
  "bffffffdfbfffeg40/defebf2g35/5g12/dffff7ffffffffeffffffdff9fbfffffbbfbbg11/bg47/bfffff",
  "9fffffbffffdcffffbg10/efffffffeffffbfffffdffffffefffedffffffdffffdfffffdbg151/bffb3g16",
  "/bg16/7g12/3g18/7ffff37ffff7fffff7g11/b7g25/bb7g10/bffdfddg43/7eg17/efdfffdfdg12/dg19/",
  "7g18/dfddg16/dfcg46/bg28/bg19/dg15/cfefffcffffffbg12/dg35/7ffffbfbffffd7fffbffdfffdg19",
  "/3fffffffff5fffffffeg26/dff3ffff3ffffffbffbfffffdcfffbg31/dg16/ddffffbg10/bg11/eg12/dd",
  "g21/edg11/dg14/efbg27/dg14/bffffffffaffbffaff9ff8fffffff9g21/dg11/efdfffffddffdffdg47/",
  "77ffffb7bg14/bbffbffbffbfffffffbff3ffbffffff3g14/7fbff3g12/7fff7fbfbbfb7fbffbbg295/bg3",
  "0/7fffffffaffffffbff7f2g12/bffbffbfbff3bfbg23/bff7g15/7ffbfb3fffff7ffffffffbffbg44/3ff",
  "bffffffffcg11/1fffffdg17/eg26/dffdfffff7ff1fffff7ffbg33/efbg41/3g59/bg13/bg78/7f7g14/b",
  "g23/bf77ffb7g296/"]

/-- Packed bitset 11 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask11 : Nat := sunMask% [
  "ff99dbfffbfffffff0fffffffff9f9fffffffff9ddfffffcffffffff99g12/7ffffff4fffffffffddg10/d",
  "dg10/dg10/8fffff99dffffbg154/dfdfffafeg12/bg10/effffff9fffffdfffffbffffdfffffffffdg35/",
  "dg11/cfcg11/dbffbfffffdffffffdfdffbg18/dfdg30/bfdfff7fddff1g16/7g14/dfffdg11/7fffffff9",
  "df7fffffffffdg148/bffbffff6g11/7bg17/bffffeeffefffffbfdbg10/7ffffff8g22/dfffbff9g10/cg",
  "15/bfffffffdg148/9f9g11/9fffff3g18/cffffd6ffff7dffdffdffbfffff5fdfffff3fffffffff7g19/1",
  "dff7ffefffff6ff7fffff9fbg17/8fffb6ffffffeffffffbff3fbfff77fbff77bdfffeffffbfbffffffbff",
  "ffffff77g16/bfdffffffdfffffdffffdg10/efffffffbff37bffff7g153/bfffffebeffffffafffffffff",
  "bfffff7ffffffff6ff7f7fffff7g18/6g29/7fbg15/eff37f3fbf7ffff77fffffffbfbbffffabg20/7ffff",
  "f7ff7g11/7ffbg32/bg32/efbfff3ffbffffbbffffffff9fbg14/3fffff7dg17/dffffdg12/bg28/5g12/d",
  "g11/efefffffbfff9fffffffbffbffffffeg23/dffffdg23/7dfffffdg10/dcg29/dffff5g184/ebffebg1",
  "7/bfbffffff7g11/7fefe3g18/7ffff3fffffffffbf7g12/7g13/efffffbfffffbbg11/bffcfddg13/7g24",
  "/dffff7g20/dfffdg14/dffffffffdg13/dg12/dffdfddffffffffdffdffffffeeffffffdffff4ffffff9f",
  "fbg19/67ffbffffffffdfdfffffffff7ffff4g21/ddfffdfffffdfffffcfce7ff9ff3fbbf77ffbff9fffdg",
  "18/7ffffffdff5ff6fff6f7ff7ffeff7f6fff7ffdfffdfffffff7ff57dg15/55dffffffdffddg22/5ff5ff",
  "ff7fffffffff7ffffffcffffbg29/bdg17/dffffbg36/dg22/bg11/bg44/9fdg12/bffffffffbffbffffff",
  "ff9g29/dg20/9ff9ffdg14/bffbdfffffffdffff3fffffffff3fb7ff77f3ff37b7g11/9fdbdf9ffbffffdf",
  "7fdffff3fffffffff3g22/dfffffffdfffffdfbffbfb7fff7f9fd3fffffbffffffeg11/7g23/eeg63/7g12",
  "/7ffff777fff37fffffffffdfcg17/7fffffff6fff6g13/6fffffdfdfffdg11/dg29/dfdfffffffffefffc",
  "f7fcfff7g13/dg11/bffffffffefffffffff7ff7ff7g16/e7f2g18/3ffff3g26/bff7ffffffffeffe7fa3f",
  "f3fb3g14/dffbffffffffdg47/dg11/5g23/dg14/5g20/7ff3fffff7g12/eg119/7g21/bb7ffffff7fffff",
  "ffff3g11/37g15/bbg11/77g40/7g12/7ffff377ffb77g295/"]

/-- Packed bitset 12 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask12 : Nat := sunMask% [
  "ff9fcbg11/3g20/efdffffffcg22/dfffffd4g10/dg11/dag20/8f5g165/dfdfffefeg23/efffffdcfffff",
  "dg10/dg42/eg14/cfceffdfffffffdfffdfffffdffffffdfdefbg51/bfdfffbffdff4fbg14/eg12/7fdg15",
  "/3ffffffffdffffbffd9ffdg148/bffbffff6g11/7bg17/afffffeg22/dfffbff8g23/affbff9g10/cg23/",
  "dg148/9f9g11/bfffffbg24/effff7dff9ffdffbfffffdfdfffff3fffffffff7g19/1g12/effffffff9g24",
  "/7fffff7g17/7fffffffdffffffffbg14/bffbg17/bffffffffdfffffdg23/bff37g18/befeg27/bffbfbe",
  "fffffefeffaffbffbg14/affaffffffffebg34/bbfffffbffffbbfbffffffbfbfffffef6fffff7bg15/7ef",
  "ffffff6ff7f6fffff7bfbffffffffbffffff2fff7g24/b6fag13/efaff77f3fff7ffff7ffffffffbfbbff6",
  "fag27/3fe7g29/bg17/bffffffffefffff6g17/afbfff7ffbffffbbffffffff9fbfffeg10/3g24/cffffdg",
  "12/bffffbg23/5g12/dg13/efffffbfff9fffffffbffbg10/efffffeg42/7g18/efffeg11/67ffffffefff",
  "ffeg15/eg174/b3feg27/7fef7fffffff7fefe3g18/7fff73ffffffffebf7g11/b7g13/efefffabfffffbf",
  "fffffffbffbffcfddg13/7g24/dffff7eg23/dfdg12/dffffffffdg25/ddffdffdffffffffdffffffffdcg",
  "11/7g82/ddfff9g11/cfcfff89fffffbfffffdg25/3g18/7ff9f9ffffff7ffbffdfffdg10/9dfffff76fff",
  "ffffff9fdffffffcfffdfeg20/9ff7g14/bffffffcfffbg30/bdg17/dffffbfffffbg16/eg13/dg21/abff",
  "ffffdffffbg14/efbg27/9g14/bffffffffbffbfffff9ff8g29/cg11/efffffbf99ff9ffdg30/73g15/77f",
  "ffff7bfffff7fffffffffbffbffbg10/bff3fffffffff3g32/7ff77fffffffffbffbbffffffff9dg17/7g2",
  "3/cg18/dg33/ddg22/55ffff57ffff1fdg183/7fffffffafffffffff7f2g12/bfffff3fbff3g26/bff7g11",
  "/e7fb3ff3ff3g14/bffbg44/6ffbffffffffdg11/1g23/cg23/aff9ffdffffffff3fffff7ffbffdg12/7g1",
  "6/7efbg15/effffdg72/7fffffffbg13/bf7fffff77g21/77g33/bf7g10/7g16/bg19/7ffff77fffb7g296",
  "/"]

/-- Packed bitset 13 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask13 : Nat := sunMask% [
  "fddfcffbffeg14/bfff1fffffffdffddfdfffdfffffffb9ffffbffffffff6ffffff5fffff5f9ffdg11/dag",
  "19/deffffd9fddffffd9g150/dfffdfffffeg23/ef9ffff9ffffddfffffbbfffdg37/dg21/cdffffffdfff",
  "dbdfffdf9fffdfffddfdfbf3g15/bfffffffdg22/bbfbbbdbff3fd1ff3fffffdffffdfff7f7g14/bg23/91",
  "f3fffffffbf9g147/dfffff7ffeffffffff7ff7g14/dfff9fffff7ffeffeg14/ef7dfffff1g19/dffdbffb",
  "ff1fffffffdffcffffffff5fff5fdbfffffffdg294/ef7f7eg13/bbf3fbf5ff6ff5fb79fffffffffbfbfbf",
  "fffbffffffff3ef9ffff8fffffffbfbfdg11/edffffdfffffffdffedffffffbdf379fdff7dd7f7g148/dfd",
  "fffe3eg11/7ffffbg17/7f5ffffffffbbg14/6fffff7fdff5fff7e6g11/b7fbg11/dfddefffdfff9ff9ffd",
  "75g15/abg14/bffbfbg24/bffffbffffffffebfffffffbfffffffffbg13/bg14/efffefffffbffbfbg12/d",
  "g23/dg18/dfffdffeffaffffffag24/dfffdg12/ddfffdffffffffeffefdffff9dbfffffbffbbfffffeg23",
  "/dg23/efffff9fffff9fffffbffffdcffff9g24/dffffdffffffeffffdg12/dffffdg157/7fbg15/7fbfff",
  "fffff77g34/7g14/bg14/7g25/bb7ffffffff7fbffcfddfdg39/7f5g18/efdfffdg14/5g19/7g11/dfffff",
  "fdfd5fdffffffdff5ffffffeg20/9fbfffdg19/bg28/eg19/dg15/cfcg10/bfff9ff5ff9ffdg26/7fffff7",
  "ff6ffffffbffffd7ffffefffffdg68/7fff1fffffff7fffffffdcg20/bfdfffdfdffffffdg14/dfddfbffb",
  "g21/9g37/dfffffffffbfdg44/dg14/befffffffabfbffefffef8fffffffdfffffffeffffffffdffffdg12",
  "/ddfeffdfdffddfdffd9f9g35/3f3fff77ffffb7bg14/dbdf9ffbffffdf7ffffff3dfdffffff3g28/dfdff",
  "fdfdf9fdbff5fff5b9fdfdg339/effag12/bfebffbffffbffeg23/bg11/efffffefffbffbg38/bg12/7g10",
  "/effbffffffffcg11/1fffffdg53/7ff1fff7f7g63/bg77/bg12/bg16/bg11/bff7g14/bbg13/7g56/7bf7",
  "7fbbg297/"]

/-- Packed bitset 14 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask14 : Nat := sunMask% [
  "ff9fc8ffff6g11/7g15/efcfffcffcg14/afffffcfcfffff44g10/d5ffaf63ffffdg21/9f53g164/9bcfff",
  "ef66g11/bg10/effff74effc7c5fff3f2fffbdffffbf9ffdg25/73fffbfag20/9773fff35fffdfffffcfda",
  "fffdf8eg49/dffbaf9fffafddfc4g16/eg14/9ffbg12/3ffffbfffdffffbff99ffdffbfbffag30/9feff8d",
  "feffefffffeffffffdfeffdbfeffeffag15/bfaffabffffeffbff9ffffffffeffdbfbg14/dffeffaff9dd9",
  "ffffe6g10/7bg15/7eafff7f6fff7g10/bfffffdddfff9ff0g23/aff9ff1g10/cfffb7f6fffdg10/dddag1",
  "47/9e9g16/7g25/efffe7dff9ffdffbffeffdedefff63fffffffff76g10/dffffffe1g12/efffffdff9g11",
  "/7f7ff9fdg29/7fffffffdfdfdfbff3ffffbfff9f9fffbffbg16/dfdfbfff7fffffffffdg13/dfffffffbf",
  "fb5fffffff9ff3dffff9f96feff6g11/bg12/9ff9fbefefff2feff2fffffbg14/eff0ffffffffeff5efeff",
  "6g11/7g18/9ff9fffff9f9cfedffbfbbffffef66g21/7efffffffffe7f6fffff6bfbbffefaffbffffff2g1",
  "3/efeeffffffbffffbffafeg11/efaff7723fff7ffff7ffffffffbfbbff6fef66g21/77fffffffffe7f6ff",
  "f7e6g15/beeffbf7bg10/6fffef66effffeffffe7ffffffffefeeafbfff7ff3ffffb3fbfff7f39fb9ffeg2",
  "6/7g11/7f5g12/afaffbbfebg17/7f5g17/7ffffffffefffffadfbdfffffffbffbg16/eg12/bg18/efffef",
  "ffffffbfffffafffffafffffefffebg10/efafffebaffffbffffefffffffefffeffffffbg12/ag151/bffb",
  "7ffff7g28/7g12/3g18/3fff73g11/7bfbf7bfffbfbg18/3fbff3bffb7fffffffbffbf3dfddg38/dffff7e",
  "g11/cfdfffffdfffcfdg11/ddffeffff7g26/ddf7dffdg16/ddcfffffeg33/dg23/cfeg21/af7ffffddfff",
  "bfefffffffffcfefff8d7ffffbffffddffffffdffffffeg30/7ffbfbffffff6ffbffdg14/9dfffff74ffff",
  "fffffdfcffff7feffbg20/6ffdf27ffffffff9f9effbfaffb9cg29/effffbffffcfdg10/ddffffbfffffbf",
  "fff9g17/effffff9dg21/8dfffffddffff9g14/efff7g34/7fffff3ffffffffafbbffeff9ff8fff7g10/57",
  "fffff7g19/efffffbfb5ffdffdg47/77ffffb7bfffff7fffffffffbfbbffbffffffffbffff3g18/bffbfff",
  "fbff3g12/7ff77fbffbffffbffbbffffbfffdcfefff66g10/7g13/7fe76e6fefcg13/efcffcefefeg19/ef",
  "ff66effddeg18/7fe7f67ff57fffd5g185/7ffbffbfaffffffaff7f2bfbffbffffffaffffebfbff3g11/eb",
  "fbffbaffbffffbff7ffffffeffffeafb7fabffbfffff3ffffffffbfbbg35/5ffffffff2ffbffffffffcfff",
  "fffffbff1fbg21/aff9g20/afbdff1fffffffb9fffff7ff9ff9g30/efbffbff6fffef3ffbeg10/bfffffde",
  "g19/bfff6g34/bffffffff8ffbg12/77g27/37g10/bfffffbg18/7g10/7f7fffffffffbffffbg20/7ffff7",
  "fffb7g296/"]

/-- Packed bitset 15 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask15 : Nat := sunMask% [
  "ff9fc8ffff6g11/7g15/efcfffcffcg14/afffffcfcfffff44g10/d5ffaf63ffffdg21/9f53g164/9bcfff",
  "ef66g11/bg10/effff74effc7c5fff3f2fffbdffffbf9ffdg25/73fffbfag20/9773fff35fffdfffffcfda",
  "fffdf8eg49/dffbaf9fffafddfc4g16/eg14/9ffbg12/3ffffbfffdffffbff99ffdffbfbffag30/9feff8d",
  "feffefffffeffffffdfeffdbfeffeffag15/bfaffabffffeffbff9ffffffffeffdbfbg14/dffeffaff9dd9",
  "ffffe6g10/7bg15/7eafff7f6fff7g10/bfffffdddfff9ff0g23/aff9ff1g10/cfffb7f6fffdg10/dddag1",
  "47/9e9g16/7g25/efffe7dff9ffdffbffeffdedefff63fffffffff76g10/dffffffe1g12/efffffdff9g11",
  "/7f7ff9fdg28/77fffffffdfdfdf3ff3ffffbfff9f9fffbffbg16/dfdfbfff7fffffffffdg13/dfffffffb",
  "ff35fffffff9ff3dffff9f96feff6g11/bg12/9ff9fbefefff2feff2fffffbg14/eff0ffffffffeff5efef",
  "f6g11/7g18/9ff9fffff9f9cfedffbfbbffffef66g21/7efffffffffe7f6fffff6bfbbffefaffbffffff2g",
  "13/efeeffffffbffffbffafeg11/efaff7723fff7ffff7ffffffffbfbbff6fef66g21/77fffffffffe7f6f",
  "ff7e6g15/beeffbf7bg10/6fffef66effffeffffe7ffffffffefeeafbfff7ff3ffffb3fbfff7f39fb9ffeg",
  "26/7g11/7f5g12/afaffbbfebg17/7f5g17/7ffffffffefffffadfbdfffffffbffbg16/eg12/bg18/efffe",
  "fffffffbfffffafffffafffffefffebg10/efafffebaffffbffffefffffffefffeffffffbg12/ag151/bff",
  "b7ffff7g28/7g12/3g18/3fff73g11/7bfbf7bfffbfbg18/3fbff33ffb7fffffffbffbf3dfddg38/dffff7",
  "eg11/cfdfffffdfffcfdg11/ddffeffff7g26/ddf7dffdg16/ddcfffffeg33/dg23/cfeg21/af7ffffddff",
  "fbfefffffffffcfefff8d7ffffbffffddffffffdffffffeg30/7ffbfbffffff6ffbffdg14/9dfffff74fff",
  "ffffffdfcffff7feffbg20/6ffdf27ffffffff9f9effbfaffb9cg29/effffbffffcfdg10/ddffffbfffffb",
  "ffff9g17/effffff9dg21/8dfffffddffff9g14/efff7g34/7fffff3ffffffffafbbffeff9ff8fff7g10/5",
  "7fffff7g19/efffffbfb5ffdff5g47/77ffff37bfff7f7fffffffffbfbbffbffffffffbffff3g18/bffbff",
  "ffbff3g12/7ff77fbffbffffbffbbffffbfffdcf6fff66g10/7g13/7fe76e6fefcg13/efcffcefefeg19/e",
  "fff66effddeg18/7fe7f67ff57fffd5g185/7ffbff3faffffffaff7f2bfbffbffffffaffffebfbff3g11/e",
  "bfbffbaffbffffbff7ffffffeffffeafb7fabffbfffff3ffffffffbfbbg35/5ffffffff2ffbffffffffcff",
  "ffffffbff1fbg21/aff9g20/afbdff1fffffffb9fffff7ff9ff9g30/efbffbff6fffef3ffbeg10/bfffffd",
  "eg19/bfff6g34/bffffffff8ffbg12/77g27/37g10/bfffffbg18/7g10/7f7fffffffffbffffbg20/7ffff",
  "7fffb7g296/"]

/-- Packed bitset 16 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask16 : Nat := sunMask% [
  "fffffbg83/7fffff3g233/efffff7g47/7g53/ag53/bg11/e6g16/eg17/bg41/ag30/9ffffbdffffefffff",
  "eg12/bffffeg18/bffffag11/bg35/ag291/dg49/7fffdg19/3fffffffff7g11/dfffffff1g33/7f7g42/d",
  "fffffbff3g86/9ff3fffff9fbg30/9ff9fbefffff2ffff2fffffbg17/0g11/7effff6g39/bfbdg50/7f6ff",
  "fffeg18/ag16/eg11/bg21/7g11/7g11/bg49/6g17/eg24/effffefffff7g11/eg15/7fffff7f7fffdg29/",
  "7g11/7g20/bg20/7f7g17/7g15/dg13/bg29/bg18/eg11/bg11/bfffffeffffbg12/effffbeg17/eg23/ag",
  "154/bg66/3ffff3g12/bffffbfffbfbg36/bffbf3fffdg44/eg23/cg14/dffeffff7g197/eg30/7ffbfbff",
  "ffff6g28/4g11/effffffeffbg23/dg11/9f9effbfag57/dg41/dg23/dg11/dg53/7fffff3g14/effdffag",
  "14/5g26/effffffff5g53/7fffffbfbfffff7fffffffffbg19/3g29/7g29/bfffffbfffdg38/6g47/effff",
  "feffdg23/7g11/5g185/7ffbffbfaffffffbff7f2bffffbffffffbffffebffff3g11/ebffffbfffbffffff",
  "f7g11/efff7g23/bg35/dg32/9g50/dg11/9fffff7fffff9g32/bffbff6fffff7ffbg17/dg20/bg47/affb",
  "g41/bg11/bfffffbg29/7f7g45/7g296/"]

/-- Packed bitset 17 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask17 : Nat := sunMask% [
  "ff9fcag16/7g17/dffffffeg14/eg13/d5g10/dg11/dg21/9f5g165/dfcfffefeg29/defffffdg10/dffff",
  "ffdg35/eg20/dfffffffdfffdfffffcffffffdfdeg49/dfffbfdfffbffdfd4g16/eg14/dg15/3ffffffffd",
  "ffffbffddffdg148/bfdbffffeg11/7bg17/bg32/bff9g23/bffbff9g10/cg23/dg148/9e9g42/efffe7ff",
  "f9g13/dffff73fffffffff76g10/dffffffe1g12/efffffdffdg16/9fdg29/7fffffffdfffdffff3g14/bf",
  "fbg16/dfdg15/dg13/dfffffffbffb7fffffffdfffdffff9f9efeg27/9ff9fbefffffefeffafffffbg14/e",
  "ff8ffffffffeffdg39/9fffff9f9cfedffbfbfffffef6g22/7g11/7f6ffffffbfbfffffeffbffffff2g28/",
  "bffafeg11/efaff77f3fff7ffff7ffffffffbfbbff7g26/7g11/7f7g26/bg21/eg10/7g14/bfff7ffbg14/",
  "9fbdffeg38/7g14/bfeffbbffbg17/7f5g26/efffffadffdfffffffbffbg78/efffeg11/efffffffeg17/e",
  "fffeg19/eg154/b7g33/7g31/7fff73g11/7fffffffffbfbg20/bfffbffbffffffffbffbffdfddg68/dfdg",
  "12/dg34/ddffdffdg17/dcg94/ddfffbg11/dfefff8d7ffffbfffffdg44/7ffbfbffffff7ffbg17/9fffff",
  "f74fffffffffdfdffffffeffbg20/effdff7g11/effbfffff9cg34/bg17/ddg10/bg29/9dg21/8dfffffdd",
  "ffff9g14/eg44/bffffffffbffffffff9ff8g14/dg26/efffffbfbdffdffdg47/77ffffb7bfffff7ffffff",
  "fffbffbg16/3g21/bffffbff3g12/7ff77fffffffffbffbbffffffffdcfffff7g11/7g19/6fffcg15/cffc",
  "g30/effddeg18/7fe7ff7ff57ffff5g185/7fffffffafffffffff7f2bfbffbffffffbfffffbfbff3g21/bf",
  "fffbff7g11/effb7ffbffbfffff3ffffffffbffbg35/5ffffffff6g20/bff1g23/eff9g20/affdffdfffff",
  "fff9ffffffff9ffdg32/bfffff6fffff7g20/dg68/8g44/3g11/bfffffbg29/7g16/bg29/b7g296/"]

/-- Packed bitset 18 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask18 : Nat := sunMask% [
  "g47/eg41/5fffff7g29/7g201/7fefff7f7g47/7fffffeg47/eg66/6g16/eg30/3g206/7g11/7g239/dg44",
  "/effff7fffbg13/deffff3fffffffff7g11/dfffffff1g12/eg65/dfffffbff3g14/bffbg68/9ffbffffff",
  "fbg17/bg12/9ff9fbefffffaffffafffffbg17/8g11/dg48/cfffffbg32/7g11/7f6ffffffbg17/2g16/ef",
  "fffffbffffbg18/aff7f3g18/bg32/7g19/eg42/effffefffff7g11/eg24/bffdg41/7g20/bg20/7f7g17/",
  "7g15/dfbg60/eg29/eg23/eg17/eg23/eg154/bg66/3ffff3g12/bffffffffbg20/3ffff3g12/bffbffdff",
  "dg68/cg14/dfffffff7g27/df7g167/eg30/7ffbfbffffff6g28/4g11/cg30/effdf3g12/eg194/7fffff3",
  "g17/9ffag14/5g95/bfbfffff7fffffffffbg19/3g21/bfffffff3g39/dg35/7ff6g52/7effdg20/7ff7g1",
  "97/7ffbffffaffffffaff7f2bffffbffffffbfffffbffff3g12/bffffbeffbfffffff7ffffffeffffeaff7",
  "fbg18/bg38/dg29/bff9g47/effdg20/9ffdg32/bffbff6fffff7ffbg17/dg20/bg47/8ffbg41/3g11/bff",
  "fffbg29/7f7fffffffffbg25/7g306/"]

/-- Packed bitset 19 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask19 : Nat := sunMask% [
  "ffdfdbg32/efdg21/bfffffffdg17/d7ffef77g26/df5g165/dfcg18/bg10/efffffdefffffdfffffbffff",
  "dfffffffffdg26/bg26/dg11/dfffffdfdffffffeeg52/bafbfffafffff6g16/eg14/bffbg30/bg41/9fff",
  "fbg11/effffffdfffffbffffeg23/ag11/bg58/7g18/bfffff7g22/dfffbff9g23/bffbff1g10/cg23/dg1",
  "48/df9g42/effff7dffdffdg11/effff3g29/1g38/dg31/7fffffffdfffffbff3ffffbfffbfbffffffbg16",
  "/dfffffff7g43/9ff3fffff9f96feg27/9ff9fbefffff2feff2fffffbg14/eff2ffffffffeff7ffeff6g39",
  "/9f9dffdfffffbffffeg25/eg10/7f6fffff7ffffffffafffffffff2g13/efeeg11/bffbg13/effff77g10",
  "/7g11/bffefeg43/eg21/bffbg10/efffffffefffffffffefffffffffefeg15/bbfbfffffffffdffeg40/d",
  "g18/bffbg19/7g17/7g15/dg13/bg48/efffefffffffbfffffbfffffbfffffefffebg10/efffffebeffffb",
  "g12/eg23/bg154/b7g33/7g12/3g18/3fff73g14/bf7bfffbfbg39/bffffddg38/dffff7eg11/cfdfffffd",
  "fffdfdg12/dfffffff7g26/dg201/7ffbfbffffff7fffffdg22/4g11/effffffeffbg23/dg17/bfffffdcg",
  "41/dg10/ddffffbfffffbffffbg17/effffff9dg21/edg11/dg14/eg38/7fffff3ffffffffafbbffeff9ff",
  "8fff7g10/57g25/effffffff5g53/77ffffb7bfffff7fffffffffbffbffbg13/3g26/bff3g26/bffbbffff",
  "ffffdcg17/7g23/cg15/cg31/6ffffddg21/e7g10/d5g185/7fffffbfaffffffbff7f2bfbffbffffffbfff",
  "ffbfbff3g17/bfffbffffbff7g11/efff7g11/7g11/bg44/3ffbffffffffcg11/1g23/eff9g23/dg11/9ff",
  "fff7g36/efbfffff6fffef3fffeg41/6g43/bg81/7g10/7f7g14/bg29/b7g296/"]

/-- Packed bitset 20 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask20 : Nat := sunMask% [
  "ffcbdbg21/971ffff76ffe95dfffffdffffffff99d9ff9fffffff7dffffd4ffffd5g14/9dfag26/99d9fff",
  "bd9g150/dfff9f6fffag11/b7dffff7ffffed7fff5dffffdfffffbb9fff9fffffffafffff1fffd5g16/2fc",
  "g17/efffcdffffff5fff53bfffdf1fff1fefebfe6ff3g17/bfffff777g12/bfeffffffbfbafbbffafe37f2",
  "fbff22ffffffff77eg14/bffbg20/b373fffffffff3g146/efef8a3fefag11/37g12/3feffafffff7g17/d",
  "6fef7dbfbfd17fff95ffffabffffffefaffbffbf99ffffffefffccg10/7fffbfffffff1feffffaeg28/eff",
  "fffaffffffffeffafffffbffffffefeffffffffaefffffffbg47/bffbfffffffffdf9g29/dg11/dffffffd",
  "ffdfddffffd7ffffdfffffbfffffffffdfffffdg13/9ffffffdffffdffffffdffff9g12/cfcfbaffefeg13",
  "/9ff131fffd66fff9b8ffffffbffbfbffbbf9afbbfeffe3ae8f9fe0ffffbfffd9b9fff72fffffffdffffdf",
  "fffffdfffedffffffbf99f9ffffffffd77ffffbff6fe7g14/bff3fbfffff6g12/afebfag12/afebfeffeff",
  "aafffffffe3f3g39/bff3ff3fbffffffffdf9fffa3ag11/3ffffbb9ffffe4fffffffff7fdfffffbffbbbbf",
  "f9fffffffff7fffcf7f9fd5ff8300fff7ffff9ffb7fbfd9g20/9bf97fd75dffffffefebefefabag13/bffb",
  "bbffffeg17/efbfffbbffffffffebffbffffbffffbfffababffffefefffbbg14/efefffffffbffbffffbbf",
  "bffffffcfefffeg17/dffbfffffffeg11/dafebfag12/bff9fdg14/e9f8g12/dffffdffffffffeffefffff",
  "f9fbfffbfbffb9ffdffefefef3fbfag13/9fffbffffffeffffb8fffffdafffbebfffbf8fffff3ffffd8fff",
  "e9g10/afffff6fcfaffa5fbffdffffffefefeeffffff5fff7d7fbf791fffbg147/df9f3ffbg17/93ffffff",
  "f7fdd5g15/bfbg13/1fffff5fdfffffdf9ffffd3fffffff5fbfbfffffffffdfdfffffffffb95f3ff9ffffd",
  "b1fcfcdfdg41/dafebfbg14/dbfddf8ffbfffffffff9g19/bg11/dffffff9fddf9ffffff9fd9ffffcb8g22",
  "/b3g17/dffffbbg15/cf6fffffffffcfdfffff7fffff3fffcfdfffff9fffffffffcfeg10/bffffff5fffdf",
  "1fefffeeg16/bfdff77fffff66fffbfbfff7ffffffefdfffddg16/e4ffffbfffff1ffff72fcfffffdfffdf",
  "ffffffcffffcffffffdff7f5ffffffbff3ffcffd8feg20/dbffffdffffffdfffffdg10/ddfbffbffffffbf",
  "8fffffcfffffffffbfffffbg37/bffddg13/bfa3ag17/7fffff7fffef7ffff7ffffebafdf9fbfbfbbffbff",
  "1af9fffefff9fbfffff2ffffdbfffcfbfdg11/dfcfefffffffdff5ffbff17g299/8f7fe7eg11/3ffffdbff",
  "ff77f3ffd1g13/bfddffffdfff3ff53fffcfffffff9g10/defffffff7fffdfffffffefffcg10/55f7fd55f",
  "ffdfffffefbg19/bffbfbg18/bfeffag12/bfebfebffffbffffffffeffeffffafffefbfffbfbg11/efffff",
  "ffbffbfbg15/b9f6ff7g14/9ff9bg11/9fffffffbffbffffff9fcg11/9fffdfdg14/dffefff9f5g29/7ff5",
  "dffff7g38/bg89/bg25/bfbg17/bg11/3bg10/bbffbfbg11/7fffbffbffbfffffbf7bffffbfffffbg27/bf",
  "7bffbg297/"]

/-- Packed bitset 21 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask21 : Nat := sunMask% [
  "ffcbdbfffbg17/971ffff76ffe95dfffffdffffffff99d9ff9fffffff7dffffd4ffffd5g14/9dfag26/99d",
  "9fffb59g150/dfff9f2fffag11/37dffff7ffffed7fff5dffffdfffffbb9fff9fffffffafffff1fffd5g16",
  "/2fcg17/efffcdffffff5fff53bfffdf1fff1fefebfe2ff3g17/bfffff777g12/bfeffffffbfbafbbff2fe",
  "37f2fbff22ffffffff776g14/bffbg20/b373fffffffff3g146/efef8a3fafag11/37g12/3feffafffff7g",
  "17/d6fef7d3fbfd17fff95ffffabffffffefaffbffbf99ffffffefffccg10/7fffbfffffff1feffffaeg28",
  "/efffffaffffffffeffafffffbffbfffefeffffffffaefffffffbg47/bffbfffffffffdf9g29/dg11/dfff",
  "fffdffdfddffffd7ffffd7ffffbfffffffff5fffffdg13/9ffffffdffffdffffffdffff9g12/cfcfbaffef",
  "eg13/9ff131fff566fff9b8ffffffbffbfbffbbf9afbbfeffe32e8f9fe0bfffbfff99b9fff72fffffffdff",
  "ffdffffffdfffedffffffbf99f9ffffffffd77ffffbff6fe7g14/bff3f3fffff6g12/afebfag12/afebfef",
  "feff22fffffffe3f3g39/bff3ff3fbffffffffdb9fffa3ag11/3ffffbb9fff7e4fffffffff7f5fffffbffb",
  "bbbff9bffffffff7fffcf7f9fd5ff8300fff7ffff9ffb7fbfd9g20/9bf97fd75dffffffefebafefabag13/",
  "bffbbbffffeg17/efbffbbbffffffffebffbfbffbffffbfffababffffefefffbbg14/efefffffffbffbfff",
  "fbbfbffffffcfefffeg17/dffbfffffffeg11/dafebfag12/bff9fdg14/e9f8g12/dffffdffffffffeffef",
  "fffff9fbfffbfbbfb9ff9ffefefef3fbfag13/9fff3ffffffeffffb8fffffdafffbebfffbf8fffff3ffffd",
  "8fffe9g10/2fffff6fcfaffa5fbffdffffffefefeeffffff5fff7d7fbf791fff3g147/df9f3ffbg17/93ff",
  "fffff7fdd5g15/bbbg13/1fffff5fdfffff9f9ffffd3fffffff5fbfbfffffffffdfdfffffffffb95f3ff9f",
  "fffdb1fcfcdfdg41/dafebfbg14/dbfddf8ffbfffffffff9g19/bg11/dffffff9fddf9ffffff9fd9ffffcb",
  "8g22/b3g17/dffffbbg15/cf6fffffffffcfdfffff7fffff3fffcfdfffff9fffffffffcfeg10/bfffffb5f",
  "ffdb1fefffeeg16/3fdff77fffff66fffbfbfff7ffffffefdfffddg16/e4ffffbfffff1ffff72fcfffffdf",
  "ffdfffffffcffffcffffffdff7f5ffffffbff3ffcff98feg20/dbffffdffffffdfffffdg10/ddfbffbffff",
  "ffbf8fffffcfffffffffbfffffbg37/bff9dg13/bfa3ag17/7fffff7fffef7ffff7ffffebaf9f9fbfbfbbf",
  "fbff1af9fffefff9fbfffff2ffff53fff8fbfdg11/dfcfefffffffdff5ffbff17g299/8f3fe7ag11/3ffff",
  "dbffff77f3ffd1g13/bfddbfffdfff3ff53fffcfffffff9g10/defffffff7fffdfffffffefffcg10/55f7f",
  "d55fffdfffffefbg19/bffbfbg18/bfeffag12/bfebfebfbffbffffffffeffeffffafffefbfffbfbg11/ef",
  "ffffffbffbfbg15/b9f6ff7g14/9ff9bg11/9fffffffbffbbfffff9fcg11/9fffdfdg14/dffefff9f5g29/",
  "7ff5dffff7g38/bg89/bg11/bg13/bfbg17/bg11/3bg10/bbffbfbg11/7fffbffbffbfffffbf7bffffbfff",
  "ffbg27/bf7bffbf7g295/"]

/-- Packed bitset 22 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask22 : Nat := sunMask% [
  "ffffdg24/7g41/dffffd5ffffd7g15/dg36/ddg154/df6g29/7fff7fffffdfffffffdg11/efffff5ffffdg",
  "60/5fff7ffffffefff7g23/777g14/eg15/eff77feffffeefffffffff7g52/7g154/eg14/7g14/effeg24/",
  "efef7fffffd5fffffdg12/eg10/dg10/dcg22/5g192/dffffffdg10/dg21/dg19/dffffffdffffdg58/7g3",
  "7/dfdg11/dg15/dg11/dg25/df7fffffff6ff7g17/7fffffffeg12/effffeg17/effffffeffffffff7f7g6",
  "2/e7g35/7g16/dg13/dfffdfdfffc7dg13/7g31/d75g13/eg89/eg239/eg11/eg11/eg23/eg195/df7g33/",
  "7g31/dfffff5fdfffffffdffffdffffffff5g13/dfdg21/df5ffffdg44/efeg21/dfcg12/dg50/dfddffff",
  "ffdg23/7g17/dg23/7g11/dg17/dg41/5ffffffeg29/7g18/dg22/6g18/cfffffdg11/cffffeg28/dfeg39",
  "/dg10/ddg13/cfffffcg56/dg62/dfdg15/dg20/dg20/dfdg18/dg305/7g23/77fffff7g15/dfffffdffff",
  "ff77fffdfffffffdg35/dg15/d55fffdg53/effeg14/effeg14/effeg58/dg53/dg13/dfffdfdg14/dffef",
  "ffdf5g38/7g216/7g17/7g343/"]

/-- Packed bitset 23 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask23 : Nat := sunMask% [
  "ffdg24/9f3g17/dg29/5fffff5g15/dfbg26/99fdfffbf9g154/dfffffag13/dfffffffffedg10/dfffffb",
  "b9fffbfffffffefffff9ffffdg36/efffcdg10/dbffffffdfff9g10/3g47/bfbbffbffbff3ffffffff3g49",
  "/b7f3fffffffff3g150/ceffefeg12/7g12/3ffffbg24/6fef7dbffff17g25/bfb9ffffffefffeg15/bfff",
  "ffff1g180/dg11/dffffffdffdfffffffdg11/bfffffffffdg19/9g11/dg11/bg39/3f3fffd77fffbbbfff",
  "ffffffbfbfffff9fffbfffff3bffffff9fffffffff9bdg29/dfffffffff9f9fffffffff7g10/e7g14/bff3",
  "fbfffff6g12/afebfag12/afebfeffefffafffffffe3f7g39/bff3ff3fbffffffffdfdfffe7ag16/bfbfff",
  "ff4fffffffff7fdg14/dfffffffff7fffff7f9ff5ffe3a6g11/b7fbff9g20/9ff97fd75fffffffefffefff",
  "bbag13/bffbfbffffeg17/efbfffbbfffffffffbfffffffbfffffffffbafffffffefffbbg16/efffffffbf",
  "fbg166/bg15/9g10/efffffbffffffbffffebfffffbfffff3fffff9ffff9g23/e5fbffdffffffffeffefff",
  "fff5ffffdffbff97g151/dffffffbg17/9ffffffff7g19/bfbg13/5fffff5fdfffffff9g13/5fffbffffff",
  "fffdfdfffffffffb95fffffffffdb1fefddfdg41/defeg21/dfdg12/dg31/dffffffdfddfdffffffdfddff",
  "ffffeg22/bg18/dffffbg36/7g11/dfffffbg11/eg10/bffffffdfffff1fefffeeg18/dff7ffffff66fffb",
  "fbfff7ffffffefdfffdg67/dffff5fffffffff3fffffdcg22/dfffffdg12/dg10/ddfbffbffffffbfbg59/",
  "bffddg58/bafffbfbfbffbffffffef9fffffffdfffffffag11/bfdg13/dfefffffffdffdffbff9g300/cff",
  "ff7g17/dfffff77f3fff7g13/bfdg17/cg39/efffcg10/5ff7fdf5fffdg27/bffbfbg18/bfeffag12/bfeb",
  "ffbffffbffffffffeffeg10/bg17/efffffffbffbg18/dffff7g14/bg15/bfffffffbffbffffffdfeg11/9",
  "fffffdg17/efff9f5g29/7ff7fffff7g38/bg89/bg25/bfbg29/7g11/bfffbfbg11/7fffffffffbfffffff",
  "7g11/bg27/bf7fffbg297/"]

/-- Packed bitset 24 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask24 : Nat := sunMask% [
  "ffdfdbg23/3ffffffffefddfffffdffffffffbffbffbfffffff7fffffd4fffff5g208/dg29/effffffdfff",
  "fdffffffb9fffdg13/dffffdg40/eg19/dfffdffffbff6ff3g17/bg22/effffffbfbafbbffaff3ffeffffe",
  "ag25/bffbg33/3g152/3g15/7g13/3ffffafffff7g18/7fff7fbfbff17g22/bffbff9g10/cg23/dg148/df",
  "9g41/dffffffdffdg19/bfffffffffdg19/9g11/dg26/dg21/bff3ffffff7g13/bfffffffbfffbfbbfffff",
  "3ffdfdg11/dfffffff7fffffffdg37/d7fffffbff6fe7g14/bff3fbfffff6g12/afeffag20/effaaffffff",
  "fe7f7g45/bfbffffffffdfdfffe7g12/7ffffbfbffffeg10/7fdg14/9fffffffff7fffcfff9ffdffc7c6g1",
  "1/b7fbff9g24/7fd75g10/bffefbbg14/bffbfbg22/efbg22/bg10/efffffefeffffbg16/eg175/bg34/bf",
  "ffffdffffffbfffffafffffbffffd8fffebg10/efffffefeffffbffbffdg26/bff9g156/3ffbg17/bg12/7",
  "g15/bg15/3fffff7g15/7fffffff7g38/bffffddg44/eg19/dfffdfdg12/dg59/bcg22/bg18/dffffbg42/",
  "7fffffdg17/eg17/5fffffdffffffeg29/6fffbfbg12/dg22/4g18/efffffdg38/bffffffcfeg33/dfffff",
  "dg10/ddfbffbffffffffafffffeg56/dg16/b7g24/7g10/7fffffbffffffffbfbbffbff1ef9fffefff9fff",
  "ffff6g27/dfeg481/bffbg20/bfeffag12/bfebffbffffbffffffffefffffffefffffffffbg13/eg28/bg2",
  "0/bg23/bffbffffffffeg11/9fffffdg17/efffff5g29/7ff5fffff7g38/bg115/bg61/7g63/bg297/"]

/-- Packed bitset 25 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask25 : Nat := sunMask% [
  "g27/df7g17/dffffffffddfdffdffffffffdfffff5fffff7g14/ddg37/dg154/dg18/7dg10/dffff7fffff",
  "dfffffffdg11/efffff7ffff5g40/ddg10/77ffffff5fff5g10/7g59/77fffffff7fffffffff7g40/7f7ff",
  "fffffff7g150/dfffeg56/defeffffffffdg28/ddffffffeg27/dg180/dg11/dffffffdffffdfffffdg21/",
  "dg19/dg11/dg52/77fffdg25/dfffffffff7ffffdff5ffffffffddg31/dg20/d7g11/7g25/eg30/effffef",
  "fffffeg10/7g45/7g16/e7g25/cg11/dg24/7fffff7fdff5ffc756ffffffffdfff7fffddg26/d75dffffff",
  "eg95/eg226/eg30/7g59/7g11/7g153/dg22/dffffffff7g35/7fffff5fdfffffffdg13/5g13/dfdg11/7f",
  "fffdffffdf5feffdg44/efeg23/cg12/dg60/dg23/7g41/7g17/7g11/dg35/dg12/eg18/dg29/dg47/dg11",
  "/effffeg24/efffdg22/dfffffdg12/dg25/efffffcg56/ddg57/efffffdg41/cg17/eg18/dg305/7g26/7",
  "fff7g33/eg60/77g75/eg17/effeffffffffeg49/dg53/dg19/dg17/efffdfdg255/7g17/7g41/7g301/"]

/-- Packed bitset 26 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask26 : Nat := sunMask% [
  "ffffffff8f89ffffff1f1f098f89890f090f1f19194f490f0fa9012f0901ffbbbb4f4ffd0ffb81ffffff1f",
  "3dd9ffff331f0d0f0f0fffaffb2f8ff98f4f4dcd0f49836f6f6f0f8901ffffffff4dffffffff4f4fff4f45",
  "ff4f4fff5f55ff4f45ff4fefffff7fff7f55ff4f45ff4ff7ffffffff4f55fffff7ff5f65ff6f45ffcf45ff",
  "efcfff4f5dff6f67ff6f6fff5f45g10/abaaffffffff8f04ff8908ff890fffdf19ff890fffa920ffc905ff",
  "9f53ffddf4ffff44ffffffff99c8fffbf2ffcd0fff8df0ffcd4fff8988ffefeefff933ffab26ffc901ffff",
  "ffff1d19ffffff3f5f113fb59dbf9d9f3f15197f151fffffff3f3d15fff5337f55f53ff711ffffff3f37fb",
  "ffffff3f373fff55fdff575fff9d997f55ffff55137fbff33f1513ffffffff3ff9ffffff0ffff10f2ff90f",
  "2fff1f3ff95f3fff1ffff1ffffff3f3ff36f6ff7g14/bfffaffff31f2fff0f2ff18f2fffdfbff9g12/6fff",
  "f30f2ff3ffffffff090dffffffff0f01ff0109ff410fff333bff010fffe545ff1d01ff9dfbff77fffff303",
  "fffffffff149fff32fff8d8fff05f1ff654fff8f8fff45cdff4123ffabfbff05f5g153/9f8ffffff4ffff0",
  "0ff1f8ffffff5ff5fd4ff1ff0ff1f03ff9f9fff1fbcffdfc0ffff1ffffff0ff7f8aff3f2fff5ff8ff5f0df",
  "f5ff8ff9f84ff7fc9ff9fa6ffbf2fff1f1g296/abfaffffff0f0f000f0108ffffff1f33194f2f0f0fb1106",
  "f6f6f3f11134f45f44ff320g18/1f052f0f05f08f898f8ff989ff45ce0f41026f2f330f0181ffffffffabf",
  "effffffff2f223f232a3f333f3ff33fff232f2fb322af2b23ffffff7f77f73ff322ffffff2f33faaff362f",
  "f272f2f27f2af232fffbfaaefffee2f63226f2b22g14/a98cffffffafaffe8fad8f8fa9ffffffffdfb99f8",
  "ff98cffffffbfb99fcffdfccfffccffffff8fb9ccffffff9faf8f8fedfc8fab8fafabaeefedcc8fe98eeff",
  "feeg14/4dfcg12/6f67fe4fc5ff5f75fdg12/6f4df57ff5f74f67f44ff7f4ffffff4f55fceff7f65f45ff6",
  "fe7f6df45g10/45fc4f55f76f6ff64f47f5ffffffff5f4effffffefffce6f754f6f5f4f7f555f7f555f6ff",
  "5466f5d4f7f55576f55f6efff47ffffff6f554eeff7667f555f6ff5f6ef554fffffff6f55ce6f5546fffff",
  "e7f5547ffffffff09f8ffffff4f4f440f09fafffd1f5f991f4f49ff4fe9202f2b27ffffff4f4df40ffb00f",
  "fffff2ff948efffe63f2f2f1f0df28f890f9fbd995f4dcc8f59fa6f2b220f1901ffffffff0b09ffffff0f0",
  "f01ff4f4f0f010f1f11195f151fffffff2f2b273f1f13cfcdfd1ff715ffffff0f9559aff3231f050ffffff",
  "f9f131f9f9b99ff47cd0f4503ef2ba31f1511ffffffff09f9ffffff0f8ff18f41f90f01ffffffff4f4fff0",
  "fa1f12f09f13f15f3ffffff2ff3f1ffffff0f11f9aff3f3ff85ffcfcffd8f01ffffffff4f4fff2f6bf37ff",
  "bf30f05f9g153/bfcffffff0f4f800f43891f4f8f1f53bfffffff0fe380ff4b813f53934f47f40fff80fff",
  "fff0ff3cfeff7ef1f4f8f0f47f0ff4f8f8fcb884f47fc5f73936f6be20f43f1g18/0f0f043f232a0f090f1",
  "f131d4f010f0fa100ffffff3f11134f45f41ff331ffffff0f1148affbab1f050f2f05f08f898f9fbd99cff",
  "5cc0f4102ff2b220f012fffffffff4939ffffff2f6f2fff41890f410f1fd1195f410f0fef212f4d113f511",
  "3ffffff2ff323ffffff0f5149aff3233f450fffffff8f410f8fcd8dffffffafebab7f6f6f0f43f1g18/4f4",
  "fc4cfcdcc0ff1cfffffd94f09cf0fa1c2ffffff3f31d34ff5fc3fffd1ffffff0f11c8aff3e21f05cf4f45f",
  "f9f11df8f89c84ff7cc0f41c2g30/2f0f000f01082f010fffffffcf8b8f0ff1002f29013f15174f45ff0ff",
  "38fffffff2f1168aff3261f050f0f05f28f810f8f89884f47dc1f51136f2b320f0101ffffffff0908fffff",
  "f5f4ff43f4d881f090fffffff5f090fffa9003f0d01ffffff5f4df41ffb00ffffff1f3958bffbe21f0d0ff",
  "f0df09f0f0f9f89885fcdcc1f4b0f7f6f661f490g10/d4eg12/4ffd086fff0f5ff91g19/7ff993cffff44f",
  "fb04ffffffcffdc8effbafdffd8f4ffdf5cffd8fcff988g12/7ffff6fff901ffffffff2908ffffffffaf8f",
  "ff6d4eff6ffffff919ffffffffaf01ff2f4dff3993fffffffffb04ffffffff3b4cfffbaaff2d0ffffdf0ff",
  "298fffa988ff6fccff6b22ff2f22ff7df5ffffffff8d88ffffffff1f0fff272fff050fff3519g14/0d01ff",
  "bfbbffcdfffff708ffffffff1f4fffffa2ff458ffffdf0ff052fff9df9ff45fcffffffff2f22g14/0f0fff",
  "ffff0fff2f0f0f0f8f0f0f1f1f1f4fff0f0fff0f2f0f0fffffff6f4fff0fff2fffffff0f1f4fffff2f1f0f",
  "0f0f0fffcf4f4fafafaf4f5fdg13/1f0f8g10/df8ffffffff0fff0f01082f310f1f31994f011f0fa1002f0",
  "b01fff7774f65f40ff30fffffff0f1f48aff3223f676fffffffcf45cf8f89884f45cc0f5102ff2b224f455",
  "5"]

/-- Packed bitset 27 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask27 : Nat := sunMask% [
  "ffffffff8f89ffffff0f0f018f89890f090f1f19194f090f0fa9012f0901bfbbbb4f4df50ffb01ffffff1f",
  "1959bffb331f0d0f0f0fffaffb2f8ff98f4f4dcd0f49036f6f6f0f0901ffffffff4dffffffff4f4fff4f45",
  "ff4f4fff5f55ff4f45ff4fefffff6fff7f55ff4f45ff4ff7ffffffff4f55fffff7ff5f45ff4f45ffcf45ff",
  "cfcfff4f45ff6f67ff6f6fff4f45g10/abaaffffffff8f00ff8908ff890fff9f19ff890fffa900ff8901ff",
  "9f13ffcdf4ffff44ffffffff99c8fffbf2ff8d0fff8df0ffcd4fff8988ffefeefff913ffab22ff8901ffff",
  "ffff1d19ffffff3f1f113f1519bf9d9f3f15197f151fffffff3f1d11fff5137f55f53ff711ffffff3f37fb",
  "ffffff3f373fff55f5ff555fff9d997f55fdff55137f3ff33f1511ffffffff2ff9ffffff0ffff10f2ff90f",
  "2fff1f3ff95f3fff1ffff1ffffff3f3ff36f6ff7g14/3fffaffff31f2fff0f2ff18f2fff9fbff9g12/6fff",
  "f30f2ff1ffffffff0909ffffffff0f01ff0109ff010fff333bff010fffe545ff0901ff99fbff67fffff301",
  "fffffffff149fff32fff8d8fff05f1ff454fff8f8fff45cdff4103ffabfbff01f1g153/9f8ffffff0ffff0",
  "0ff1f8ffffff5ff5fd4ff1ff0ff1f02ff9f1fff1f3cffdfc0ffff0ffffff0ff1f8aff3f2fff5ff0ff5f0cf",
  "f5ff8ff9f84ff5fc8ff9fa6ffbf2fff1f1g296/2bfaffffff0f0f000f0108ffffff1f11194f0f0f0fa1006",
  "f6f673f11134f45f40ff300g18/1f050f0f05f08f898f8ff989ff45cc0f41026f2b230f0101ffffffff2bf",
  "affffffff2f222f232a3f333f3ff33fff232f2fa3222f2b23ffffff7f77f72ff322ffffff2f33faaff322f",
  "f272f2f27f2af232fffabaaefefee2f63226f2b22g14/a98cffffffafaffe8fa98f8fa9ffffffffdfb99f8",
  "ff98cffffffbfb99fcffdfccfffccffffff8fb9ccffffff9faf8f8fadfc8fa98fafabaecfedcc8fe98eeff",
  "feeg14/4dfcg12/6f67fe4f45ff5f55fdg12/6f4df57ff5f74f45f44ff7f4ffffff4f55fceff7f65f45ff6",
  "f67f6cf45g10/45fc4f45f76f6ff64f45f5ffffffff5d4effffffefdfce6f554e6f5f4f7f555f6f554f6ff",
  "5466f5d4f7f55576f55f66fff47ffffff6f554eeff7667f555f6ff5f6ef554fffffff6f55ce6f5546fffff",
  "e6f5547ffffffff09f8ffffff4f4f440f09f8fff91f1f191f4f09ff0fa9002f2b23ffffff4f4df40ffb00f",
  "fffff0ff948efff663f2f2f0f0df08f090f9f99994f4dcc0f49f26f2b220f0901ffffffff0909ffffff0f0",
  "f01ff4f4f0f010f1f11195f111fffffff2f2b233f1f13cfcdfd1ff311ffffff0f1149aff3231f050ffffff",
  "f9f111f9f9999ff45cd0f41036f2b231f1111ffffffff09f9ffffff0f0ff10f01f90f01ffffffff4f4fff0",
  "fa1f12f09f13f11f3ffffff0ff3f1ffffff0f11f9aff3f3ff05ffcfcffd8f01ffffffff4f4ffd2f63f37ff",
  "bf30f01f1g153/bf8ffffff0f4f800f43880f4f8f1f539fffffff0fe380ff4b813f53934f47f40fff80fff",
  "fff0ff3cfeff7ef1f478f0f47f0ff4f8f8fcb884f47fc1f53936f6ba20f43f1g18/0f0f002f232a0f010f1",
  "f11194f010f0fa100ffffff3f11134f45f41ff311ffffff0f1148affbab1f050f0f05f08f898f9f99994ff",
  "5cc0f4102ff2b220f010fffffffff4909ffffff2f6f2fff41090f410f1f51194f410f0fef012f49013f511",
  "3ffffff2ff323ffffff0f5149aff3231f450fffffff8f410f8fc989ffffffafebab6f6f6f0f41f1g18/4f4",
  "fc4cfcdcc0ff1cfffffd94f01cf0fa1c0ffffff3f11d34ff5f41fffd1ffffff0f11c8aff3e21f05cf4f45f",
  "f9f11df8f89c84ff5cc0f41c2g30/0f0f000f01080f010fffffffcf898f0ff1002f09013f11134f45ff0ff",
  "30fffffff0f1148aff3221f050f0f05f08f010f8f89884f45cc1f51136f2b220f0101ffffffff0908fffff",
  "f5f4ff41f09081f090fffffff5f090fffa9003f0901ffffff5f4df41ffb00ffffff1f1948bffb221f0d0ff",
  "f0df09f0f0f9f89885f4dcc1f490f7f6f661f090g10/d4cg12/4ff9084fff0f5ff91g19/7ff9134ffff44f",
  "fb00ffffffcff9c8effbafdffd8f4ffdf5cff98fcff988g12/6ffff6fff901ffffffff2908ffffffffaf8f",
  "ff6d4cff6ffffff919ffffffffaf00ff2f01ff3913fffffffffb00ffffffff3948fffbaaff2d0ffffdf0ff",
  "290fffa988ff6fccff6b22ff2b22ff6df5ffffffff8d88ffffffff0f0fff272fff050fff1519g14/0d01ff",
  "bfbbffcdfffff700ffffffff1f4ffff722ff050ffff5f0ff050fff9df9ff45fcffffffff2f22g14/0f0fff",
  "ffff0fff0f0f0f0f0f0f0f1f1f1f4fff0f0fff0f2f0f0fffffff4f4fff0fff0fffffff0f1f4fffff2f1f0f",
  "0f0f0fffcf4f4fafafaf4f4fcg13/0f0f0g10/9f8ffffffff0fff0f01080f010f1f11194f010f0fa1002f0",
  "9017ff7774f45f40ff30fffffff0f1f48aff3223f272fffffffcf454f8f89884f45cc0f4102ff2b224f454",
  "5"]

/-- Packed bitset 28 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask28 : Nat := sunMask% [
  "g11/9ffffff9ffffd9f99d9cf894fdfd959cffb6fdfb951bf89c9ffffffcf4fff9ffff3ffffffff3ddffff",
  "fff9ffddfaf2fffbffb7fffffffcf4ffd8fdfcfef6f6fcfcff1g18/cfffffdfffffefffffdg11/cg17/cff",
  "fffcg23/dfffffefffffdfffffefffffeg11/eg19/afebg10/dcffffddff9fcffffff9ffffcfffbffbffef",
  "cdffdfdfffdffefffffeg26/ag11/cfcfffefeffffffbffafefffcff9ffffffff1dfdffffffbffff5bfb5f",
  "dff9dffff77g17/dfdfffdffff75fdbffff7ffffffff37ffffffffbfffffff77ffff57g10/55ffffdff7ff",
  "bff7ff9ff7g152/094dg10/7bff1159ffc94fff7b7bfff36fffe54dff9fd9fffdffff77fffffffbg21/ddf",
  "ff2ffbff755fffcfcfffffffffdfebffabffff45fdg153/9fbffffffcffff29ff1f9ffffffdff5fdffffff",
  "dff1f1bff9f9fff1ffdffdfd9ffff3fffffffff7fbg12/affff2dff7ffeffdfccff7fcfffffbg318/effff",
  "6fff37fffffffbfff7befff6fefff72ffffefbff3ffeff7f6eg23/bfffffaff7ffbffbg11/7eeafff6beff",
  "f77aff3f3ffffffffabg14/bffbfbffbbfffff3g11/3fbbffffbffffffff7fffbffffbffffffff33fbg12/",
  "ef67ffbg11/efffffbfeffbefbbfbg14/efcdffffffafffffdfbfdfcfafffffffffdfffdfffffcdffffffb",
  "g11/cg16/dffffff9fffffefefffffbfdfefefeffffffdffefcfefffeg18/dg18/dg28/dffffffcffff4cf",
  "fff7g11/cg12/effff6dg16/cffffffeg19/7f6g15/777fefff6fff777fffff7feff76effffeffff77feff",
  "7f6fffff7fffffffff76eg15/7f6ff7f7fffffffefffeefffff7g20/2bfbffffffefffffff7bfbg10/7fff",
  "ffffefef63ffffefffffffef6ff7g15/b7bffffffbfffffbg19/6fefffffffef2b63ff3b63ffffffff5f4g",
  "15/5f5fffffffff5dfddfff5g19/cfddffdffff7fffffffffd5fffffffdfffdfffffffdf5f5fffdfddff5f",
  "cdcfdf47ff7fe7df5d55g18/9fffff9fdbffdfa1g14/dfa1ffbf89ffff55ffffffffbffff7ffffffff37fd",
  "fffffffffdffffefff9f51g14/bfeff7fffbf79f05fdg153/bfdffffff8fffd49f5bdddfffcfff7fffffff",
  "ffcfebc4ffcbcdbf5bdfcf4ff4g16/dfffffff9fffdfef6ff6ff7fffefefcfcf4ffcdfffd7ff6bf69f4ffd",
  "g18/8ffffcbfbbfbdfb9ff9fdffdcffbffcfb9e8ffffffbffbffcfffff9ffffbg21/dffaffffa9f99fffff",
  "ffdcffdec8fffefffbbeacf99g10/49f9g18/cfe15fffd359dff35fffeff1bfefffbff15fffffffeffff7f",
  "ffffffff5d9ffffffbffddfffffffff795feffdddffffffafeffbff6f7f8f43f9g22/d4ffddddfff1fffff",
  "fd9ffffcfffb1c2ffffffff75fffff5feg14/7fc8fffffffffddfffffffff11dfffddcffff7ccffdfd3g30",
  "/efff7fdf7ddg19/cff5fffffddffff55fcfedffcg13/776g10/dffefe7ffdff55feffddfff67ffffff7fe",
  "f6f7fcf6dg10/1d49g14/5ddfdfa9g16/a9f0ff8dd9ffffffdfcfffbffff2ffffffffb9dfffffffdffddff",
  "f2ff29f1f5fffedfcffffff9fcf4fffff66fffd6g10/d4g18/9efff4fffff5g22/ddfcffffecffffeg18/d",
  "fffdfffffffdffddfeffdceg17/efff949ffffffffa9c9g10/dfffffffffefffffff7fffffffffaf41ffef",
  "cdff79dg12/7ffffffff3b4cg20/39dfffffffff6fccffef63ff2f62ff7df5ffffffff8df9g14/377fffc5",
  "4fff7559g14/8ddbffffffffcdfffffffaffffffff3f4g10/ddffffffaff957fffddffff45g10/2f6ag294",
  "/"]

/-- Packed bitset 29 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask29 : Nat := sunMask% [
  "g18/bfffff9ff9f9ffabffdfd9d9ffffefffffffbf89g10/5fff9ffff3ffffffff3ddfffffffdffddfff2f",
  "ffbffbg10/cfffdfdfdfffff6g37/eg41/eg29/eg11/eg17/eg19/afeg18/dg11/9ffffffffbffbffefcg1",
  "8/eg26/eg11/cfcg12/bffafefffdg11/3dffffffffbffffffffdfdffbfffff77g28/75g17/7g16/7fffff",
  "57g16/dff7g166/6g11/7bfffbfbffff7fff7bfbffff6fffefffffbffbffffffff7ffffffffbg26/affbff",
  "7fffffefeg15/abg161/dg13/39ff1ffffffffdff5fdffffffdff5f5bff9fffffbfffffdfdbffff3ffffff",
  "fff7g14/affff2dff7ffeffdfceg10/bg327/bg13/befff6ffffff7ffffefbffbffffffffeg29/ag21/eff",
  "fffffefff7g15/abg14/bffbfbffbbfffff7g11/7fffffffbffffffff7fffbffffbfffffffff3g20/bg11/",
  "eg10/befbbfbg30/dfffffcg11/dg10/dffffffbg11/cg16/dffffffdfffffefeg69/dg40/dcffff7g11/c",
  "g12/effffeg24/eg163/abg17/bfbg10/7fffffffffeff3g14/7ff7g15/b7bg32/efefffffffff2b63fffb",
  "g10/7g33/dg25/dfffdffff7fffffffffdffffffffdg11/df5g11/dfffdfdff7ffffffdffdg29/bffdff3g",
  "14/dff1ffbfc9ffffdfffffffffbffff7g21/dffffefff9fd3g19/7fffbf7bg158/bg17/bg24/dffffbcff",
  "ffbg24/dg29/cg16/bg26/bg17/9fdffdffffffcfbbf8g18/9g26/dffaffffa9f9bfffffffdeffdffdg10/",
  "afffbg10/6bg20/cfeb7ffff37bdfff5fffffffbfefffbffbffffffffeffff7fffffffff5f9fffffffffdd",
  "fffffffff7bfffffdddg11/bff6f7f9fdbg25/7fffffffff3g16/b1f6g15/7g41/3g54/7fdffdg20/cff7f",
  "ffffdg14/cg29/efffffdff7dfeffddg11/7fef7f7fdffdg10/3g23/abg16/abf2g18/bffff3ffffffffbg",
  "17/2ff2bg10/eg17/6g15/dg20/eg41/cg23/dg44/dg10/a9g40/efffffeg29/bbg22/bbg10/eg18/dg10/",
  "bdg17/7g10/7559g14/9ddfffffffffddfffffffbffffffff3g13/dffffffbff97ffffddg16/bf7g295/"]

/-- Packed bitset 30 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask30 : Nat := sunMask% [
  "g18/9ffffffffdfdff9bdfdfd9d9ffffffdffdddbf89ffffffffdfdg17/bdffffffff9ffddfffffffbg13/",
  "cffd8fdfdfffffffefcff9g167/efffffdg11/dg14/effdffdg14/eg26/eg17/eg11/efffffcffdg18/bg1",
  "3/dg24/dg11/dffbg13/bfffffffffbg13/dg17/dg11/dg170/bg17/bffffffffeffffffffbg17/bg26/eg",
  "26/bffbfffffeg156/bfbffffffcg32/bf9fffbf9fffbffffffff9ffffbg11/bg17/adg16/cfffffbg453/",
  "bg22/bbfffffbg11/bg20/bffffbffffffffbbfbg18/bg22/befbbfbg16/ddffffffag27/dffffffdfffff",
  "fbg11/eg16/dg12/efefffffbfdg12/dffffdfeg83/dg16/cg18/dg16/eg107/eg35/eg172/dg35/dg21/d",
  "dg17/dg12/dg11/dfffffffffdfddffdfdg10/dfdg18/9g29/dfedffbfd9ffffddg35/dffffefffdfdg15/",
  "bfefffffffffbfcdfdg155/dffffffdffffeg32/effdffffffffdffdg24/dg25/dfffdfffffffeffeg159/",
  "df9g22/dfffdfd9ffffdffffffbg10/dg34/ddg66/efffffffffbfffffffdfffffffffdfefffffffffdfff",
  "ffdg19/cfffffffffdg25/cg36/eg32/dffffffdffffddfffffffdg26/dffefefffdfffdfffffffffeg11/",
  "efffffeg12/dfdg41/cfffddg18/efffffffffdg11/ddffffffedfffdg13/dfffdffffffefffdg31/dg33/",
  "dffdfffffcffffeg18/dg11/dg28/efff9f9fffffffffbd9g10/dg27/aff9ffefddfff9dg21/bbg22/bfdg",
  "12/cffefffffaffafffdfdfffffffffdf9g20/efdffffddg15/8ddbffffffffddfffffffeg21/ddffffffa",
  "ff9g12/dg10/affag294/"]

/-- Packed bitset 31 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask31 : Nat := sunMask% [
  "g18/bfffffbffff9ff9fdfdfdfd9ffff6fdfbf59bf8fffffffffdfdfffdg13/3fdfffffff9fffdfffffffb",
  "fff7fffffffff4fffdfdfdfffffffffdg176/dg11/dg14/eg47/eg35/dg21/bffff7ffffffff9fffff7g57",
  "/bg13/5g17/dff7g178/7bfffffdffcf5fff7f7bffff6fffef5dffffdbffffffff7ffffffffbg22/dfffef",
  "ffff7f7g15/dg170/bg11/bbffff9ffffffdffffdg11/1bg11/dffffdg30/affff2dg11/eg351/7fffff7f",
  "ffff77g76/7g37/bffffbffbg26/bffffffff7fffbg16/bg12/ef6fffbg22/bg30/bg13/eg20/dffffffbg",
  "11/eg16/dffffffbfffffefeg105/dffffdcg16/cg12/eg79/7f7fffff7feffffeg17/7g16/6eg17/6ffff",
  "7fffffffeg10/7g194/5ffddg23/dfdfffdg23/dg11/df5g11/5fffdfdff7g36/bfffffffbg21/bf9fffff",
  "5fffffffffbg35/dg22/7ffffffbg187/7g17/efffffdfffff5g53/5g57/dfdg14/dg12/dfffffdg35/dfd",
  "g15/dg28/bg22/5fffff7bffff5ffffff9g46/dfffffffff7f7g18/bffffffffdg26/7g16/d9ffffeg15/7",
  "g23/7fd9g20/3g13/dg41/7g25/cfffffffffdfffff5fffffffcg29/efffffdg13/7fffffff7g66/4g23/e",
  "g18/dfffffff7ff6df5g15/dfdg44/dg36/dfffffcffffeg18/dg79/eg17/eff1ffeg65/effffffff7g23/",
  "bg20/df5fff7f59g14/9fdfffffffffdg17/7g13/dfffffffff9f7g319/"]

/-- Packed bitset 32 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask32 : Nat := sunMask% [
  "g11/bg20/eb6fffff7bffff6fffffffbfabg10/efffbffff3ffffffff3fffffffffbfffffff3fffbffbg10",
  "/efffbfffefffff7g73/efffffeg29/eg29/eg19/effbg29/bffffffffbfffffeg47/bg11/eg14/bffag17",
  "/bg30/7g28/77ffbffff7ffffffffb7ffffffffbfffffff77ffff77g19/7ffbg175/7bffffffffef6fffff",
  "fbffff6fffef7ffffffbg17/bg26/3ffbff7g19/ebffafffff7g156/bfbg39/bffbffbfbfffbffffffffbf",
  "fffbg29/ag12/effffefffffbg323/7g17/bffff7fffff7fffffffbff3g32/bfffffbg23/bffffbfffff7f",
  "ff7g10/abg23/bfffff7g11/3fffffffbffffffff7fffbffffbffffffff3bg20/bg11/efffffbffffbg20/",
  "efeg49/bg11/eg29/efffffffbg19/efefffeg84/7g11/eg88/6ffff7ffffffffeff77g10/77feffff6fff",
  "ff7fffffffff7feg17/7g12/efffeeg239/7g53/7fffff7g39/3g17/3ffbffbffff77g13/7ffffffff77g2",
  "2/77g14/bffff7fffbf7bg158/bg47/bffbffbg32/bg38/bfebg71/eg35/effffeg12/effffeeg10/eg14/",
  "effbg20/ef7ffff77bffff7g13/bfff7fffffffeg14/7g22/7fffeg11/afeffbffef7g30/7fffffffff3g1",
  "7/7g10/77fffff7g16/7ffeg20/73g13/eg40/7g25/eff7g34/77g14/eg11/efffffffefffffff7fff6f7f",
  "ff7g35/eg17/eg17/effffffff7g29/eg11/eg10/6ffffff6ffff7g35/eg31/effffeeffffeg40/eg18/ef",
  "ffbg10/ebeg39/efffffefeg27/3g23/3bg16/ef6fffffffff7g11/bffbg21/77ffff77g15/bg20/bfffff",
  "fff3g23/b7g22/bg297/"]

/-- Packed bitset 33 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask33 : Nat := sunMask% [
  "g23/defcdfdffcg11/ddffefeffdefedfdffffffefcffdg15/dfdg32/cffdefefffefefffefeffdg167/cf",
  "ffdfcffffffffdfffffeg11/effdffdffffffdfcfffffeg44/effffffdffffeffeffedfdg11/bffffffbff",
  "ffffffdg10/bffbg14/bg11/ddffbffffbffffffffbffbg32/ddffffddffffffffbffdfbg23/9ffefffffb",
  "fffffbffdg11/9ffffffffbg23/bg53/eg26/bg10/bfffbfbbg16/bbffbg14/bg11/bg40/bbffbffbg734/",
  "ebg13/affefffffbbbffffbbfffefffeffffeg18/bfffbbffffffefbbfag12/bffffbg21/bbaefbbfag24/",
  "afffffffefffffeg15/afffbdffffffbfbfffffffffeg16/dg12/bfffffffffbg12/dffffffeg40/efffff",
  "ffffdfdg35/efffffffffdfcg33/dfcg17/dg48/efffffeg16/eeg11/effffeg47/eg158/ebg13/bffffff",
  "ffafbfffdffdffddg10/efffffbfffffcdg17/df9fffbg18/bfffffffffcfffffcfbbffafbbfffdb9fffff",
  "fffebffffffffbfffffffedg16/efffffeffdbff9ffbffdg23/bf9g36/bffbfbfffbfffffdf9g155/dffff",
  "ffefffffefcfffffcg23/cg11/cffceffffeffffffeg37/dg174/df9g14/ddfdffffffffddb9ffddffffff",
  "f9fffffffffdg22/ddfdffffbg17/bg54/defddfdfffbffffffffefffffeg13/b9ffeffdfdg12/ef99f9g1",
  "8/bg53/effffcefedfcg24/efedfffffdg20/effffeg44/effeffeffdg29/eg23/cg18/bffffeg48/bg10/",
  "eg158/eg17/edfeg20/effdffeffdfffdg64/effeffeffefffdfdffffffffedg16/efffffefbffffdbg16/",
  "dg64/edg10/afbg25/afffffeg13/dg17/9fbfffffffefdfffefffbfffffffef9fffffffbg43/bfffbg27/",
  "effefffbfffffbbbefefffaffffaafebfbffffffffeffeg12/effffbfffbbg30/eaffbbfffebfaffffff"]

/-- Packed bitset 34 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask34 : Nat := sunMask% [
  "g23/dffffffffdg11/dfffefefffffeffdffffffffdg18/dfdg32/cffdeg11/efeffdg167/cfffdfcfffff",
  "fffdfffffeg11/effdffdffffffdfffffffeg44/eg11/effeffedfdg18/bffffffffdg40/ddffbg13/bg35",
  "/ddffffdg38/9ffefffffbg29/bg77/eg26/bg10/bfffffbbg16/bbffbg14/bg11/bg41/bffbg738/bg16/",
  "efffffbbfffffbffffeffffffffeg18/bffffbffffffffbbfag41/aefbbfag24/afffffffeg21/effffdff",
  "ffffbfbfffffffffeg16/dg12/bfffffffffbg12/dffffffeg40/efffffffffdfdg45/dfcg35/eg107/eg2",
  "30/bg11/dg11/efffffbfffffddg17/dfbfffbg28/cfffffcfffffaffbfffdf9g18/bfffffffeg17/effff",
  "feffdfffffffffdg25/bg36/bffffbfffffffffdf9g155/dg14/cg29/cg14/dg50/dg174/df9g26/dfb9ff",
  "dffffffff9fffffffffdg23/dfdffffbg17/bg54/defddfdfffbffffffffefffffeg13/b9fffffdg19/dg1",
  "8/bg53/effffeefeffcg26/effffffdg25/eg47/effeffdg53/cg23/eg59/eg200/efffffeffdfffdg64/e",
  "ffeffeffefffdfdfffffffffdg16/efffffeffffffdbg82/dg10/afbg295/"]

/-- Packed bitset 35 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask35 : Nat := sunMask% [
  "g23/dffffffffdg17/efffffeffdffffffffcg20/dg32/cffdffefffffefffffeg170/dg14/dfffffeg11/",
  "effdffdffffffffefffffeg44/eg11/effeg17/bffffffbg19/bffbg26/dfffbffffbffffffffbffbg32/d",
  "fffffdg14/bg23/9ffffffffbfffffbg101/eg26/bg10/bfffbfbbg16/bbg17/bg11/bg41/bg741/bg13/b",
  "ffffffffbbbffffbbfffefffeg23/bfffbbffffffffbffag42/efbbfag38/eg56/dg35/dg107/cg35/eg89",
  "/eg17/eg232/bg54/dg22/bg17/bfffffbffffffdfffffffffbffffffffbg25/efffffffffbg34/bg41/bg",
  "11/9g155/dg20/dg23/dg65/dg176/9g82/bg17/bg54/dfffffffffbffffffffefffffeg113/effffdeg31",
  "/eg32/eg47/effeffdg77/eg59/eg200/efffffeffdg68/effeffeffefffffdg32/efbg87/eg11/afbg25/",
  "afffffeg13/dg17/9fbfffffffefdfffffffbfffffffff9fffffffbg43/bfffbg34/bfffffbbbffefffaff",
  "fffafeffbffffffffeg25/bg31/efffbfffebfaffffff"]

/-- Packed bitset 36 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask36 : Nat := sunMask% [
  "g23/dffffffffdg11/dfffffefffffeg11/dg18/dfdg32/cfffffefffffefffffeg170/cfffdfdffffffff",
  "dg17/effdffdffffffdfdfffffeg44/effffffdffffeffeg17/bffffffbffffffffdg10/bffbg26/dfffbf",
  "fffbffffffffbffbg32/ddffffddg37/9ffefffffbfffffbg23/bg77/eg26/bg14/bffbg17/bffbg14/bg1",
  "1/bg41/bfffffbg735/bg13/affffffffbbfffffbffffffffeffffeg18/bffffbffffffefbbfag17/bg24/",
  "efbbfag24/afffffffeg21/affffdffffffbfbfffffffffeg16/dg12/bg29/eg50/dfdg45/dfcg143/eg47",
  "/eg191/dg27/dg17/dg65/bffffffffbg35/bffffffffdg25/bg36/bffbfbfffffffffdg157/dg14/dffff",
  "fdg23/dg11/dffdg50/dg174/df9g26/ddf9ffdffffffff9fffffffffdg23/dfdg77/deffdfdfffbg14/eg",
  "14/9fffffdg17/bfbg72/efffffefedfdg24/efeg27/effffeg44/effeffeg56/eg23/eg59/eg209/dfffd",
  "g77/dg11/dg16/efffffeffffffdg17/dg65/dg10/ag27/afffffeg13/dg17/9g11/dg15/efbg51/bg31/e",
  "ffffffbfffffbfbffffffeffffeafebfbg24/effffffffbg32/affbffffebfaffffff"]

/-- Packed bitset 37 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask37 : Nat := sunMask% [
  "g32/eg15/efeg17/eg53/efffefefffffffffefeg170/eg20/eg11/eg14/efffffeg44/eg11/effeg24/bg",
  "19/bg17/bg15/bffffbffffffffbffbg53/bg23/bffffffffbfffffbg47/bg53/eg26/bg10/bfffbfbbg16",
  "/bbg17/bg11/bg41/bg740/ebg22/bbbffffbbfffeg27/bffffbffffffffbffag42/efbbfag24/ag29/aff",
  "fbg19/eg29/bfffffffffbg108/eg11/eg35/eg89/eg17/eg230/bfbg21/eg11/eg43/bfffffffffeg11/a",
  "fbfffffbfffffffffefffffffffbg25/efffffeg536/bg82/bg17/bg64/bffffffffefffffeg37/bg75/ef",
  "fffeg113/effeg75/bffffeg59/eg158/eg41/efffffeg71/effeffeffeg140/bfbg184/bfffffbfbfffff",
  "fbg10/bg29/bg45/bffffffff"]

/-- Packed bitset 38 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask38 : Nat := sunMask% [
  "g23/bffbbfbff9bdfff99d9ffdfefffb9ddff89efffbfffffdg17/3dfffffff7ffcddg21/4fdfffd9c7ff6",
  "fefffcfdg168/effeffeffffffffdffdffcffffffdffffeffdffdffffffdfdg38/eg11/effffffdffffeff",
  "effdg21/bffff7bfb7ffff9fffff77g17/dfdffffffffddfdbg13/77ffffffffbfbffffff7g16/7fffffd5",
  "f7ffffffbfdg14/9g11/bff2ffbffbfffff3g23/3ff3ff7ff7g23/7ffffffff2ff3ff2g29/eg26/bff33fb",
  "fffbdfff3bfbfff7fffffdddffffd9ff9dfbff77fffffffbfffffffff1f9fff3ffff9ddfffffffff77g10/",
  "7fffffd1fbffbbfbg161/bffffffcfffffaff7fag21/9f1fff9f9fff1fbdffdfdg12/bff7fbfff3f2fffdf",
  "f8ff7f2fff7ffffffffeff7ff9ff9faeffbfafff9g443/bg13/2bffbfbffbbfffffbffffefffeffbfag17/",
  "7bg11/af3bfaffffffffbfffaf2ff2af2g20/2efabfag24/afffffafafefffeg15/effffdffffffbfbffff",
  "ffffdefffcg12/dffffffbfafdfefefffffafefffffffffefeg11/eg16/dfdg15/7fefffffffff5fdg15/d",
  "fdfffff7dffffddg11/dff5fcfff7f7dg14/7g11/dg44/ef77g10/77ffffffffefffeefffffffff7f7fff7",
  "f7efffefffffffeff7feg15/7f7ef7fefffffffef7fefeff7e6g166/dfffffffcfffe7ffffefffffffdfdf",
  "dddfffdg19/dfddfddg14/dfffffff7dfffdg21/dfcfcfddc7g30/8fffffaf6bffff9fffffffffefefffff",
  "ffffbf99ffff55f7ffffffaffffbffffffbf33fbffffffff8dffcfefffff67g14/afebf3fffff3bg160/df",
  "fffffcfffffff67ffffcfffff77ffffffffdffff5ffeffdffd7f7df57f5g12/cff7ffffffffdfdg11/6g11",
  "/57ffdff7f7ff6ffeg159/9f9g22/dfffd3d9ffdfdffffff1ffffffff71d7g27/bfbffdddfffffffff7g18",
  "/bfbff7fffffdg25/e6fffffffffbffffffd9ffffeffffdc6fffffffff1d3fff5g17/3f9ffffe6g15/7g11",
  "/7cg37/efffefef6feg19/cffdc5ffedcdff55d7ffffffcfffcfffffffef77fffff7ffdfcddfcf67f7efef",
  "efffffffff6ffffff7f7ef6ff7ffcfeg10/dffffffffdffff7ff7fefffdfffffffffdfdfcfffffc4ffdddg",
  "17/eefffffffffdfffffff6dffddfff7ff6ff7feg13/dfdfcfff7fe6ffddcg25/effffefffffffffbg23/d",
  "f7dfffffcg11/cffdf9fffbffdfffffcffff7g29/efff9g11/9dg11/efff6feeffeffffff9dfffffffffef",
  "cfffefcdfff9dg22/bfffffbeafffddffffff6ff6fefffffffff6fcfffebe6ff6fe2fffdg11/dddg14/27f",
  "fffcfdfff35ddg14/8dddffbfffffddffffffdeffffffff7ffffffff6ffcddfffffffff67g11/5g10/affe",
  "g24/afffefafbfefffffffff5fffdfffffdfffffff9fefffffffff5fffcfffefffffffaf3fffffffff9fdf",
  "ffffffffef7fefffffffff7g15/bg149/"]

/-- Packed bitset 39 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask39 : Nat := sunMask% [
  "g26/bffbg16/efffbfddffag11/dg17/3g11/efdg21/4fffffdfd7ffffffffcg170/efffffeg26/effdg62",
  "/eg17/dg26/7ffbg32/dffffffffdffdg24/bg25/7fffffdff7ffffffffdg170/bg29/dfffff9fffffbff7",
  "ffffffffbg20/9g11/7g17/dg170/bffffffcfffffaffffag23/1g12/dffffdg12/bg17/8ffff2g12/eg47",
  "8/2bffffbg18/effffeg18/bg11/ef3ffaffffffffbfffaf2ff2bg22/3g30/afffffafafffffeg20/dffff",
  "ffbg11/eg16/dffffffbfbfffefefffffbg11/eg50/eg29/dfffff7g23/cg78/ef7g21/effffeg11/7ffff",
  "f7ffffeg12/eg17/7g12/ef7feg205/dg23/dffffddg23/dg29/dffff7g30/9fffffafeg15/eg11/bf9fff",
  "ff5ff7ffffffaffffbffffffbf3ffbffffffff8fffcg28/3g455/9g34/dffffff1g10/dg33/dfdffffffff",
  "f7g29/dg26/6g22/eg17/d7g23/9g34/cg37/efffffef7g25/cfffffdfffffdg11/cg21/dfffcf7g17/7g1",
  "7/dfeg19/dffff7ff7g26/4ffdg39/dfffffff7ff6ff7g17/dg81/dfffffcg11/cg85/6ffeffeg17/effff",
  "feffdg50/7g11/6ffffffff7g23/dg14/2fffffeg23/cfdfffffffffdffffffffeffffffff7g23/7g51/af",
  "ffffffffeg13/dg13/9fefffffffff5g15/af3fffffffff9fdg11/7g11/7g165/"]

/-- Packed bitset 40 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask40 : Nat := sunMask% [
  "g32/dg11/dg11/eg30/dg34/cg17/eg176/eg26/effdffdg59/eg39/bfffffffbg101/ddg40/affbg32/bg",
  "77/eg29/bg32/bffbg14/bg53/bg741/bg14/bffbfbg18/effffeg18/bg11/effbfag12/bfbffbg54/afff",
  "ffbfafffffeg15/effffdffffffbfbfffffffffeg16/dg20/bg62/eg57/dfcg33/dg68/eg23/eg11/effff",
  "eg285/dg74/bfffffbffbffffdg21/bf9fffffddg23/bfbg36/bfebfbg453/9f9g32/dffffffff9fffffff",
  "ff9g29/bg103/efffffffff9g23/bfbg72/efffffefeg29/effffffdg76/eg12/dg34/dffffffffcg23/ef",
  "ffffffffdg53/dg205/dfffdg77/dg11/dg16/afffffeg23/bdffffbg60/dg38/afffffag31/9g15/eg11/",
  "eg53/bg149/"]

/-- Packed bitset 41 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask41 : Nat := sunMask% [
  "g50/bfddg68/4fdfffdfd7ffffffffcfdg171/effeg29/dg62/eg17/dg29/bg32/dg62/7fffffdff7fffff",
  "fbfdg200/dfffff9g17/bg32/7g17/dg170/bffffffcfffffbffffag23/1g30/bffffbg12/8ffff2g12/ef",
  "ffffdg473/bffffbg18/effffeg30/effffag12/af2ff2af3g20/3g30/afffffbfafffffeg15/effffdfff",
  "fffbg11/eg16/dg12/efefffffbg11/eg110/cg80/7g21/effffeg18/efffeg12/eg17/7efffefffffffef",
  "7feg181/cg23/dg29/dg53/dffff7g30/9fffffbg17/eg11/bf9fffff5fffffffffaffffbffffffbffffbg",
  "12/cfffffff7g20/3g455/dg34/dffffff1g10/dg75/dg25/eg41/dg24/bg34/cg37/efffffff7g26/7fff",
  "fffff5fffffffffcg29/cf7ff7eg13/7ffffffff7ffffffffdg21/dfffffff7g26/4g50/7ff6ff7g29/dg7",
  "5/cg11/cffffdg12/cg100/dg50/7g11/7g32/dg14/2fffffeg26/dg17/eg32/7g51/afffffbfffeg13/df",
  "ffffdfffffff9g15/efffefffffffag23/efffeg25/bg149/"]

/-- Packed bitset 42 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask42 : Nat := sunMask% [
  "g32/9bfffffbfbg11/dffa9g10/dg17/bdg34/cg17/cg170/efffffeg11/dg14/effdffdg59/eg11/effff",
  "fdg21/bg49/ddffbg55/dg11/dg170/bg17/bg17/bg17/bg11/bg41/bffbg164/bffffffefffffeffffeg2",
  "1/bf9fffbf9fffbg25/bg17/ag23/beffbfag447/bg13/affffffffbbfffffbg13/eg18/bg13/bbfag12/a",
  "faffabg22/befbbfag24/afffffffeg26/dffffffbg11/eg16/dg12/efefffffbg62/eg57/dfcg33/dg109",
  "/eg236/dffdg26/ddfdg15/dg34/dfffffdg33/bfffffffefffff9g21/bf99ffffddg22/bbfbg14/eg21/b",
  "feffbfffffbg161/dffffffefffffffeg29/effdffffffffdffdg50/dg11/effeg159/9f9g26/dbf9g11/9",
  "fffffffff9g76/dg26/efffffffffbfffffff9g11/efffffffffdfffffdg17/bf9g72/efffffefeg30/dff",
  "fffdg38/efeg17/eg11/efffffeg56/cg23/eg29/eg29/eg69/dffffffffeg14/dg49/efffdg11/bg22/ef",
  "fffffdg10/efffffeffdfff9g23/bg19/eg20/efffffeffafffdg11/dfdg14/efffffeffffffdg16/bdg11",
  "/dfffffffeg45/dg10/affeg24/afffffeg13/dg17/9g29/bg51/bg149/"]

/-- Packed bitset 43 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask43 : Nat := sunMask% [
  "g11/bffffffbfbfbfffffffffabbffffffbffefffffefffffaffbffffffffefffbffbbbffffffffbffffff",
  "fbfbfffffbfbfffbg13/efffbfefbfffffffbfeg21/eg23/efffffeg17/efffffeg29/eg23/efffffeg19/",
  "ebfbffffffffag11/abfffffffbffefffffbbffffeg29/bbfbg14/bffbfffffffffbffffeffffffffbffaf",
  "ffffebfbffffffffbffbffffffbfffbg17/bbg14/bfbg13/bffffbffffffffbffbffffffbfffbg15/bfbg1",
  "2/bg10/bbg18/affffbffffffffafffbffffbg24/eg19/bfffafffffbfffffeg13/bffbg18/bfeg23/bffb",
  "g10/bfffffbbffefffffefffffffbbg16/bbg22/bffffffbg20/effbffafffffeg156/bfbffffffeffffeg",
  "27/bfffffffbffffffefffffaffffbg11/baffbg13/affffffbffbfbg11/ag11/bg440/abg22/bbbffffbb",
  "fffefffffbbbg19/bffffbffffffffbffafffbffffffbfffffffbfffbfffbfbbefffffaffffaefbbfag14/",
  "efffffffffafaffeg28/bg19/effffeffffffffbg15/affffebfbfbfffbfbg11/bfeffffeg14/eg23/eg21",
  "/efeg15/effffeg11/eeg11/eg19/effeffffffefeg80/eg17/eg206/ebg22/bfbg21/eg11/efffffffbg1",
  "2/bfffbg18/bfffbbfbffefffffefffffabbbffffbbffffffffefffffffffbfeg12/bg10/efffbfebg38/b",
  "g35/bffffffffbffbfeg170/eg47/efffffeg218/effbffffffafeg11/efbfffffbbffeg27/afffbg13/af",
  "ffbfbfffbg11/bg64/bffffffffefffffeg17/eg19/bfffeffbffbg23/eg41/efeg23/efffefffffffeg33",
  "/eg11/eg17/efeg15/efeg75/bfffbeg12/bfffffffffbffffffebfffffbfffbfffffffbfffbffffffefff",
  "fbg35/bfffffbg25/effffeeffbbeg11/eg22/bffffbbg18/efffbbfffffffffebfbffffffffeg29/affff",
  "feg18/bbeffffffffbbfffffbbg17/bfffbbbffffffeffefbaffafbag14/bffbffffffffbfbfffffffffbg",
  "43/baffffffffbg13/bffffffaffbfffffbffbfffffeffffffffbfbag294/"]

/-- Packed bitset 44 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask44 : Nat := sunMask% [
  "g11/bg20/ebbffffffbg26/effffffbg10/bg17/bg17/efffffffbg61/eg17/eg35/eg29/eg20/bfbg29/b",
  "fffffffffbg79/bfffffffffbg10/bg47/bg15/bg13/bffbffffffbg214/bg10/bfffffbbffffffffeffff",
  "fffbbg40/bg27/effbffag737/abg29/bg11/bg20/bg13/bg21/bg11/efffffbffffbg20/eg14/eg28/bg1",
  "9/effffeg24/effffebfbfbg17/bfeffffeg95/eg125/eg17/eg254/eg11/eg20/bg32/efffffefffffabf",
  "bg39/bg14/bffbg74/bffffffffbg175/eg272/effbg20/eg39/eg104/bg52/bg105/eg53/eg19/eg158/e",
  "g40/bfffffbg25/effffeeffbfeg34/bg24/efffbg10/effbg38/efffffeg18/bg10/bg38/effefbbffafb",
  "ag14/bffbg10/bg54/effffffffbg13/bffffffeffbg23/bfbg295/"]

/-- Packed bitset 45 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask45 : Nat := sunMask% [
  "g32/eg11/efffffeg17/eg53/efffffeg11/eg156/bfbg21/bfffffffbfffffffffbg35/bfbg17/bg23/bf",
  "ffffffffbfbg56/bg29/bffbg53/bg23/bffffffffeg53/bg53/eg26/bg10/bfffffbbg16/bbg16/bg54/b",
  "g740/ebg29/bbfffeg41/bg39/efffffeffffeg14/eg14/eg28/bg33/bg15/bfffffbfffbg17/bffffffeg",
  "95/eg125/eg17/eg207/bg24/bg21/eg11/eg20/bg32/eg11/afbbffffbbffffffffeg24/bg10/efffbfeb",
  "g83/bg175/eg47/eg227/bg100/bg64/bffffffffefffffeg37/bg195/efeg181/bfffffbg25/effffefff",
  "fbg12/eg22/bg24/effffbfffffffffeg41/efffffeg68/effefffffeffeg17/bg10/bg87/bg14/effffff",
  "ffbfbag294/"]

/-- Packed bitset 46 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask46 : Nat := sunMask% [
  "g18/bg13/abbffffffbg26/eg17/bg21/bg13/efffbfffbfffffffbfeg180/bfffffffbffefffffbbffffe",
  "g47/bg17/effffffffbffafffffebfbg18/bg53/bg13/bg75/affffbffffffffbfffbg49/bg15/eg37/eg2",
  "6/bg10/bfffffbbg16/bbg17/bg53/bg165/bfbffffffeg32/bfffffffbg12/bg16/bg17/ag23/bg452/eb",
  "g22/bbfffffbffffeffffffbg20/bffffbffffffffbg21/bg22/befbbfag14/efffffffffag33/bg19/eg2",
  "9/afffffffbfbg17/bfeg100/eg35/eg89/eg17/eg206/ebg46/eg11/eg20/bg32/efffffefffffaffbfff",
  "ffbg18/bg14/bg10/efffffeg75/bffffffffbffbg172/eg47/eg227/bg100/bg64/bg52/bg75/eg37/eg4",
  "5/eg19/eg17/eg80/eg29/eg29/eg40/bfffffbg25/effffeeffbfeg11/eg22/bg24/efffbbfffffffffeb",
  "fbg38/afffffeg18/bg10/bbg37/effefbfffafbag17/bg10/bfffffffffbg44/eg29/bffbg23/bfbag294",
  "/"]

/-- Packed bitset 47 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask47 : Nat := sunMask% [
  "g32/eg17/eg17/eg53/eg17/eg156/bfbg29/bfffffffffbg35/bfbg17/bg23/bfffffffffbfbffffffffb",
  "g13/bg17/bg15/bg29/bffbg10/bg30/bg11/bg23/bffffffffefffbg49/bfffffffffbg41/bfeg26/bg10",
  "/bfffffbbg17/bg40/bg27/effbffafffffeg731/abg29/bbfffffffffbbg20/bg13/bg13/bfffffffbfff",
  "bg13/eg69/bg19/effffeffffffffbg21/bfffbg17/bffffffeg14/eg23/eg23/eg15/effffeg11/eg12/e",
  "g19/eg92/eg272/eg11/eg20/bg32/eg11/abfffffffbffffffffeg11/eg12/bg101/bg229/eg218/eg11/",
  "eg156/bffffffffeg43/bg159/eg19/eg199/bfffffbg30/eeffffeg11/eg22/bg24/eg14/effbffffffff",
  "eg29/afffffeg20/effffffffbg38/effefbfffafbag14/bffbffffffffbfbg54/effffffffbg13/bfffff",
  "feffbg14/effffffffbfbag294/"]

/-- Packed bitset 48 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask48 : Nat := sunMask% [
  "ff99f18fa9f9ffffff8f4b639ff9c9af3b6f9f0941cffd45df1959bf99ffafebefff5df58f0fc1ffffffdf",
  "195fff6f678fc9df8f0b418f1943ef2b638f0b41df9957ffffffff8dcg147/dffcffefecffffffffdfeeff",
  "ffccffffefffcfccfffffcffcfceffdfddffffccffdffdg14/cfffffeffeffffdfffcfccffdfcdffcfceff",
  "efeeffdfdfffffffffcfff9f95f46f2ff7ffffff0f45f65ff5fc2fa7ffff45f4g14/ddfd2f57f4bf9dfd4f",
  "0fffffffff5ff5f4afbffe8f8dff7fd7f50f15f4ffffff3f27f75fd5f7ffffff8f8dg148/91f9ffb948fff",
  "fffff577bfff55cff236fff236bfff54cff4149ff9959ffe358ff55ffff0ff8ffffffff0148ff23eaff89d",
  "fff4f4cff1f49ff014bffffffff91g10/99df8f99f00f2960ffffff8fc9effff1c8af236fff11405fff55f",
  "fffffbf995f4f47443f91f10f1f40ffffff0f8f40ffffff8f8ddf0f0b44ffffff4ff1421f0140g12/9f99d",
  "faf91f08fa9caffffff0f43f21ff1f8ffffff1f05444ff5444f0f403f995f0f43cfbf91f11f1f51ffffff2",
  "f236f3f3373cfa9df0f03400ff3484f01424f4544dfdddg15/91ff0f694g13/1ff1cf3ff37f1f0f4ffffff",
  "f4f014f3fb95f0f474f3f33ff0f0f4fffffff8f014f2f276f8f89df4f474fff1f4f5f014f0f816f5f915ff",
  "fffff8fa9cfaffbfbcfa9c8ffffff8fcbea9ff9cfffffff9f89c8effdcccf89c8ff99d9ffcbc8ffffffaf8",
  "fc8ffffff8f89c8efefeeff99dfaffbeaff99c8ffffffdf99d9ffd9dbffffffff89cfafbbf26f6f66g12/7",
  "ff36f3f236f3f23626ff766ff77773fbb772f63623f33f32f2f62ffffff6f6766ffffffafafff2f27622f3",
  "3627ff3f32ff36f7fb37g13/9f91f90f29f4ffffff2f63f25ffd6d3f337f3f2762fff5744f556c3fbf73ff",
  "ffffff11f11f1f71ffffff2ff160ffffff8f89ff0f13600f1562ff17628f81615f9173ffffff8ff9ef9fb1",
  "f10ff9f1ffffff0f6ff31ff5ff2f23ff1ff1f14ff5fd4f21f1ffffff2f63f13f71f34f2ff1ffffff5f31f1",
  "ffffff8fa9ff4fe7f70f31f54f21f7ff21f1fff1f3g12/cfd5f55f7dd5ffffff4f456f5ff54c6f676fffff",
  "ff6ff544ff45447fdd55dff7557f55f54f4f46ffffff4f45446f6766cfcddfcfcffc5fd5444f45464f4544",
  "g12/efefefafb3f22f2ff2ffffff3f73ff3ff37affffff3f23627ff7776f23f23fbb7f2ff762bf33f32f2f",
  "62ffffff2fa3622fb372efabffff23722fbf62ffffff2f3b62ffb373ffffffafbbefaff1f23f2942ffffff",
  "4f45663ff1caefafff1f0142cffdff4f8f42ffffff0f43423f15f75f5f57ffffff2f01522f236fafabff4f",
  "83420f1f424f01421f09625f91f3ffffff8f89cfcfddf44f7dfcffffff5ffdf65ffdfcffffff5f5df55ffd",
  "f54ffff47fdfff4fdffcffdffd4f5ff4ffffff4ffdff6f7ff6ffffff4f5ffc4f5df4ffffff4f5ff45fddff",
  "ffffffcffdffcff5fcg12/0f41629ff9cf2f236fff23f24ffff6ffffffbf99d94f57f4ff13ff0fff40ffff",
  "ff0f01402f236fcf89df4f57441fb1604f11420f01605f9153ffffff8ffbcfffffff2f2b62ffffff3f777f",
  "3ff36f6f23ff3f23626ff7766f23623ffb736f676f3f33f32f2f62ffffffbf33732f2372afabffafabfa2f",
  "33626f2ff2af23627fff73ffffffefabefcff9ff4f394fffffffcffb6ffff9ff6f2bef7f2b6f4ffd4f4f09",
  "4f7fb95f6f4b5f7f19g14/cf49cf6f6b6fcff9df4f0b4f4f195f4f09cf4f09ff5f995g13/8fb1f10f2d41f",
  "fffff8ff1631ff149ffffff1f0141fff5554f0141ffffff0f43613f31ff0f9f41ffffff0f01432f6f63ff8",
  "ddf0f03411f99414f21438f89e95f9153ffffffcf89cffff1f11f3951ffffff1f51ff1ff1597fb37f3f337",
  "3fffd55ff11513ff9551ff3553f19f11f1ff7g12/3f3b739f99df1f1351ff19515f75575f75555f91d3fff",
  "fff9f9bfffff9f0ff3951ffffffff5562ffffffff336fff1540ffff44ff11fffff951ff5744ff11f1ff1f4",
  "0ffffffff1140ff7366ffd9dfffffffff1140ff1153ff5540ffd557g14/dfff4f7df4ffffff4f5566dffdc",
  "c6f776f7ff7664ff7444f55447fdd554f5744ffffffcfdfccffffff4f5f446f7766cfdddf4f57444f55444",
  "f55467f77f67ff777ffffffcfddefcfd5f48f2df0ffffff4f55f65ff5ff2f23ff3f0ff0ffffff4f01f03f9",
  "9f1ffffff3f91ff2f2ff2ffffff0f09ff2f23f6cf89ff0f03f00f11f84f01f20f01f05f91f3ffffff8f8ff",
  "f9f99f10f29ffffffff9f59f35ffdfd2f6bff1f09f14ffff54f09f1ffffff4f6ff5ff99f90f0ff1ffffff0",
  "f09ffffffff8f89ffffffff0f1df1cf09f30f09f5g12/8ff9ff9ff9f80f29f0ffffff0f41f23ff7fa2f23f",
  "f3f01f0ffffff4f01f2ff99f50f43f4ff55f5g12/2f63f22f23f28f99ffffffff0f19f4df11f2ff01f07fb",
  "3f7ffffff8f99ff8ff1f08f2950g12/1ff1586f677fff0158ffffffcf89d93fd9518fcbd83f11ff0f0f50f",
  "fffff0f03f22f23769f99df0f03500f135a4f055a0ff5725f9153ffffff8f89df8f91f00f3940ffffff2ff",
  "16afff9c82f33ff9f11444ff5464f11413f99510ff3403f11f12f3f62ffffff0f1140ff73628fdbdf5fd74",
  "f0f1140ffffff0f1150g18/8ff5f04ffd64ffffffcff5669ffdd83ff76f3fff484ff5454ff54f3ffd514ff",
  "7403ff5f34fff4fffffff0ff5602fff62afffff1ff7512ff5404ff5c60ff540dffdfbffffff9ffddf"]

/-- Packed bitset 49 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask49 : Nat := sunMask% [
  "ff99f18fa9f9ffffff8f49639ff9c9af2b6f9f0941cffd45df1951bf99ffafebefff5df58f0f41ffffff9f",
  "195fef6f678f89df8f0b418f1941ef2b638f0941df9953ffffffff89cg147/dffcffefccffffffffcfeeff",
  "ffccffefefffcfccfffffcffcfccffdfddffffccffdffdg14/cfffffefeeffffdfffcfccffdfccffcfceff",
  "efeeffdfdfffffffffcfff8f95f42f2ff6ffffff0f45f61ff5fc2f27ffff45f4g12/bf9dfd0f47f4bf9dfd",
  "0f0fffffffff4ff5f4afaffe8f8dff5f57f50f15f4ffffff2f27f65fd5f7ffffff8f8dg148/91f9ff2948f",
  "fffffff517bfff54cff236fff236afff54cff0148ff9959ff4348ff55ffff0ff8ffffffff0148ff236aff8",
  "9dfff474cff1f48ff014affffffff915bffffffff99df8f91f00f2940ffffff8fc9effff1482f236fff014",
  "05fff55ffffff3f995f4f47443f11f10f0f40ffffff0f0f40ffffff8f89df0f0340ffffff4ff1420f0140g",
  "12/9f99df8f91f08fa9c8ffffff0f41f21ff1f8ffffff1f01404ff5444f0f403f995f0f434f3f11f11f1f5",
  "1ffffff2f236f3f33738f89df0f03400ff1404f01424f4544dfdddg15/91ff0f294g13/1ff14f3ff37f1f0",
  "f4fffffff4f014f3f995f0f434f3f33ff0f0f4fffffff0f014f2f236f8f89df4f474fff1f4f4f014f0f014",
  "f5f915fffffff8f89cfafbbfa8fa9c8ffffff8fc9ea9ff9cfffffff9f89c8cffdcccf89c8bf99d9ffcbc8f",
  "fffff8f8fc8ffffff8f89c8efefeeff89dfaffbeaff99c8ffffff9f99d9df99dbffffffff89cfafb3f26f6",
  "f66g12/3ff36f2f236f3f23626ff7667f77773fbb732f63623f33f32f2f62ffffff6f6766ffffffafafff2",
  "f23622f33627ff3732ff36f7fb37g13/9f91f10f29f0ffffff2f63f25ff56c3f337f3f2362fff5644f4564",
  "3fbf73ffffffff11f11f1f71ffffff0ff160ffffff8f89ff0f03600f1160ff01620f01605f9173ffffff8f",
  "f9ef9fb1f10ff9f1ffffff0f6ff31ff1ff2f23ff1ff1f14ff5f54f21f1ffffff0f63f13f31f10f2ff1ffff",
  "ff1f31f1ffffff8fa9ff4f67f50f31f14f21f3ff21f1ffb1f3g12/cfd5f45f7d55ffffff4f456f5ff54c6f",
  "676fffffff4ff544ff45447fdd555ff7557f55f54f4f44ffffff4f45446f6766cfcddfcfcffc4f55444f45",
  "464f4544g12/efefefafb3f22f2bf2ffffff3f73733ff36affffff3f23627ff7776f23f23fbb7f2ff3623f",
  "33f32f2f62ffffff2f23622f2362afabffff23622f3f62ffffff2f23627fb373ffffffafabef8ff1f20f29",
  "42ffffff4f45661ff14aafafff1f0142cffdff4f0f42ffffff0f43423f11f35f5f57ffffff0f01422f236f",
  "afabff0f03420f1f424f01420f01425f91f3ffffff8f89cfcfddf44f7df4ffffff4ffdf65ffdfcffffff5f",
  "5df45ffdf54ffff47fdfff4f5ff4ffddfd4f5ff4ffffff4ffdff6f7ff6ffdfff4f5ff44f5df4ffffff4f5d",
  "f45fddf7ffffffcffdffcfd5f4g12/0f41629ff9cf2f236fff23f24ffff4ffffffbf99d94f47f4ff11ff0f",
  "ff40ffffff0f01402f236f8f89df4f47440f11404f01420f01405f9153ffffff8ff9cfffffff2f2b62ffff",
  "ff3f737f3ff36f2f23ff3f23626ff7666f23623fbb736f67663f33f32f2f62ffffff3f33732f2362afabff",
  "afabea2f33626f2ff22f23627fbf73ffffffafabefcff9ff4f294fffffff4ff96ffff9ff6f2b6f7f2b6f4f",
  "fd4f4f094f7f995f4f4b4f7f19g14/4f094f6f2b6fcff9df4f0b4f4f194f4f094f4f09ff5f995g13/8f91f",
  "10f2941ffffff0ff1631ff149ffffff1f0141fff5554f0141ffffff0f43413f11ff0f0f41ffffff0f01412",
  "f2f63ff89df0f03410f11414f01438f89c95f9153ffffff8f89cffff1f11f3951ffffff1f51ff1ff1593f3",
  "37f3f3373fff555ff11513ff9511ff3513f11f11f1ff1g12/3f33739f99df1f1351ff11515f55575f55555",
  "f9153ffffff9f99fffff1f0ff3951ffffffff5162ffffffff336fff1140ffff44ff11fffff951ff5744ff1",
  "1f1ff1f40ffffffff1140ff3362ff99dfffffffff1140ff1153ff1140ffd557g14/dfff4f7df4ffffff4f5",
  "566dffdcc6f776f7f77664ff5444f55447fdd554f5744ffffffcfdfccffffff4f5f446f7766cfdddf4f574",
  "44f55444f55466f77f67ff777ffffffcfddcfcfd5f40f29f0ffffff4f45f65ff5ff2f23ff1f0ff0ffffff4",
  "f01f03f99f1ffffff3f11ff2f2ff2ffffff0f01ff2f23f28f89ff0f03f00f11f04f01f20f01f05f91f3fff",
  "fff8f89ff9f99f10f29ffffffff1f59f35ffdfd2f2bff1f09f14ffff54f09f1ffffff4f4ff5bf99f90f0ff",
  "1ffffff0f09ffffffff8f89ffffffff0f19f14f09f30f09f1g12/8ff9ff8ff9f80f29f0ffffff0f41f23ff",
  "3fa2f23ff1f01f0ffffff4f01f0ff99f10f43f07f55f5g12/2f23f22f23f28f89ffffffff0f11f04f01f2f",
  "f01f07fb3f3ffffff8f89ff8ff1f00f2950g12/1ff1586f677fff0150ffffffcf89d83f99518fcbd83f11f",
  "f0f0f50ffffff0f01f02f23729f99df0f03500f11504f01520ff1505f9153ffffff8f89df8f91f00f3940f",
  "fffff0ff162fff9c82f33ff1f11404ff5444f11403f99510ff3403f11f12f3f62ffffff0f1140ff33628f9",
  "9df4f574f0f1140ffffff0f1140g18/8ff5f04ffd44ffffff4ff5669ffdc82ff76f1fff404ff5444ff54f3",
  "ffd510ff7403ff5f14fff4fffffff0ff5402ff762afffff1ff7510ff5404ff5420ff540dffdfbffffff9ff",
  "ddf"]

/-- Packed bitset 50 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask50 : Nat := sunMask% [
  "ff9fffffbg13/7g17/cg12/9g10/eg11/d1g10/dg11/dfffffffffbffbffffffff8f5g165/dg37/cefffff",
  "dg10/dfffffccg20/cg13/dg15/cfceg20/cg33/eg25/dfff7fdffcbffffd4f9fffffffff7ffffeg12/7fd",
  "fffdf9ffdffffff3fffff5g11/eg151/9fffffbf7g11/7bg16/6bfffffeffdf69ff9f7bffff7fffffffffb",
  "ff8g26/dffcffbff9ffdf6g180/bg11/bg12/dfffecffffffefff60ffff7fffffeffffffdffff73ffffffe",
  "fff6fffffffcfffffefff60dffff9ffffffefff7fdg19/9fffbfff7g23/7g13/cf8f4fffff5f5fcfff3g17",
  "/cfcfcg11/df4fcf7fff9fff7fffcfffffff7fff5g21/bg14/bg12/dffffaefffffefaffcffbffbg14/aff",
  "8ffffffcfeffdg12/effffaffbff9ffffffffbg17/efffafbfffffff77g34/66ffff7f3fbf777fefe3ffff",
  "ff2g23/afffff7faf6fffbffbfffff7afff7f7fff7g13/bfbfff3fbff7g22/7f7fff6effff766fff6eg17/",
  "7ffbf7g11/6fffffffefffff6fff67g10/eeffafff7fff7fffffffafffffbfbfffbffff3g18/eg10/9g18/",
  "bfeff3bg22/5g12/efeff7ffffffefefffffag43/7fffffffeg15/75ffff55ffff5fffff5ffffff5efffef",
  "ffffffefffcdffffffefffdfeffffdfffffdffff47ffff5g13/efffffafffff3fbffbg24/7fff7b7fff7ff",
  "fbffeffff7f3fff7bbfffff2faf7affffff3feffeg14/affafffffbffffffefffffffff7g19/3fbff3g24/",
  "7fffeeffffff7fafeg13/bfffff7ffff7ffffffffeff7ffffffbfffff7fffefffbfffffefe63fafff7g11/",
  "bfffffcfdg39/5ffff7ffffffffdfff5fdfffffffff4fdff6ffffff5g17/6ffffeffdfffffffff6fffff5g",
  "40/bg23/effffffff9fdfffdffcg34/dfffffffffbffbffffceff8g27/7fbf73g18/efffff7fff6bffffff",
  "6faf637ffff7g12/6faf72g24/efaffaffbffbffffffefafff7fff7fffffffefeg155/bffbg29/bfffffdf",
  "f9ff9ffffffbffffbffffff9fbff9ffffffdfdg15/dfdffddf9ff9g12/dg53/7fff7bffff77ffffff3fff5",
  "f1g10/59ffff7g18/bfffff7f9f71ff9ff97fff577fff5g13/bfdg13/73g28/4affff66g11/3ffff64g22/",
  "55g23/bg10/5fffff5g157/efdfffffbffbg18/efffff7ffffaffffff6f9ff03f9ff3ffffff3fffff2fbff",
  "3g18/efffff7ffff0ffbffbeffffe2fbfff7g11/afffff9f9g45/cfcg11/efffffffff9f8fffffffffag11",
  "/8g13/9fffffffffafag21/9g29/eg10/effffff7ffff6ffffff1g10/5g12/2ffff6g23/dg24/ag13/bff7",
  "g65/7g11/7g14/bfffffbg33/8fbfffbfbffbg24/dfffcccfffcfffffffbf9fdbdfffccbffffdefbfeefff",
  "fffdfdffdffffff9fffdg21/9fdg19/9fffff7fff77g24/7ffffa5fff654fff6fbffffb5fff6c3fffff5ff",
  "f7g11/efffffffafffff5fff71fffffb6fffefffff7g19/"]

/-- Packed bitset 51 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask51 : Nat := sunMask% [
  "g40/cg35/d5g10/dg11/dg227/cg17/dg41/dg114/d4g11/7g35/bg17/eg189/eg77/eg222/7g17/dg34/e",
  "1g94/dfffffffbg47/7fffdg48/bg18/eg16/bg17/ag29/bg36/bg46/effffffbg17/2g23/bfffffffffeg",
  "13/ag23/bg35/7g10/eg48/efffffffffe7g10/eeg18/afffffbg65/bg22/5g17/7g108/efffeg19/eg21/",
  "eg19/eg185/7g35/7ffff7g41/7bg17/bfffffcg71/cffff7ffffffdg280/2g42/eg17/eg370/7g29/3fff",
  "fff7ffff7g70/eg42/dg198/eg52/3fffffbffffffbfffffbg23/eg10/7g11/eag23/9g71/9g23/ag23/eg",
  "23/9g47/7g35/7g53/ag82/7g11/7g198/dg41/dfffed7g58/5ffffff7fffeg25/"]

/-- Packed bitset 52 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask52 : Nat := sunMask% [
  "g22/7g41/eg11/dg11/dg11/dg21/cfdg210/dg10/dfffffccg34/dg15/cfceg20/eg33/eg31/dffcbffff",
  "d6g11/7ffffeg14/dfffdg11/bfffff5g11/eg171/7bg23/effff7bfffffbg17/9g26/dffffffffbffdf6g",
  "221/77g17/dg16/7g18/5g42/bg55/efff3g35/7fefffffffff7g11/7g40/bg18/eg16/bg14/effag11/dg",
  "12/effffbfffffbg26/efffeg45/eeffff7fffffffffefefffffff6g23/efffff7feg15/efffffffff7g60",
  "/eg23/7g47/eg24/bfffffbg23/eg31/efffbg22/dg12/efefffffffffeg51/7fffffffeg21/77ffffdfff",
  "ff7ffffffdefffeg11/cdffffffefffdfeffffdg10/47ffffdg13/efffffbfffffbffffbg53/bffffffaff",
  "ffaffffffbffffeg17/bg12/eg29/bffffbg36/7g23/7ffff7g11/7g12/7g13/efe6ffeg15/bfffffcfdg3",
  "9/dg29/4ffff7ffffff5g41/5g64/eg10/dfffdffcg34/dg17/ceffcg51/eg41/7fff72g24/effffbg12/e",
  "fffff7fff7fffffffeg196/dg24/dffffdffffffdg22/ddg17/dg75/dg12/5fffff7g24/7fdff1fffffb7f",
  "ff57g20/dg14/bg34/eeg16/e4g22/55g23/bg10/dfffff5g157/eg10/bg18/eg22/3fffffbffffffbffff",
  "f2g23/efffff7ffff7fffffbeffffeafffff7g11/ag67/eg11/efffffffffeg11/eg23/efeg21/9g29/eg5",
  "3/affff6g48/ag82/7g11/7g54/cg41/cfffefffffffbffffbfffffcbfffffefffefffffffdffffdffffff",
  "9g25/dg21/dg41/dffffd7fff7g19/5g41/6fffeg25/"]

/-- Packed bitset 53 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask53 : Nat := sunMask% [
  "g88/dg11/dg23/dg221/dfffffdg35/dg17/ceg54/eg35/bffffd6g11/7g41/5g11/eg267/eg222/5g17/d",
  "g34/e5g102/bg47/7g11/7g40/bg18/eg16/bg17/ag29/bg36/eg45/eeffffff7g17/6g23/efffffffffeg",
  "13/eg70/eg71/eg24/bg29/eg34/7bg22/5g17/7g89/7g18/efffeg19/eg21/e7g18/efffffbg64/bfffff",
  "f2ffffaffffff3g22/bg12/eg71/7g23/7ffff7g28/eg31/bfffffcg71/6ffff6ffffff5g41/5g191/eg23",
  "/7ffff7g12/7ffff2g29/bg12/efffff7g11/eg196/dfffffdg53/dg18/dg71/7g22/7g29/3fffffb7ffff",
  "7g70/eg12/7fffff7g22/d5g34/dfffffdg157/eg52/1fffff3ffffffbfffffag23/eg10/7g11/eag95/bg",
  "11/bg11/ag23/eg23/9g29/eg17/7g35/3g53/ag82/7g11/7g54/eg41/efffeg30/eg66/9g41/dfffed5g2",
  "3/7g23/bg10/3ffffff7fffeg25/"]

/-- Packed bitset 54 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask54 : Nat := sunMask% [
  "g22/7g41/eg11/d5g10/dg11/dg23/5g210/dg10/dfffffccg52/ceg89/cbffffd4g11/7ffffeg18/dffff",
  "dffffff3g17/eg159/7g11/7bg23/eg11/bg17/8g29/dfffffdffff6g192/bg28/e7g10/effffffdg16/7g",
  "17/e1fffffdg40/7g23/7g13/efffeg13/bg17/efffeg25/7fffeg11/7g36/bg18/efffffeffffefffffbg",
  "17/8ffffffcffffdg17/bfffffdg30/bg46/6ffffffbfffffffffebffffff2g23/afffffffffeg13/afff7",
  "f7fff7g13/bfffff7ffff7g36/eg47/eg10/7g18/7g11/bfffffbg10/7g48/bffffbbg22/5g24/eg101/ef",
  "ffefffffffefffefffffffeg21/eg19/eg155/7ffff7g40/eg19/7ffff7g11/7ffffffbfffffffffeg11/e",
  "effffff7g11/bfffffcg71/dffff7ffffffdg41/dg75/dg41/dg17/cg77/eg23/72g29/bg12/efffff7fff",
  "7fffffffeg209/bg11/9g53/dg63/77ffffffbfffffbg16/7g18/bg10/3ffffff7fff7f7fff7g13/bg15/7",
  "7g34/6g17/ecg23/dg34/5fffff5g157/eg47/effff2bffffbffffffbfffff3g23/eg10/7ffffffeffffe6",
  "g23/9g71/9g11/eg11/ag23/ag23/9g52/6g17/dg12/effff6g23/dg24/ag16/7g65/7g11/7g204/7fff7g",
  "31/7fff656fffeg23/7g30/5ffffffefffeg25/"]

/-- Packed bitset 55 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask55 : Nat := sunMask% [
  "g23/3g22/d5ffbfd9g10/efff7ff5ffffc9g20/cfdg11/efffafe3ff4fcfffffd7ffffffffcfcg168/eg23",
  "/cg11/dfffffcg50/cffeffeg17/dg21/7ffffeffffffeg28/dg11/deg11/7ffffcffffffbfafffffffffb",
  "f9fffffffff7f7fff7g11/efcg170/bffffffff7g13/edffefe9fffff9ffeff9ff7ffffffff9g11/bfffff",
  "fff8fffffefffff5fefff8febg42/dg11/ef7fffffffff5ffff5ffffffff9fffffffff7fffffeffffaffff",
  "ff7ffffbffffffdfffff5fbg14/a7f4g27/9fffdbffffff8ffff2g18/7fffff7fffd1ffffdfff6ffffffff",
  "dg12/3g11/dfefdf8ffff25fffefffffff6f6fcfdfffdg163/dffffdffffff8ffffag18/efffeeffffddff",
  "9fd9ffcfcfffffffafffeag11/dffffffff9fdfaffffaffdfefffffffffdfdfffffdbffffffffefcg48/6f",
  "ffff7g10/e6ffffffefffeeg24/7fffff6fffeg11/ef7g23/bg16/6ffffff7f7g14/e6ffffeg17/7bg11/6",
  "ffffeg12/2f3ff6af3fffffbff6g11/7g18/bffffdffffffag11/efeg20/dffffffffefffffffffeffffdg",
  "11/dffffffbfafffefeg11/afffffeg31/ddffffffefffefffffff6g27/ddffffd57ffffdefffcg12/cg10",
  "/dfefffff7fffefffffff6fffcg13/efffeg19/7g23/7ffff7effffeg11/7fffff7efffeg12/eg14/7ff66",
  "fffefffffff6f7feffffff7g10/efffffffbffffbg36/6ffff2g14/7ff7g12/2ffffeffffffbfafff7fag1",
  "1/bffbff6feffffffbffffffafffefffffffdffffdg11/6g18/5ffff5g17/efffffddffffdffffff5g23/4",
  "f5g11/7fff5g35/9ffff3ffffffff7fffffffffeffff7ffffffbf9fffff5ff5ffffff8fffe9ffffffaffff",
  "bffffffff8fffcfffff9fbfefffffe3ffffffdffff3g306/dfffddg11/7g23/55fbfd1ffffffff5fff7f7f",
  "ff9fffd9ffffff5ffffbffffffff9fdfbffffb9f9ffbffbfd3ffffff5fffdg11/dg11/d9g34/d5ffffd1ff",
  "ffdffffffdg32/dfdfff7ff7ff7ffbffffd7g20/dg13/dg11/e6g22/e6g10/d9ffffc4g10/c8g11/bg23/b",
  "fffff3ffffcffffff7g30/cfffefffffff6f7g15/4fffc4ffffddff5fc4g10/cfffffff6ffffcffffffdfd",
  "fdf4f7ff6g14/7fff7ffff7ffffffffdfefffffffdg11/4ffff6ffffff6f7g20/4ffdffdg12/eg23/dfdff",
  "fcf7ff64f5ffffffffeffffff7g11/efdfffffffffdg16/3g18/4ffff5g17/5ffffffcg11/cg13/eg20/36",
  "f4g15/eg16/dg20/6g17/effffffffdffeffcg44/7ffffffff3ff6g31/ddg20/6g17/afdfffdfddffeg14/",
  "eg11/effffffffdfdfffffffff9fffffaffeg10/d7g30/2fffeeg18/5fffff4fffffbf9ffdfffffdff7ffd",
  "efffefffffff2ffffcffffff9fdfffffffff0f1fefffffff7f7g27/dffffdg18/7g11/4ffff54fffcfbfff",
  "fbg11/7cg11/8ffffaffffffbg21/cg23/df"]

/-- Packed bitset 56 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask56 : Nat := sunMask% [
  "g50/bfd9g10/efff7fffffffcdg22/dg11/eg17/dg204/cg17/cg50/cffeg20/dg33/eg40/deg11/7ffffe",
  "ffffffbg29/7g11/eg172/bg29/9fffffbffeff9ff7ffffffff9g26/eg11/cfeg222/5g17/dg35/6ffffeg",
  "198/bg18/eg10/dffbffbffeg14/ag11/dg12/affffag32/eg50/eg24/effffeg30/6fffeg13/7g49/7g14",
  "/eg23/7g32/3g14/eg30/bg23/efeg29/eg26/dg12/efeg69/eg27/dfffffdffffffdefffeg12/cg10/dfe",
  "fffffffffeg25/efffeg72/7eg16/eg14/7ff66g41/bffffbg41/3g14/7ff7g66/afffeg43/dg29/dg11/5",
  "g23/5g17/5g40/bg18/eg11/bf9fffff5ff5g42/dfffefffffe7g359/dfffffdg18/dffffdffffffdg23/d",
  "g17/dg75/dg41/dfff7ff7fffffbffffd7g20/dg67/c4g11/9g35/bg60/6f7g15/5fffffffffdfffffcg31",
  "/dfffdfcf7g69/6f7g20/5ffdg15/eg23/dfffffdffff65g10/effffff7g11/eg70/dffffffeg11/cg178/",
  "7g74/bfdfffdfdg41/dg29/dg67/bf9g14/defffefffffffbffffdffffffbg77/7g11/dffffd5fffdg18/7",
  "cg23/bg21/cg23/df"]

/-- Packed bitset 57 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask57 : Nat := sunMask% [
  "g23/bg26/bffdg44/eg17/efffff4ffffffff7ffffffffcg170/eg35/dg56/efffffeg44/eg35/dg29/eff",
  "ffffbfag23/7g17/cg170/bg29/dfffff9fffffbg11/9g20/9g134/bg32/4g27/9fffdg42/5ffffdg25/bg",
  "17/9ffff6ffffeg11/cfdfffdg354/7g22/eg35/eg11/eg25/bg16/eg29/eg35/eg12/bf3fffbg22/7g18/",
  "bg25/eg20/dg23/dg11/dffffffbfbfffffeg50/dg47/dfffff7g23/cg107/eg35/eg14/7ff7ffffefffff",
  "ffff7feffffff7g10/eg151/dffffdg30/dg29/dg11/dg113/bf9fffff5ff7g18/bffffbffffffff8fffdg",
  "28/3g353/7ffffffff5fffffffffdfffddffffffdg13/dfdg17/dfffffffdg28/dg34/dfffffd1g44/dfdg",
  "12/bffffdg21/dg13/dg11/eeg40/d7g11/bg11/bg23/bg10/cg67/dfffd7ffffffff5fd7g30/dfdfdfdff",
  "ff7g14/7ffffffff7g18/dg16/eg29/4g42/dfffffdf7ff6g78/dg22/7g18/dg91/eg17/eg71/6g31/ddg2",
  "0/eg17/bfdffffffdg17/eg11/eg40/d7g34/eg19/dfffffdfffffff9g19/efffffffbg11/9fdg13/eg83/",
  "eg31/bg11/bg21/eg25/"]

/-- Packed bitset 58 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask58 : Nat := sunMask% [
  "g50/bg47/eg17/ag194/eg92/cg23/dg26/eg65/cffffffffeg212/bg29/9fffffbfffffbg11/9g20/9g17",
  "/9g83/dg47/bg49/dg42/5ffffffff6g35/efdffffff6ffffeg17/dg180/ag29/dffbffbffeg14/ag11/df",
  "fffffffbfffbffffag23/bffffffffeg79/eg35/eg54/eg80/3g11/bg14/7g18/bffffdg20/eg29/eg14/d",
  "g11/dg14/eg49/ddg46/dfffffdg11/cg12/cg22/eg29/eg90/eg14/7ff7ffffeg18/7g10/efffffffbfff",
  "fbg41/bg50/ag26/bg18/dffffdg30/dg22/effffffdffffdffffffdg23/dg91/dfffff5ff7g32/cg19/ef",
  "ffffffdffff7g311/dg41/7ffffffff5fffffffffdffffdffffffdg13/dfffffffffdg17/dg27/ddg40/d1",
  "g44/dfdfff7ff7fffffbffffdg21/dg13/dg11/eeg34/dfffffc6g10/c8g53/7g60/dfffd7ffffffffdfd6",
  "g30/dfdfdfdf7ff7g42/dg16/eg29/5g42/dfdfffdf7ff6dg77/dg41/dg13/eg77/eg121/ddg38/bfffffd",
  "fdg39/dg17/bg13/d7g34/eeg30/bg21/efffffffbg11/bg53/dffffdg36/dfffdg19/dg11/9g11/bg21/e",
  "g25/"]

/-- Packed bitset 59 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask59 : Nat := sunMask% [
  "g23/7g26/bfddg14/7fffffffcdg22/dg21/4fcfffffd7g272/cffeg20/dg74/dg24/bg13/dg11/7g188/b",
  "g22/efffefe9fffffbfffffbff7ffffffff9g26/efffff7fffffcfeg175/bffffbg41/1g17/dg12/bg17/8",
  "ffff2dfffefffffffefffeg379/efffeg31/efffeg11/eg25/bg16/7g24/effffeg17/7bg11/effffeg12/",
  "af3ff6ag10/6g11/7g44/eg20/dg35/dg12/efeg17/eg32/dg59/deg16/cg12/eg35/eg53/effffeg11/7f",
  "ffff7efffeg12/eg17/6efffefffffffef7feffffff7g10/efffffffbffffbg36/effffag14/7ff7g24/bg",
  "27/effffffbffffffefffeg12/dg30/dg28/ddg35/dg17/dg35/bffff7g18/eg11/bf9fffff5ff7ffffffa",
  "ffff9g24/efffff9fbg20/3g352/d9g18/9fffd9ffffffdg15/dfbffffb9f9fffffffdfffffffdfffdg59/",
  "dffffff1g46/dfffffffff7fffffffd7g20/dg13/dg12/7g40/d7g11/bg11/bg34/cg67/cfffcfffffdfff",
  "ffdg37/cf7g17/7g17/dfeg24/7g29/4ffdg39/dfffffff7ff6df5ffffffffeg96/cg11/cg35/eg55/eg17",
  "/eg59/7ffffffff7ff6g31/ddg44/dfdg41/dfffffffff9g20/7g54/dg13/9g11/7fffefffefffffffbg11",
  "/9g25/7g32/dg30/efffffefffcfbffffbg11/7eg11/bg11/bg21/eg23/df"]

/-- Packed bitset 60 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask60 : Nat := sunMask% [
  "g50/7f5g15/7fffffefdg11/5fff7f7fffcfdg15/eg13/5g204/cffffffffdfdfffffcg35/dg15/cfceg20",
  "/efff9g19/7g35/dfffff5ffcbffffdffefffffffff5ffffcbfffffffefffffdg21/5g183/7bg23/eff5f7",
  "9fffffbffffffff7ffffffff9g10/ecfffffbffdfffffcffeffffebff4f6g57/6f7g23/7fff6f76g22/76g",
  "16/eg57/7g29/7fd5ffffffff6ffffffffdg16/efffffffffefdfffff44ffffeeg16/dg19/bg23/7g19/7f",
  "7f3fff7fff6f6f3f7g21/7f7f7fbfefffff6f7fffffef7f6f6fffffff7fff7g36/bg35/bffeffaffffffff",
  "effag24/bffffag32/eg37/7g12/effff7f7fffffffef6fffffffffeffeg20/efffffef6effffee7g15/7g",
  "45/7g14/cg56/7ffffffffefffffeg24/bfffffbg25/eg29/efffbg10/dg11/dg14/eg41/dg17/7f7fffff",
  "ffff7f7g12/dff7f77ffdf5fffff7ffffffdffffcg11/cdfffff7ffdfdfffdffdffffefff5f47g22/efbff",
  "fffbffffbffffffff7g29/7ffbg14/7ff3bffffaffffff3ffff6g14/7ff2fffffeg16/7g13/bfffffbffff",
  "bg40/d7ffffffffefceff7ff7ffffdg12/73f7g13/c2ffffea7f6feg19/bfffefdfdg39/dg19/dffffffff",
  "fdg11/5fffff7ffff7g17/eg12/5g17/dg41/dffffeffffffffdfdfffdffcg30/dfcfdg11/efdfffceffff",
  "ffdg23/bg23/7f6g21/3fff73ffffffff7ff3ffeffaffffffbfffff7f7ff7ffffffbfeffaffffff7f6ff6g",
  "10/7fffffffffeg194/dff5f75ffffffff5ff77f7g15/5ffff7ff7f77ffdfffffdffdffffffff7f77fffff",
  "f5g37/7g33/7fff5g12/9g23/bffdfdfff5f51fffffb5f7f57g20/dg14/bg11/bg22/eeg11/7ffffc4ffff",
  "f3ffffc8g10/d5fffff7g34/dg33/7f7fffffff7f7g13/cc5f5f557fdf57ffff54g18/5fff4f7f7fffdfdf",
  "dfdf5fc4g42/bg41/df5ff1ffdff3ffffffbfffffbg19/7fffdfdfff9ffff2fffffbff7ffeg18/bg47/dg2",
  "8/9ffeff9ffffffdg13/eg45/9g22/bffffff7g17/7g35/3ffff6ffffff9g16/edffff7ffffff7g11/bg11",
  "/bg41/dfdfdf7fdfdfffdffdff7fffdg11/3ffff7ffffffdfdfdf9f5fdfffffff5f7fdfffffff5fffdg59/",
  "efffffff3fff73ffff763f7ff3ffffeaffffff7fff77ff7ff3bg15/eg31/9g29/7fff7g13/5fff5g11/4cf",
  "ffff3dg11/9fffef7fff77bg16/e5fffcg25/"]

/-- Packed bitset 61 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask61 : Nat := sunMask% [
  "g100/dg29/dg204/dg10/dfffffdg35/dg17/ceg24/9g65/bffffdg54/5g279/eg222/5g17/dg35/4fffff",
  "eg84/3g11/3g47/7g11/7g40/bg35/bfffffbg11/ag29/ag83/effffff7g59/7g76/cg71/eg24/bg65/bg1",
  "24/dfffff7ffffdg12/dffffcg23/dffffffdg10/c7g22/eg54/bg18/bffffag29/ag154/eg19/bfffefdg",
  "112/eg12/5g215/7ffff7g17/eg29/ag227/dfffff5g11/77g40/dg11/7ffffff5g71/7fffdg48/1fffffb",
  "7fffd7g70/eeg11/7ffffd7g10/dbg52/dg210/1fffff3ffffffbfffffbg34/2fffffbfffffeg18/bg149/",
  "9g22/bg24/7g64/edffff7g18/bg195/efffffff3ffff3fffff73fffffffffeeg18/bg47/9g47/5fffdg11",
  "/dfffffffdg23/bg16/e5fffcg25/"]

/-- Packed bitset 62 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask62 : Nat := sunMask% [
  "g98/cg17/eg218/cg68/cg125/eg27/7g184/bg23/effdff9fffffbg17/9g20/dfffffeffeffffefffcfeg",
  "57/7g29/7ff7g130/d5g53/6g22/dg43/7g23/bfffffff7g33/bfefffff6g11/efffffffff7g40/bg35/bf",
  "ffffbg11/ag24/bffffag83/eg29/eg34/eg63/7g14/eg56/7g45/bg25/eg71/eg97/dg17/cg35/eg29/eg",
  "73/bffffeg26/7ff7g42/bffffbg41/7g58/efffefeg19/bfffeg43/dg29/dg127/dfdfffdffdg32/cg19/",
  "cfffffffdg352/dfffff7ffffffff5g35/dg27/5g75/dg39/dg14/bffffdg21/dg68/5g10/c8g96/7f7g15",
  "/5fdfd5g11/5g30/dfdfffdf7ff7g84/dfdff5g42/dfffffdffff6g78/dg55/eg75/7g17/7g47/9g53/bg4",
  "9/dfdfffdffdffffffdg23/dfdfff9g23/dfffdg67/bg10/7g10/eg19/bg77/7g17/5fffdg19/dg23/bg21",
  "/cg25/"]

/-- Packed bitset 63 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask63 : Nat := sunMask% [
  "g335/dg96/bg65/bffffdg18/bg35/7g279/eg131/eg89/d5g17/dg34/c4g22/dg43/7g23/bg35/7g27/ef",
  "ffffff7g40/bg35/bfffffbg11/ag29/ag83/eg29/eg29/effffeg78/cg65/eg30/bfffffbg59/bg124/dg",
  "10/dg12/dffffcg18/7g11/dffffefffffcg23/eg73/bffffeg29/efffffeg36/bffffbg59/7g18/7g15/e",
  "affffefffffeg19/bfffefdg41/dg47/7ffff7g17/eg12/5g191/7g46/eg12/7ffff7g11/eg227/dfffff7",
  "g11/77g28/7g11/dg18/5g75/dg36/bg10/d9fffffbffffdg36/bg53/7g10/dbg52/dg43/7g17/7ffff7g1",
  "1/7g24/7g16/6g89/5g53/6g78/dg101/9g22/bffffff7g17/7g77/7g23/bg119/7g63/eg18/7g10/eg18/",
  "3bg47/9g29/7g17/7fffdg18/7dg23/bg21/cg25/"]

/-- Packed bitset 64 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask64 : Nat := sunMask% [
  "g74/eg260/dg10/dfffffcg35/dg15/cfceg24/bg55/dfffffdffcbffffdffefffffffff7ffffeg36/7g18",
  "4/bg23/effdff9fffffbg17/9g26/effefffffbffcfeg222/5g17/dg35/6g42/bg47/bfffffffeg41/efff",
  "ffffff7fefffffffff7g40/bg35/bffeffag11/ag29/ag83/eg14/eg11/eg29/eg86/eg71/eg24/bfffffb",
  "g55/efffbg22/dg14/eg97/dg12/dffffcg11/cdg10/dg18/7g22/efbfffffbg65/bffffeffffff3ffffeg",
  "17/eg42/bffffbg41/7g17/7g44/efeg19/bfffefdfdg39/dg29/dg11/5g41/5g17/dg41/dffffefffffff",
  "fdfdg59/ceg98/effag26/effag227/dffdffdg30/dg41/dg75/dg41/dffffff3fffffb7fffd7g20/dg14/",
  "bg34/eeg16/c4g10/eag10/dg41/dg205/dfdff5ffdg39/dfffffdffff6g11/eg98/efffffffffdg59/9g2",
  "2/bg60/bffffeffffffbg22/7g214/efffffffbffffbfffffeg10/eg19/bg47/9g47/5fffdg18/7dg23/bg",
  "17/7fffcg25/"]

/-- Packed bitset 65 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask65 : Nat := sunMask% [
  "ffbbfbffe9fbg10/77fff9f9ffbbffffd9d9ffffcdff3959ff99ffffefefff5fffffafc1ffffffff39dg10",
  "/9dfff2ffbff3ff7ffffffff0fdfff99d7g161/effefeeg17/dg10/ddfffffcffffdfffffdfffffccffdg3",
  "5/cfffffdfffffcfceg20/dfff9ffdfd6f2fffffffff3ffff75ffdfdefafffff7ff7g14/ddff2f5ff4bfdd",
  "fd4f0fffffffff7ffff6ffffffafffffffdfff0f1df7ffffff3fbfffffddf7ffffff9g151/99f9ffb94ag1",
  "0/7bfff5fdff6f7fff737bfff76eff6149ff9fdbffe3f8ff77fffffff8g22/dfffcffcff7fffffcd4fffff",
  "ffff91g10/d9dg145/aff9f9aff9ebg11/31ff1f9ffffff1ff575cfffec4fff60bff9ff2ff3ffbff5f9g12",
  "/3ff77fffffffeffbff2ffff00ff3ff6ff5666ff7fffffdg158/affbfbefabfaffffffbffffb9ff9ffffff",
  "ff9fd9fbeffffcefe9f8ffbbfbffcffeffffffffaff8ffffffcfedfdfffffffff9ffaffffaffddg10/99ff",
  "ffd9fbg14/bbfag18/7ffbffff23ff7ff3736ff766ff7777ffffff2f63e3ffffff2fff66g18/bfffff2f2f",
  "ff2f33f7ffffffaff3ff7fbb7g13/bfbbff6f2bg14/7fffff7f3bff3f77f7ffffffeff7ffbg13/7bf7ff3f",
  "f7fffffffff3f7g12/6f7ff7afbffffff7f7afafff7fbbf7g12/9fbffbaffffbg11/7dfffffef2fffbffff",
  "9cffffddf2ff1ffffffaf6ff3bf7ff3g12/df7ff5g12/cfefffff7ff7efefffff2g21/effffdffffdg11/7",
  "fdffffdeg21/76ffffdfdfff5ffffffdcfff67g10/44ffffffefffdfcffffcdffff7ffff46ffffdg19/bfb",
  "bfb2f2ffaffffff3fffff7ff3ffffffff3f737f7fff776f77f6bffbff3ff773bff3f32f2f62ffffff2fa36",
  "6fffffffffbffff2ff22fbff7ffffffafbbffffb3f3fffffffffbffbffffb3f2bfag15/bfbffffff7f7f77",
  "ffffff7faf62g12/3f7ff77f7f77ffffffbf2b77ffffffbffbff7g13/ef66ff2bffffbbffffffffbffbffc",
  "fddff7f7g18/dg10/5df75ffff74ffff7g14/dfff5f5ff7ffffff4ffdg20/5f5ff7ffffffef5fff5fddfff",
  "fffffdfffffdffdfcg12/3fff739ffbff7f237g12/6ffffffbf99df5f57f4ffffff3fff40g21/9df5f5fff",
  "1fb1f77fd546ff4dff7fbbf3ffffff9g11/7f7f7g13/7fffff6f7fff7f777f6ff7767f776fffffffff7f6f",
  "7f77ff6f7f66fffffffff77fffffffefffffeffffeg12/ef77ff7fff77g15/bfffffbg17/bg10/7bg10/eb",
  "cffffbdfff4bdfff7bg16/6fdg10/bdg15/efcfff4bffffdbdg13/8ff9f9efbdebg12/9ff9f9ffffff9fdd",
  "f9fffffdffb9e9ffffffaffbebbff9ff9f9ff9ffffff8fb9eg13/8ffff99f99ffefffefaff9ffdf99fffff",
  "fffdfd9fffff9f9g26/b37f3f7373ffff55ffffffbffddf1ff3ffff5ff1df1ff7g18/bffbg10/19f77ff55",
  "f7f75dg13/9fdbfffff9f9ff395bg10/73ffffffff33ffff5551ffff46ff31g10/77e4ff53g16/7544ffff",
  "fffffbg10/11f7fffffffff7dfffd557g14/dfffef7fffffffff7fff7fffffff6f777g13/4f776fffdddf4",
  "ff74fffffffcfdfcg22/ddfcf5fff4fd5ffffd54f7f77g14/dfdfffcfddfcafadfag12/5ff5ff6f23ffff5",
  "ff1ffffffcf27f0bf9dfbffffffbfdfff2f2ff3ffffffffafffffffffcffbff1f0ff01f1fff6fc5fe2f23f",
  "f5f91ffffffff9fffffdffbf96g29/7ffdf9g18/cffffdfff9fb4ffff9ffffff4ff9ffffffffcg11/6ffdf",
  "fffffffeff9g14/dffdfffff9f9fff9fbg11/bfffffffff3fffff3f3fffffffff5f2fffdfffffbfcg21/3f",
  "6fffffffff9g11/9f7g15/3f7fffffffffdg10/3d5g16/7ffff777fff755dffffffffbdddffdddffffffff",
  "f55ffff5f55ffffffff37g12/dfff9fffff97ffffd5fffff5ffff9577g12/8f9bf8afb9ebffffffbffffbf",
  "ff9ffefbbff9fd9ffcfffefffffffbf99fbffffecbffdf9afbfefffffff9fb9fdffffff8fffffdg19/dbg2",
  "0/effffd6fff6eg17/d7fff7f7ffffd6fff556fff4fffffdfffffff7ffff76fff4g11/7g13/7ffff56ffff",
  "76fffc6g22/df"]

/-- Packed bitset 66 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask66 : Nat := sunMask% [
  "ffbbfbffe9fbg10/77fff9f9ffbbffffd9d9ffffcdff3959ff99ffffefefff5fffff2fc1ffffffff39dg10",
  "/9dfff2ffbff3ff7ffffffff0fdfff99d7g161/effefeeg17/dg10/ddfffffcffffdfffffdfffffccffdg3",
  "5/cfffffdfffffcfceg20/dfff9ffdfd6f2fffffffff3ffff75ffdfdefafffff7ff7g14/ddff2f5ff4bfdd",
  "fd4f0fffffffff7ffff6ffffffafffffffdfff0f1df7ffffff3f3fffffddf7ffffff9g151/99f9ffb94ag1",
  "0/7bfff5fdff6f7fff737bfff76eff6149ff9fdbffe3f8ff77fffffff8g22/dfff4ffcff7fffffc54fffff",
  "ffff91g10/d9dg145/aff9f9aff9ebffffff7ffff31ff1f9ffffff1ff575cfffec4fff60bff9ff2ff3ffbf",
  "f5f9g12/3ff77fffffffeffbff2ffff00ff3ff6ff5666ff7fffffdg158/affbfbefabfaffffffbffffb9ff",
  "9ffffffff9fd9fbeffffcefe9f8ffbbfbffcffeffffffffaff8ffffffcfedfdfffffffff9ffaffffaffddg",
  "10/99ffffd9fbg14/bbfag18/7ff3ff7f237f7ff3736ff766ff7777ffffff2f6363ffffff2fff66g18/bff",
  "fff2f2fff2f33f7ffffff2ff3ff7fb37g13/bfbbff6f2bg14/7fffff7f33ff3f77f7ffffff6ff7ffbg13/7",
  "3f7ff3ff7fffffffff3f7g12/6f7ff7afbffffff7f7afafff7fb3f7g12/9fbffbaffffbg11/7dfffffef2f",
  "ffbffff9cffffddf2ff1ffffffaf6ff3bf7ff3g12/df7ff5g12/cfefffff7ff7efefffff2g21/effffdfff",
  "fdg11/7fdffffdeg21/76ffffdfdfff5ffffffdcfff67g10/44ffffffefffdfcffffcdffff7ffff46ffffd",
  "g19/bfbbfb2f2ffaffffff3fffff7ff3ffffffff3f737f7fff776f77f6bffbff3ff773bf73f32f2f62ffff",
  "ff2fa366fffffffffbffff2ff22fbff7ffffffafbbffffb3f3fffffffffbffbffffb3f2bfag15/bfbfffff",
  "f7f7f77ffffff7faf62g12/3f7ff77f7f77ffffff3f2b77ffffffbffbff7g13/ef66ff2bff7fbbffffffff",
  "bffbffcfddff7f7g18/dg10/5df75ffff74ffff7g14/dfff5f5ff7ffffff4ffdg20/5f5ff7ffffff6f5fff",
  "5fddffffffffdfffffdffdfcg12/3fff739ffbff7f237g12/6ffffffbf99df5f57f4ffffff3fff40g21/9d",
  "f5f5fff1fb1f77fd546ff45ff7fb3f3ffffff9g11/7f7f7g13/7ff7ff6f7fff7f777f6ff7767f776ffffff",
  "fff7f6f7f77ff6f7f66fffffffff77fffffffefffffeffffeg12/ef77ff7fff77g15/bfffffbg17/bg10/7",
  "bg10/ebcffffbdfff4bdfff7bg16/6fdg10/bdg15/efcfff4bffffdbdg13/8ff9f9efbdebg12/9ff9f9fff",
  "fff9fddf9fffffdffb9e9ffffffaffbebbff9ff9f9ff9ffffff8fb9eg13/8ffff99f99ffefffefaff9ffdf",
  "99ffffffffdfd9fffff9f9g26/b37f3f7373ffff55ffffffbffddf1ff3ffff5ff15f1ff7g18/bffbg10/19",
  "f77ff55f7f75dg13/9fdbfffff9f9ff395bg10/73ffffffff33ffff5551ffff46ff31g10/7764ff53g16/7",
  "544fffffffffbg10/11f7fffffffff7dfffd557g14/dfff6f7fffffffff7fff7fffffff6f777g13/4f776f",
  "ffdddf4ff74fffffffcfdfcg22/ddf4f5fff4f55ffffd54f7f77g14/dfdfffcfddfcafadfag12/5ff5ff6f",
  "23ffff5ff1ffffff4f27f0bf9dfbffffffbfdfff2f2ff3ffffffffafffffffffcffbff1f0ff01f1fff6fc5",
  "fe2f23ff5f91ffffffff9fffffdffbf96g29/7ffdf9g18/4ffffdfff9fb4ffff9ffffff4ff9ffffffffcg1",
  "1/6ffdffffffffeff9g14/dffdfffff9f9fff9fbg11/bfffffffff3fffff3f3fffffffff5f2fffdfffffbf",
  "cg21/3f6fffffffff9g11/9f7g15/3f7fffffffffdg10/3d5g16/7ffff777fff755dffffffffbdddffdddf",
  "ffffffff55ffff5f55ffffffff37g12/dfff1fffff17ffffd5fffff5ffff9577g12/8f9bf8afb9ebffffff",
  "bffffbfff9ffefbbff9fd9ffcfffefffffffbf99fbffffecbffdf9afbfefffffff9fb9fdffffff8fffffdg",
  "19/dbg20/effffd6fff6eg17/d7fff7f7ffffd6fff556fff4fffffdfffffff7ffff76fff4g11/7g13/7fff",
  "f56ffff76fffc6g22/df"]

/-- Packed bitset 67 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask67 : Nat := sunMask% [
  "ffbffbffeg13/7g30/bg10/eg11/d1g10/dg11/dg12/7ffffffff8fdg171/effeg35/dg10/dfffffccg50/",
  "cfceg20/dffffffffdefbg47/dfffffdffcbffffd4fbfffffffff7ffffeg14/dfffdg11/3g17/9g151/9ff",
  "bffbf7eg10/7bg23/efffffbffbffbg17/8g26/dffdffffffffdf6g174/9g17/bg24/effff7g17/dg30/ef",
  "fff1dg11/eg313/bg39/7fff66g14/efebffffff2g23/bfffff7fafff7ffff7ffffffafffff7fff7g13/bf",
  "bfff7fbg21/7g17/eg25/bg27/6g17/afafff7g17/bfbfffeg23/eg29/bfeffbbg22/5g12/efefffffffff",
  "efefffffag43/7g30/7g18/efffeg11/efffffffefffffeg10/7g179/b3feg39/7fafe3g12/bfffff7fff7",
  "7ffffffffeff7ffffffbfffff7g13/ef6fffag15/bfffffcfdg39/dffff7g24/dfdff7ffffffdg25/dff7g",
  "12/dg73/9fdfffdg37/dg15/df4fffcg51/6g17/7fffeg23/76g18/efffffeg17/efffff7fff7g71/dfffd",
  "fdg21/eg13/dg21/cfffffffdg13/afffffefbg41/bfffffffffbg11/9fbfffffffffdg17/cg11/eg11/dg",
  "22/dg40/77ffffffbfffdfbg10/ddffff7g18/bg13/dff77fff5f7fffdg13/9fdg11/bf7g11/7g23/6eg16",
  "/ecg44/dff7g10/dfffff5g157/efffffafbffeg18/7g17/efbff2bfbffbffffffbfffff3fbg21/effffff",
  "fbff77fffffeffffe6fbfff7g17/dg71/5g23/cg23/eg76/6g35/6g62/bf7g65/77g26/bg25/7g162/d6ff",
  "f7eg30/6fff756fffeg23/6g25/7ffff57fffffefffeeg24/"]

/-- Packed bitset 68 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask68 : Nat := sunMask% [
  "g46/cfffbf59g14/5fffffffc9ffffffff3fdg11/dg21/4fdfffdfd7g203/eg10/dfffffdfffdg47/cfceg",
  "20/dg26/7g44/dffdg24/bg13/dg20/7ffffffbg159/7g11/7bg10/7g11/6fffef69ff9ffbfffffbff7fff",
  "fffff9g26/efffff7fffffcf6fffffffffdg170/bg11/3g29/1bfffffbg10/dg12/bg17/affff2dg11/eg3",
  "57/76ffff77g11/7ffffffefffeg31/eg21/7g61/eg19/7ff7g30/ef7ff7ag10/7eg10/7g42/efeg20/dff",
  "ffffbg28/dg12/efefffffffffefefffffeg92/dcg16/cg12/effffedg81/77effffeg11/7fffff7ffff6g",
  "11/6eg17/6eg11/eg10/7g23/bg38/eff3g14/7ff7g12/bfbfffffffffbg22/7ff6g63/dffff7g20/dfffd",
  "g35/df5g11/7fffdfdg33/bfff7g24/7ffffffbf9fffff5ff7ffffffbfffedg30/9g13/4ffffffff7g350/",
  "bff9ffffffbffffbffffff9ffff9ffffffdg17/bffffb9f9g15/dg63/5g63/5fffffff5g21/dg13/5g11/7",
  "7g22/66g17/7g58/dfffff77g34/7fffffffefff7g13/cfffffffffdfffff5g11/cg25/cf7fffcfdffffff",
  "f5fff7g17/dg33/eg22/4g14/dfffeg23/dfffffff7ff6df5ffffffffeefffffdfdg87/cg11/dg11/dg23/",
  "eg76/3g35/eg41/7g22/dg45/dfdfffffffff5fffffff5dffffffff7g13/dfffffffff9fffffdg13/77g30",
  "0/"]

/-- Packed bitset 69 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask69 : Nat := sunMask% [
  "g52/59g10/efff7fffffffc1g10/dg11/dg21/0fdfffffdg204/dffffdfffffdfffffccg50/cfceg20/dg3",
  "3/eg25/dg14/d6g11/7ffffeg14/dfffdfbfffffffff3fbg175/7bg10/7bg23/eff6f69ff9ffbffefffff7",
  "ffffffff9g26/cffeff7fffffcf6g180/bg11/bg29/1g17/dg35/2g191/bg11/bg18/eg10/dffbffbg17/a",
  "g11/dg12/effffag14/bg67/7effff7g11/efffffff6g29/7fffff6g17/7fff7g19/7g23/7f7g15/eg19/7",
  "ff7g30/6f7ff7g12/ag29/bg23/eg31/eg26/dg12/efefffffffffefefffffeg43/7fffffffeg27/dfffff",
  "5ffffffdefffeg11/cdffffffefffdfeg16/7ffffdg72/eg18/effffeg11/eg17/eeg11/eg29/3ffffbg36",
  "/7ffff2g14/7ff77ffff7g18/bfffff7g16/7ffag15/bg47/5ffff7g24/5ffff7ffffff5g23/5f5g11/7ff",
  "f5g40/bg23/effffffff9fffffdffcg44/bg11/cg356/dffbff9g11/bffffff9ffff9ffffffdg22/bdf9g1",
  "5/dg63/77g10/dfffffffff7ff5fffff7g32/7fff7fff5f7f7fdg15/dg13/7g11/7g23/66g16/e4g22/5dg",
  "34/dfffff7g35/7fffffff6f7f7g13/4f7f6fffdfdfffff5g37/cf5g11/df5f7f7g51/6f7g15/df7ff4ffd",
  "g15/6g23/cfffffdffff65f5fff6ffffe6fffff5g89/eg11/4g11/eg23/eg112/eg104/bg17/7ffffffff7",
  "g26/bfffffbg39/bg35/cfffefffffffbf9g14/defffefffffffdffffdffffff9g25/dg27/7fff7g31/6ff",
  "f756fff4g19/6fff5g37/6fffcg23/df"]

/-- Packed bitset 70 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask70 : Nat := sunMask% [
  "g27/9f9fffbfffff9d9g14/99g10/5fffffffd1fffffffffddg10/ddfff2g17/0fffffd9dg165/efeg18/d",
  "g11/dg16/dfffffdfffdg35/cg11/cfcg21/dg11/3fffffffff3ffff7dffdfdffffffff7g29/ddff5g31/d",
  "fffdf7fffffffff7fffffffddf7g164/bf4g11/7bfff5fdffff7fff73fbfff77fffe3fbff9fdbfffbffff7",
  "7fffffff9g22/dfffcfffff7fffffcf4fffffffffd5g10/ddg169/35ffbffffffffdffdfdcffffe6ffff6f",
  "ff9fffffbfffff5fdg15/7g14/effff3dff3ff6ff7fe6ff7fffffdg344/6fff66fffff7ffffffbg11/6fff",
  "7g25/6g20/7ff7fff7g21/ag15/7fffff7ffbff7f77g11/7ffbg13/7g18/3g14/6f7g12/7ffefbfff7ffbg",
  "38/dfffffeg11/dg10/bffffffbg28/dg12/cfefffffffffefefffffbg45/dffffdg41/dcg16/cg12/cg16",
  "/eg176/2g18/bfbffffff7fff7fffffff7fefe3g12/7f7ff77fff7fffffffff3bg14/7g19/6bfffffbg11/",
  "bg10/7g29/5dffdffff7g20/dfffdffff7fffffffffdg22/5g11/5fffdfddffffffffdg29/9ffbg19/6fff",
  "fffbf99dfffdfffffffff3fff44g21/ddfdfdfffdff9g14/7ffbf7ffffff9g188/bg17/bdffffbdg35/dg2",
  "2/bffffffdg49/9fdffbffffffffbffbffffffbffbffffffff9g13/bg15/efffffffbbg11/9ffdffdg47/b",
  "ff3f737bffff5fffffffbfffffbffbffff5ff7fffff7g32/5bff7ff75f7f77dg13/9fdbg10/3f5g11/77ff",
  "fffffff3g12/4efff7g16/7g41/11g11/7dfffd557g30/7fff7fffffff6fff7g13/6fffffffdfffffffdff",
  "fffffdfffcg25/cfdfffdfdfffffff5f7f7g15/dfdg11/ag15/7ff7ff7ff3g16/a7f2bfbffbg12/3g31/2f",
  "f3ffbfff7fe7fe7fa3ff7ffbg53/dg32/4g23/dg14/dg29/dg41/3g13/6g35/eg21/9g17/bf7fffffffffd",
  "g10/bfdg22/77fff755dg14/dddfffffffffddffffff55ffffffff3g13/dfffffffff97ffffd7g11/577g3",
  "00/"]

/-- Packed bitset 71 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask71 : Nat := sunMask% [
  "544c47f9fa88110880f8f81413995136ab22f108005018f5ffffff11191190199074480015d9f1100ff118",
  "2901ffffff5ffc42100a041f195fbfaaaf988888989888105801111f1f66ff66f5ff6445ffc6ffff5611ff",
  "5164ff0000ff0060ff0f20ff0011ff1110ff1024ff0004ffff40fff109ff00ffffff7aff2200ff0f11ff1f",
  "aefff9bbffbb00ff0080ff0011ff3f5d575ff72223f58281f63233dddfdd248301042221cd9a8d7513f115",
  "5f11141271e4474704eef1040ff12e22ffffffff5ff603040201555fdfac8a89aeeaabfd03010602011713",
  "1f5d5575f911f1fffffffd1f119999dd1d91111931115931153911f11931151911153f711f19d3f1391ff1",
  "1f3351ffffff59f593f9111f1d511ffd9f99999999191113199911f9191feeeeeff9999b9d888ff88a9b9f",
  "99db8c899baaaeabc8988fac888bdddddf9898bba8fc8bffffff888ffb88a88bffffffd8fc8bcf888bffff",
  "ffac9f8b888c8b98888bc8888bbbbfbf444ff4f54f64898f9cf01f103b3f7b048f00080f08581f05644f54",
  "f11f19501ff0204fc000dff0008fff0f2f00ffffffd8ff8bf02f00f11f1fadffcf888f88100f80100f2011",
  "1f9g145/4cf464f91131f998e9fc1030591171fc81f04ff4644c546d6880205d75f5f81130e8c8e8d9d1f1",
  "484ff1593131g12/e900205d557fec8ca8c98aa8580060ffffff7b333ff67666f55444f554e6f111f0fb73",
  "73f59f00f41000f05005f11913f11511f23a32f05000f1d1f1f0fff1f9f999fffffff8f422f45444f1113f",
  "fcf888f9f888f81009f09000f5555f6f6ff6ff67f66f67f6ff33fa3f33fb3fa3f2ffffffefbbff2f23f37f",
  "77ff3ffff62f63f26fe3f22f2ff32f23f2g18/3f7bffbfbbfbafabfa2ff3f62f33f27f77ff544646f10280",
  "0102f8f20214f11359048ff02af2e2401205282a00113331323232ffffff00c3ff010ff15c6644ffffff58",
  "f6f2000a40fffffffd9b9b88fa88888a886f464411131f6666eef10188a98889f000f831f1d92499882000",
  "a960348df01088311f993fff9828408833d1f9700ff92f28afffffff78f48affffff31f99ffc8888a88f88",
  "20f0f82010a831119fcccfccffffcdfffffffc8f989d9fdfccffccffffffdd9f9dfccf8affffff9c9f98ff",
  "ffffcdcffc8c8ff99caf88g12/cccfccbf9f9fae8f88fddf998c8f8b8cffaa9d9f9f4444f4f54cf44554f4",
  "f444fc555ff5cccdfc6444f54554f564c5f45575f555f4f47d75f544cff4644fff6c64f4ffffff7cf4f644",
  "44f47777ffedccfcfcccfd6666f64544fc7777ff464444f100002322a2f98898151351fffffff44220c010",
  "05fc46451115111218116c4444f0c0f1000fff082000ffffff58f50351191111915fffffff8a8888002880",
  "88888811111f4445f4f100800100c0f88898111151ffffff44c5c440100f64cf46331311101010214f0050",
  "c0f0000ff12ff000ffffff7af62200f21031111fac888aa88888f0100f11119115111fc444f4f988f8a100",
  "f0f002f0ffffff8481f0f2a2f2c214f5a88af8d113f1ffffffa8caff90c0f0888ff98cf0f8ffffffd8f4f6",
  "a2f2f29113ffbc89f8f888f8c444f4ff00f09111fff666ffffffff9140f1ffffff1171f115f1f1ff42f1f2",
  "72f73151f111d1f1df54f57c44f511c0f198cffb1860f1ffffff58f4f39f40f91951ffbcc8f998f8f91070",
  "f31040f11151ff555444ff0f00ffffffff009f151171048900f40100c41015f400201535111f101026f000",
  "44c0ff040ff1g12/5cf4f2040000f5555facc8a88cb8f8040480ffffff17131fdcfccdfdfccc99f999fcfa",
  "9899f9d99df999dffcccd8f88dfcfcccf9f9d998f898f9f99998f8f898fff998ff98fffffffafeaa9ff89f",
  "ffffffbcf88fdaf888ffffff98f88899fb9ffcccecfffffffd88a8f999bffbbbfb9db9b98888acce98bdb8",
  "88a9fd99b9ffffffecdeec8cc8f8fccffd88ffa8ffffffd8fcaa8c89a89999bfbc8fe889f8a988f8a88888",
  "a8bfbbbf6444f6ff40f0014480f2e2f21f71f104e10000400042500fffffff115115105f1020440200c4f0",
  "c4fff1086000ffffff7cf44f24f00013511feccccc88c888004880544c4619511f5f5557ff45c40f01c4ff",
  "6554df99dd0f8185ffffffcf51f5af21045ff1155f55743ff195ffffff8f8fff2f2f26ffffff5ff517ffff",
  "ff1f111fbf8b8f8f898c0f01340f1504ff55ff654444f1515101f0c0ff50501151d12fe36281404ff9d9cf",
  "2140f0115179g12/09c0f081fff10d6041fffffffbf6f201cf4053515faff8ca99c8c831405245445411d9",
  "ff5c44c6f1111331088affffff1111d314a102ffffff501f073400f2ffffff12f01230400f13d1f354cff7",
  "182102ffffff58f403f0280211f11ffc888ad8888a3020125444f6f99d9fcceeddf9ac88cdecccf8a898b9",
  "b9f98dff88a8a888cfbf8da8a88899b999d8bc9faaeeea88f8fc88aff988a888fffffff8ff8a8fa8f999b9",
  "9g19/8ca8e899b9ff6d44cff900002b26a2f84412ffffffec89f82ef222681085ffffff7d5d55383f10fff",
  "fff28c0f0290ff1282000fffffffaf40228f04639111fffffffa888f828200038000039111f455446f110f",
  "0013080f1101f3333f337b373111151411ff5ff1f0011111111101021504001d0f8451fff093003ffffff5",
  "9ff0245f44419515fbd999bf99888111111f1100f111fff4544f4f10000c5f080f00090111951048500888",
  "8a8c0f41521f1f111199110101120f00013f1f1002ff9c8aa88ffffffd8f42200f00011111fac888888888",
  "81010000ff00037333g145/"]

/-- Packed bitset 72 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask72 : Nat := sunMask% [
  "544c44f9f888110880f0f81011195136ab221008005018f5ffffff11191110181030480011d9f1100ff118",
  "2800ffffff5ffc021008001f191fbeaaaa98888898888810080011191f66ff66f5ff4445ffc4ffff1011ff",
  "5104ff0000ff0040ff0520ff0011ff1110ff1020ff0000ffff00fff108ff00ffffff7aff2200ff0f11ff1f",
  "acfff8bbffbb00ff0000ff0011ff1f555755f72223f50281f62233dddfdd048301040201cc9a8d3513f115",
  "131114121164464504c2f1040ff12e22f3ffffff5cf60304020155575fac8a89aeaaabf402010402011513",
  "1f5d5555f911f1fffffff91f119999d91d91111911115911153911f119111119111139511f19d1f1191ff1",
  "193111ffffff59f51319111f19111fbd999999999919111119111119111feeeeeff9999b89888bf8889b99",
  "99db8c898baaaaabc8988fa8888bdddddf98989ba8c88bffffff888ffb88a88bffffffd8fc8b8f888bffff",
  "ffac8f8b88888b88888b88888bbbbbbf444ff4f54f44898f88f00f10333f73048f00000f00401f05644f44",
  "111f11101ff0204f0000cff0000fff0f2f00ffffffd8ff8af00f00111f1facff8f888f88000f00000f0011",
  "1f1g145/4cf464f91131c988a8f800305911714c81f04cf4644c54656800205d5575581030e8c8a859d1f1",
  "480ff1593131g12/4800205d557fec88a8c888a8480020ffffff7b333ff67666f55444f554c4f010f0f333",
  "73f49f00f01000f01005f11111f11111f23232f05000f1d1f1f0fff1f9b999fffffff8f402f45444f1111f",
  "fc9888f89888f01000f01000f5555f6f67f6ff67f66f67f6ff23f23f33f32fa3f2ffffffefbbff2f23f27f",
  "77f73f33f22f63f22fe3f22f2ff32f23f2g18/3f33ffbfbbfbafabfa2ff3f22f23f27f77ff444644f10200",
  "0102f0f002101113510483f022f222401205200200111311323232ffffff00c2ff000ff14c6644ffffff58",
  "f6f2000200ffffffbd9b9988fa88888a884f464411131f6666eef10088a98888f0009831f1d92481882000",
  "8860108d200088311f993fff9820408831d1f9200ff92f208fffffff78f48affffff31f19fac8888a88f88",
  "20f0f820008831119fcccfccfdcfccfffffffc8f989d9fd9cccfccffffffdd9f9dac8f88ffffff9c9f98ff",
  "ffff8ccff88c8ff98caf88g12/cccfcc9d9f9fac8f889d9f998c8f888cff889d9f9f4444f4f544f44544f4",
  "f444f45555f5cccdfc4444f44454f56444f45555f55454f47555f544cff4444ff54c64f4ffffff5cf4f644",
  "44f47777ffecccfcccccfc6666f64444f47777ff444444f100002322a2f88898111151fffffff000004010",
  "05644444111111101010644444f0c0f0000fff082000ffffff58f40211111111111fffffff888888000000",
  "88888811111f4444f4f10000010080f88898111151ffffff444444401005644f44111111101010204f0000",
  "c0f0000ff10ff000ffffff7af62200f00011111fac8888888888f0000f11111111111fc444f4f988f88100",
  "f0f000f0ffffff8481f0a222f2c010f5a888f89111f1ffffffa8c8ff80c0f0888ff988f0f0ffffffd8f4f2",
  "a2f2f29111ffac88f88888f8c444f48f00f09111ff7666f7ffffff1140f1ffffff1151f114c1f11f40f172",
  "72f73151f11151f15f54f57444f510c0f198cff91860f1ffffff58f4f31f40f11151ffbcc8f998c8f91040",
  "f11040f11151ff444444f50f00fffffff4001f151151048100f400004410052400001511111f101024f000",
  "04c0ff040ff1g12/5cf4f204000055555fac88888c88f8040000ffffff15111fdcfcccfdfccc99f999f8f8",
  "9899f9d99df999dcfcccd8f88dfcfccc99f99998f898b9f99998f8f898fff998ff88fffffffafeaa9ff88f",
  "ffffffbcf88f98f888ffffff98f88899f99fccccecffffff8988a8f999b9bbbbfb9d99b98888a8c898ada8",
  "88a89999b9ffffffecccec88c8f8cccffd88afa8ffffffd8fcaa8888a89999bfac8fa888f8a888f8a88888",
  "a8bbbbbf4444f4f140f0014080f262321f515104c100004000405005ffffff115111105f1020400000c0f0",
  "00fff1086000ffffff5cf44600f00011511feccccc88c88800400044444411511f5f5555ff45440f0184ff",
  "45549f99dd0f8104ffffff4f11f52f01041ff1155f55543f5115ffffff8f8ffd2f2326ffffff5ff506ffff",
  "ff1f111faf898c8f898c0f01040f01045f555f454444f1515101f0c0ff405011515127e36201404fc9d8cd",
  "2140f0115151g12/01c0f001fff1096040ffffff7bf662014f4011515fadc8c889c8c80140404544441151",
  "5f544446f11113110082ffffff111153148102ffffff501f073000f2ffffff10f01230400f11d1f3544ff7",
  "182002ffffff58f40210000211f11fbc888a98888a1000025444f699999fccecccf9a888cdecccf8a89899",
  "b9d98ca98888a888cfbf8da8a88899b99998b89faaeaaa88e8f888aff988a888ffffffd8fc8a8fa8f899b9",
  "9g19/88a88899b99f6c444ff900002b22a2f80010ffffffac89f82af222681005ffffff7d5555381f10fff",
  "fff28c0f0280ff1282000ffffff78f40228f00039111fffffffa888f828000028000039111f455444f110f",
  "0011080f1101f33337337b333111111411ff52f1f0011111111101021500001d0f0011fff093000ffffff5",
  "9ff0245544411111fbd9999899888111111f1100f111fff4444f4f1000001f080f00010111151048100888",
  "88840f00520f0f011111110101020f00011d1f1000ff188a888ffffff58f40200f00011111fac888888888",
  "80000000ff00033333g145/"]

/-- Packed bitset 73 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask73 : Nat := sunMask% [
  "544c47f9fa88110880f0f81413195136ab22f108005018f5ffffff11191110191030480011d9f1100ff118",
  "2901ffffff5ffc42100a041f195fbfaaaf988888989888101801111f1f66ff66f5ff6445ffc6ffff5611ff",
  "5124ff0000ff0060ff0f20ff0011ff1110ff1020ff0000ffff00fff109ff00ffffff7aff2200ff0f11ff1f",
  "aefff9bbffbb00ff0000ff0011ff3f55575ff72223f50281f63233dddfdd248301042221cd9a8d3513f115",
  "1f1114127164474704e6f1040ff12e22ffffffff5ff603040201555f5fac8a89aeaaabf503010602011713",
  "1f5d5575f911f1fffffff91f119999dd1d91111931115931153911f11931151911153f711f19d3f1391ff1",
  "1b3351ffffff59f513f9111f19111ffd9f99999999191113191111f9111feeeeeff9999b99888ff88a9b9f",
  "99db8c899baaaeabc8988fa8888bdddddf9898bba8fc8bffffff888ffb88a88bffffffd8fc8b8f888bffff",
  "ffac9f8b888c8b98888b88888bbbbfbf444ff4f54f64898f9cf01f10333f73048f00000f00501f05644f54",
  "f11f11101ff0204f4000dff0000fff0f2f00ffffffd8ff8bf02f00f11f1fadffcf888f88100f00100f2011",
  "1f1g145/4cf464f91131f998e9f81030591171fc81f04ff4644c54656800205d7575f81130e8c8e859d1f1",
  "480ff1593131g12/6900205d557fec8ca8c98aa8580060ffffff7b333ff67666f55444f554e6f111f0f333",
  "73f59f00f01000f01005f11113f11511f23232f05000f1d1f1f0fff1f9b999fffffff8f422f45444f1113f",
  "fcb888f9f888f01001f01000f5555f6f6ff6ff67f66f67f6ff33f23f33f33fa3f2ffffffefbbff2f23f37f",
  "77f73ffff62f63f22fe3f22f2ff32f23f2g18/3f33ffbfbbfbafabfa2ff3f62f33f27f77ff544646f10200",
  "0102f0f20214f11351048ff022f262401205202200113331323232ffffff00c3ff010ff15c6644ffffff58",
  "f6f2000240fffffffd9b9b88fa88888a886f464411131f6666eef10188a98889f000f831f1d92491882000",
  "a960348df01088311f993fff9820408833d1f9300ff92f20afffffff78f48affffff31f19ffc8888a88f88",
  "20f0f82010a831119fcccfccffffcdfffffffc8f989d9fdfccffccffffffdd9f9dfc8f8affffff9c9f98ff",
  "ffffcdcffc8c8ff99caf88g12/cccfccbf9f9fae8f88fd9f998c8f8b8cffaa9d9f9f4444f4f544f44554f4",
  "f444f4555ff5cccdfc6444f54554f56445f45575f555f4f47575f544cff4644fff6c64f4ffffff7cf4f644",
  "44f47777ffedccfcfcccfd6666f64544f47777ff464444f100002322a2f98898111351fffffff002204010",
  "05f44645111511121011644444f0c0f1000fff082000ffffff58f50311111111115fffffff8a8888002000",
  "88888811111f4445f4f100000100c0f88898111151ffffff44454440100f644f46331311101010214f0010",
  "c0f0000ff12ff000ffffff7af62200f21031111fac888aa88888f0100f11111111111fc444f4f988f8a100",
  "f0f002f0ffffff8481f0f222f2c214f5a88af89113f1ffffffa8caff90c0f0888ff988f0f0ffffffd8f4f6",
  "a2f2f29113ffbc89f8f888f8c444f4ff00f09111ff7666f7ffffff1140f1ffffff1171f115f1f1ff42f172",
  "72f73151f11151f15f54f57444f511c0f198cffb1860f1ffffff58f4f31f40f11151ffbcc8f998f8f91070",
  "f31040f11151ff555444ff0f00ffffffff001f151171048100f40100441015f400201535111f101026f000",
  "04c0ff040ff1g12/5cf4f2040000f5555fac88a88cb8f8040400ffffff17131fdcfccdfdfccc99f999f8fa",
  "9899f9d99df999dffcccd8f88dfcfcccf9f9d998f898b9f99998f8f898fff998ff98fffffffafeaa9ff89f",
  "ffffffbcf88f9af888ffffff98f88899fb9ffcccecfffffff988a8f999bfbbbbfb9db9b98888acca98bdb8",
  "88a9b999b9ffffffecdeec88c8f8fccffd88ffa8ffffffd8fcaa8889a89999bfbc8fe889f8a988f8a88888",
  "a8bfbbbf6444f6ff40f0014480f262f21f717104e10000400042500fffffff115115105f1020440200c4f0",
  "00fff1086000ffffff7cf44f20f00013511feccccc88c88800400054444611511f5f5557ff45440f01c4ff",
  "65549f99dd0f8105ffffff4f11f52f21041ff1155f55743ff115ffffff8f8fff2f2f26ffffff5ff517ffff",
  "ff1f111fbf8b8f8f898c0f01340f1504ff55ff654444f1515101f0c0ff505011515127e36201404ff9d9cf",
  "2140f0115171g12/01c0f001fff1096041fffffffbf6f2014f4013515faff8ca99c8c83140524544541151",
  "ff544446f11113310082ffffff11115314a102ffffff501f073000f2ffffff12f01230400f13d1f3544ff7",
  "182102ffffff58f403f0200211f11fbc888a98888a3020125444f6f99d9fcceeddf9a888cdecccf8a898b9",
  "b9f98dff88a8a888cfbf8da8a88899b99998bc9faaeeea88f8fc88aff988a888fffffff8ff8a8fa8f999b9",
  "9g19/88a8e899b9ff6d444ff900002b26a2f80412ffffffac89f82af222681005ffffff7d5555383f10fff",
  "fff28c0f0290ff1282000ffffff7af40228f04639111fffffffa888f828200038000039111f455446f110f",
  "0013080f1101f33337337b373111151411ff5ff1f0011111111101021504001d0f0011fff093003ffffff5",
  "9ff0245f44411115fbd999bf99888111111f1100f111fff4544f4f1000001f080f00010111151048500888",
  "8a840f41521f1f111111110101120f00013f1f1002ff188aa88ffffff58f42200f00011111fac888888888",
  "81010000ff00033333g145/"]

/-- Packed bitset 74 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask74 : Nat := sunMask% [
  "f7fff7fbffbff3g11/3bbf3fffffff3ffb7f7fff7g13/bfffff7fff7fffff7f3bff7fbffb3g11/bfffffff",
  "fbfffffffbffffffffbbbfffffbb3g150/7fff7ff7ffaff7fffff7ff33g10/ef37ff73g11/bg12/effff73",
  "ffff726fff3feg20/bfffffffefffebg10/67ffffff37ff3ffffffffbf3g15/bbfffffffff3ffb73ffffff",
  "bbbfffffffffbbfbffbff33f3ffffb3bbffbfff7f3g13/bb3bfffff3g14/bb777fffffffbfbg147/6eff6f",
  "7efefabfffff7bf33g12/7bfffbfffffffeeffefffffffafffa2fefe7bffff3aabg23/bfb3fbbfbfefffef",
  "fffffffeeff63faff233ffbg290/6ff7ff7f7eff7ffffffbffffff373ffffeff7fb33fffffffffbfbfffff",
  "ffafbfef3f3a6fffff3f3fffbfbffbbfffffffaffbafffffffbfffffeffaafffffffbb36fffb322f7f7g11",
  "/7g14/bff3fbfffffeg12/bffbfbg12/6ff3f6ffffffag10/2g39/bfe2ff3f2ffffff77f77ff3a3affbfff",
  "ff7ff37fbbbfbfffffeg13/bbfbbg18/7fefff7fbff3ffe7effffffffbfffb7bbbf3ffffffffbffbffffff",
  "fbabee7fe76677f77feeefffffabafafffafffbffbbffbfbffffefffffbffffffffeffeg13/afebafbffff",
  "bffbffbffffaffffffffeffbbg13/eafabffffffbefbg14/efeffeffffeg11/bfffbfffffffeeg14/effag",
  "11/bffffffeffffebfbffbffefaag20/bfffffafaeffffffafafefafffaabfffbf76effff7efff77g11/7f",
  "ffffffffef7g11/efffeg11/e7fffffffeffefffffffeeg22/7ffffffeffeffffff76efff7feffe77fffff",
  "7ff7fffffbff7ffbfffffbff7f37bfffffff7fbfff7fff7g29/bf7ffffffffb3g10/bfffffb3g19/7fbf7f",
  "ffbfbfff3ff77fffffbf3g10/bffbfbf373ffffff77fffff7f7g26/7ffff377fff7ffffb3g12/7bf3b3g10",
  "/bbfffffffbb37f3ff3f3f7f77feeeffefbfbfff3fffffffffbg19/7f7f7aaabfag13/affffffeff2aabff",
  "bfff7fag13/bf3f3f3bfffffeffafffffffff7f7ffe3ffbbf3fff7f7ffffffffb3g10/b3f3f7fffffffffb",
  "f7f7f7f7g18/7fe7ffffffffbafffffffff7fffffffafffffffbfffbfffffeefffffffff36fbf73ff3f733",
  "f7fff7ff6eg16/bff7ff73ffffeef7fff3f7fff7feffabg13/eff26fffffff6fff3g17/affffbffffffffe",
  "fffafffffff6ffe7fffffff7ff7ffeffeg20/bfffbg19/effefffffffbafbfbfbffbfbffffbfffffffafff",
  "bfffffffaffbbg30/bfffbbbbffbg17/afffbfbg26/aababg13/effefbfeffefefffffaffag16/bbbfbbff",
  "ffeafeafffffffeffeebfebeeffffff66f7f6ffffff2bg13/3fbfffffef7fbf3f7g16/bbffff33fff7ffff",
  "faeefffbfbf7f3fffffffeffff7ff7f3ffffffeefffeffffff22fbf67ffff6fbfbg147/7f76ff3f3ff67ff",
  "efffff7ffbfbffffffefb3fb7ffffffffbfbg20/2fefffa3ffffffe7eg13/7bfffff3ff7fefffefffffff3",
  "be77f6fe77ff7fffffeefffffffffbbffafffffffbfbbfbg18/beabfaffffffbffffebaebffbffffbfefff",
  "ffbafaafffffffaffbffffffffbffbffeafafffffffbefbfeffeffeg16/eg13/bffbfbg10/bfffffffbffb",
  "aag12/afffeebg27/bafffbfbffffbg19/efffeffffbff7fffffffffbf2bffffffff7g13/bfffbg20/bg10",
  "/ag24/ag11/bff3g13/aabg10/bffbfffffffffbfff77g10/b3g10/73ff73ffffffffbfbbg12/37ff77fff",
  "ffbf7bffffbbfbffffffffbffbg15/bfbfffffff77ff77ffbfbg295/"]

/-- Packed bitset 75 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask75 : Nat := sunMask% [
  "f7fff7fbffbff3g11/3bbf3fffffff3ffb7f7fff7g13/bfffff7fff7fffff7f3bff7fbffb3g11/bfffffff",
  "fbfffffffbffffffffbbbfffffbb3g150/7fff7ff7ffaff7fffff7ff33g10/ef37ff73g11/bg12/e7fff73",
  "ffff726fff3feg16/7fffbfffffffefffebg10/67ffffff37ff3ffffffffbf3g15/bbfffffffff3ffb73ff",
  "f7ffbbbfffffffffbbfbff3ff33f3ffff33bbff3fff7f3g13/bb3bfffff3g14/bb777fffffffbfbg146/76",
  "eff6f7efefabfffff7bf33g12/7bfffbfffffffeeffefffffffafffa2fefe73ffff3aabg23/bfb3fbbfbfe",
  "fffeffffffff6eff63faff233ffbg290/6f77ff7f7eff7ffffffbffffff373ffffeff7fb33fffffffffbfb",
  "fffffffafbfef3f326fffff3f3fff3fbffbbfffffffaffbafffffff3fffffeffaafffffffbb36fffb322f7",
  "f77g10/7g14/bff3fbfffffeg12/bffbfbg12/6ff3f6ffffff2g10/2g39/bfe2ff3f2ffffff77f77ff3a3a",
  "ffbfffff7ff37fbbbfbfffffeg13/bbfbbg18/7fefff7fbff3ffe7effffffffbfffb7bbbf3ffffffffbffb",
  "fffffffbabee7fe76677f77feeefffffabafafffafffbffbbffbfbffffefffffbffffffffeffeg13/afeba",
  "fbffffbffbffbffffaffffffffeffbbg13/eafabffffffbefbg14/efeffeffffeg11/bfbfbfffffffeeg14",
  "/effag11/bffffffeffffebfbffbffefaag20/bfffffafaeffffffafafefafffaabfffbf76effff7efff77",
  "g11/7fffffffffef7g11/efffeg11/e7fffff7feffefffffffeeg22/7ffffffeffeffffff76efff7feffe7",
  "7fffff7f77fffffbff7ffbfffffbff7f373fffffff7fbfff7fff7g29/bf7fffffff7b3g10/bfffffb3f7g1",
  "7/7fbf7fffbfbfff3ff77fffff3f3g10/bffbf3f373ffffff77fffff7f7g26/7ffff377fff7ffffb3g12/7",
  "bf3b3g10/bbfffffff3b37f3ff3f3f7f77feeeffefbfbfff3fffffffffbg19/7f7f7aaabfag13/affffffe",
  "ff2aabffbfff7fag13/bf3f3f3bfffffeffafffffff7f7f7ffe3ffb3f3fff7f7ffffffffb3g10/b3f3f7ff",
  "fffffffbf7f7f7f7g18/7fe7ffffffffbafffffffff7fffffffafffffffbfffbfffffeefffffffff36f3f7",
  "3ff3f733f7fff7ff66g16/bff7ff73ffffeef7fff3f7fff7feffabg13/6ff26fffffff6fff3g17/affffbf",
  "fffffffefffafffffff6ffe7fffffff7ff7ffeffeg20/bfffbg19/effefffffffbafbfbfbffbfbffffbfff",
  "ffffafffbfffffffaffbbg30/bfffbbbbffbg17/afffbfbg26/aababg13/effefbfeffefefffffaffag16/",
  "bbbfbbffffeafeafffffffeffeebfebeeffffff66f7f6ffffff23g13/3f3fffffe77fbf3f7g16/bbffff33",
  "fff7fffffaeefffbfbf7f3fffffffeffff7ff7f3ffffffeefffeffffff22fbf67ffff6fbfbg147/7f76ff3",
  "f3ff67ffefffff7ffbfbffffffefb3fb7ffffffffbfbg20/2fefffa3ffffffe7eg13/7bfffff3ff7fefffe",
  "fffffff33e77f6fe77ff7fffffeefffffffffbbffafffffffbfbbfbg18/beabfaffffffbffffebaebffbff",
  "ffbfefffffbafaafffffffaffbffffffffbffbffeafafffffffbefbfeffeffeg16/eg13/bffbfbg10/bfff",
  "ffffbffbaag12/afffeebg27/bafffbfbffffbg19/efffeffffbff7fffffffffbf2bffffffff7g13/bfffb",
  "g20/bg10/ag24/ag11/bff3g13/aabg10/bffbfffffffffbfff77g10/b3g10/73ff73ffffffffbfbbg12/3",
  "7ff77fffffb77bffffbbfbffffffffbffbg15/bfbfffffff77ff77ffbf3g295/"]

/-- Packed bitset 76 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask76 : Nat := sunMask% [
  "f7fff7g23/7fffffff7fffff7fff7g29/7f7fff7g53/7g154/7fffffeffffffff7fff7g10/eff7ff7g25/e",
  "fffff7fffff66fff7g34/eg11/67ffffff77g13/7g26/7fff7g28/77fffffff7g50/7f7g158/effeffeg57",
  "/efefffffffffeg35/efffefffffffffeg304/6ff7fffffeg17/77fffffff7ff7g20/efffefff7eefffff7",
  "g19/efffeg16/eg16/7f7f7f7g11/7g25/eg30/6ff7feffffffeg10/6g41/e7ff7f7g41/eg36/7fefff7ff",
  "ff7ffefeg13/7g25/efee7fff77ffffffeeffffffffeg23/eg14/effeg35/effffffffeg29/eg162/eg32/",
  "eg17/eg12/7g59/7fffff7fffff7g158/7g18/7fffffff77fffff7f7g26/7fffff77g22/7g26/77f7ff7ff",
  "f7f77fefeg45/efeg23/eg70/7g23/7g17/7g22/7g30/eg17/eg10/76g10/77ffffffff6eg19/7ff7fffff",
  "eef7fffff7fffffeffeg17/6efffffff7g21/eg13/efffefffffff6ffe7fffffff7fffffeffeg56/eg23/e",
  "g107/eefeg17/efffeg40/eefeg314/7f76ff7f7g30/7g33/effff7ffffffefeg29/eg10/77f7ff77fffff",
  "fffeeg62/effeg10/effffffeffefffffffeg17/effeffffffffefffeg282/eeg448/"]

/-- Packed bitset 77 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask77 : Nat := sunMask% [
  "fffff7g34/bffffff7g29/7fffff7g17/bffffffffbg17/bffffffbb7g160/eg11/bbg10/efbffffbg11/b",
  "g12/efffffbfffffaffffbg30/efffeg19/bfffbg40/bfbg18/bffbfffff7ff3ffffb3ffffbfff7f7g14/b",
  "fbg21/bff7fffffffffbg148/efffffefefafffffffbf3g13/7g29/6fefffbfffffag25/bfbfffbg17/eff",
  "f3fag307/eg23/efffff3bfffffffffbfbfffffffffbfffff7fffffffbfffffbfffffbg11/eg16/abg16/7",
  "bfff7g155/bg12/3g12/eg16/bbg18/7fffff7ffff3g17/b7ffbg13/bg10/ef7fff76ffffffefeffffffff",
  "fafffag17/efffffbg11/eg13/efefffbffffbg22/bbg14/afabffffffbg17/effffeg28/eeg17/ag18/ef",
  "fffebffffbffeffag20/bfffffbfbfffffffafafefafffaabfffbf7fffffffefff7g22/eg17/eg12/7ffff",
  "fffeg41/effeg12/7g27/bfffffbg16/bfffffff7g29/bg11/7g10/bfffffbg24/7fffffffff3ff7ffffff",
  "ffbg13/bg12/7g35/7ffff7g11/3g12/7ff3bg12/bffffffffbf7g10/77fffeg42/7ffffbbfbg23/7fffff",
  "bfff7fbg15/3g13/bg11/7ffebfffff3fffff7ffffffffbg32/7f7g18/7fe7g19/7g15/bg10/efffffffff",
  "3ffff7fffbf73ff7ffffff6eg16/bg11/eefffffbfffff7ffffag18/6g11/bg17/bffffbg12/ag10/e7g16",
  "/eg55/bffbffffffffbffffbg11/bg42/bfffbbbfffbg21/bfbg27/bbabg18/bffffeg27/bbfffbfffffbf",
  "eg11/efbffbeeffffff6ff7f7ffffff3g26/bfbg18/bg16/beffffbfff7fbg12/7g23/2ffff77ffff7fffb",
  "g149/76ffffbff6fffefffff7g11/efbffb7g10/bg20/afffffefffffffe7g26/efffefffffffbfff7f7fe",
  "f7fffffffffeg13/eg31/bfbbfbg14/efffbffffbffffffffaffag10/bg15/afafffffffbfffffffeffeg1",
  "6/eg29/bg11/aag12/effffeg29/ag10/bg28/bg24/7g89/3g15/bg23/bg31/7bffffffffbfbbg23/bffff",
  "ffffbg13/bg15/bfbg15/bfbg295/"]

/-- Packed bitset 78 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask78 : Nat := sunMask% [
  "fffffffbg18/bbf3fffffff3g23/bg15/7f3bff7g17/bg26/bffffffbf3g160/eg23/efbffffbg11/bg12/",
  "efffffbg41/efffeg11/efffffffbfffbffffffffbf7g15/bbg33/bbfbfffff7ffbffffb3bfffffff7g15/",
  "bfbbg21/b7f7fffffffbfbg148/effeffeg14/7g12/7ffffbffffffffeffeg12/6fefffbffff3eg25/bfbb",
  "ffffffefffefffffffffefffffbfffffffbg290/efffff7f7eg16/373ffffeff7fb3bfffffffffbfbfffff",
  "ffafbfffff7effffffbf3fffffbfffbfffffffaffbag13/effeg17/77f7f7g154/a3g16/bbfbfffffeg17/",
  "bg18/7fffff7fbff7ffe7g13/b7fbbfbg20/afef7ff777ffffffeeeffffffbeg13/bffbfbffffeg14/effe",
  "g15/efeffffffbg19/effbbg13/eefefffffffbeg16/eg25/bffffffffeg14/effag24/bfbfffffeffag26",
  "/effeffffffafafffbfffbbbfffbfffeg32/eg17/eg12/7g19/eg29/effeffffff7fefff7g164/3g17/b7f",
  "ffffff77g34/7fffff77g22/7ff3bg21/b77f7ff3fff7f77fefeffffffbg38/afebfbg51/bfbg30/bffbg2",
  "6/bbfbg15/7fff7g31/afffffffff7fffffffafffffffbg10/efffffffff36fff7fffbf733ffffffffeeg1",
  "9/7ff7fffffeef7fffbf7fffffeffeg17/6efffffff7g47/6ffe7fffffff7ffffffffeg20/bg34/bafbfff",
  "fffffbg12/ag46/bfffbfbbffbg50/afbag17/efbg12/bg29/effeffffffffeffffbffbg300/eff3f7g26/",
  "bbff7ffffffffbg24/effff3g34/efffefffffffbfe77f7fff7fffffffffeg21/bfbbfbg18/bffffbfffff",
  "fbfffffffefffbffffbfeffffffeffefffffffaffbg14/eefefffffffbeg40/bffbg12/bfffffffbffbg14",
  "/efffffbg27/bffffbg74/bg24/bg35/ag28/aebg10/bg12/bg16/3g11/3ff7bg10/bbg16/7ffffffbf7bf",
  "fffbbg10/bffbg26/7ff77ffbfbg295/"]

/-- Packed bitset 79 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask79 : Nat := sunMask% [
  "fffff7g35/7fffff7g23/7fffff7fffff7g53/7g173/7g42/effff7ffffffeffff7g69/7g26/7ffff7g27/",
  "7ffffffff7g10/7g39/7f7g158/efffffeg27/7g29/6fefffffffffeg49/efffffefff7g302/7g59/7g31/",
  "eg17/eg15/7fffff7g146/7g22/7g11/eg36/7fffff7ffff7g18/7g34/6ffffffefeg65/eg47/eg171/7g3",
  "4/eg17/eg12/7g10/eg41/effffff7g64/7g41/7g41/7fffffffff7ff7g35/7ffffffff7g26/7fffff7g50",
  "/7g11/7ffefeg71/eg72/7g37/7fff7f7g18/7fe7g19/7g26/efffffffff7ffffffff7f77ff7fffffffeg2",
  "9/eg35/6g11/7g17/eg17/eg242/eg41/eg27/6ffff6g29/efffff7g24/7ffff7fffffeeg23/7g23/6ffff",
  "7fffff6g153/7fffff7g68/efffffffe7g14/7g11/eg14/7ffffeg11/eg65/eg17/effeg44/effeg59/eg1",
  "7/eg29/eg114/eg53/eg449/"]

/-- Packed bitset 80 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask80 : Nat := sunMask% [
  "fffffffffbeffffbf2fffbbfffffffffebafff7f3bff7ff7g15/bbfffeffefffbf7ffffffff3g14/2ff3ff",
  "6ff3b7fffffffffabffffbfaeff7b37g18/6g17/eg11/6fffffag17/6g11/6g17/7fffffafffffbfffffag",
  "17/efffff3g14/beg11/b7g10/effff7bbffffeffffbg11/7fffff7f7g11/3fff3g17/7f3fffffffffbaff",
  "ffbafffffb3ffffa3fff3g10/bg13/3fffffffbfffbfff773bg22/bf7f77ff3ff7ff3fffffff37f3ffffff",
  "7fffb3ff37ffff777fffbfbfffbfffffbff3ffbf33ff7f3fffffffffbg14/bffffffbfffffbg23/bfffffe",
  "g11/bffffbffbffbg11/bg17/bg12/efffffbg17/afefffff3f3bffffffafffaf7fff3b7f7ff7efeg15/ef",
  "efff3ffff7afeg19/abff3ff7ff3f3fffffffffbfbfffaff3ffafafff7g588/bfffff3fafffb36g22/77ff",
  "ffbg22/3fffffff3g17/3fffffbfffffffffbbbfffbffffffaafffff7fff7bfffffffffabffafeffbg12/e",
  "fffeffffbbfffffffffbbg14/efeffebffbg10/bbg12/abffffffbfffbfffafaaefbfafaffffaffffffbff",
  "bbg31/efffeg15/efbg11/bfffffffeffffeafeffbffbffag18/bfffbfffbfbbffffbfafafafefffaabfff",
  "bg13/7ff7f6g18/7f77ffff7ff7g24/7ffff67fffffff77f6g11/77ff7g47/bff3f73f3ffebbag14/73bff",
  "f7ff7ffefffffffff7ffb3f7f6ff6ffeff73f6fffff73f7ffffff7fffbb7ffff3ffff7g10/bafffffe2fff",
  "ffffff3bg160/3f3g50/efffffeff7ffeffbfffbfbg11/7fff7ffff7ffffffbfbffabffffeff7ff2bffff7",
  "7g14/bffbg14/bffbffff73ffff77f7g14/77ffffefff3fe3ffbfffffff77f7ffffff7ffff7ffffffff7ff",
  "fffefffffffffbffff7ffebf7g171/bbag10/bg11/eg13/bffbbfffffffbffffebffffbfffffag10/aag16",
  "/effffbg11/bfbbffbg19/effbbbg10/bbg15/bbbg18/eg35/affbbbfffbffffffbbfffffbbfffbbag14/e",
  "fff3f77f3ffefffffffffafefffff77fbg18/3g11/6fe7ffefffffff77f3ffffff7fffff6ffff7bf77g14/",
  "afeffbffeff7g162/6ff7ffff7f7fffffffefefefff777fffffefeg23/efffffefffffff77g14/eg11/eff",
  "fefffefffffff7fff6f7f7g19/effeg14/eg17/eg15/7f67ff7ffff77feff7ff77f6g10/67fffffffff77f",
  "ffffeeg10/7fff6ff6g14/efffefefffffabbeffffffefffbfffffbg23/bfefeffeeffbfeefeffbg16/eaf",
  "fffffffbfbg21/effefffbg10/efefff7ff3ffef7g23/eg27/ebfeffeffbff3ff3g10/66fffffffffb3g15",
  "/af22ff2b32ff7bg10/bbfffff3f7ffbf3g10/bffff737g34/3feffffffff3g13/a3fffffeff73ffffbbbb",
  "ffbbafffffffff3b2fff7g291/"]

/-- Packed bitset 81 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask81 : Nat := sunMask% [
  "fffffffffbfffffffbg15/bbfffffbbff7ff7g15/bbg12/7g23/bff3g18/bffffbffffffbb7g160/eg11/b",
  "g11/efffffbbffffeg36/bg34/efffffbg57/7ffbg22/bfff7fff3fffff3fffffffbff7ffffff7fffb3ff3",
  "fffff7g17/bff7ffbff7ffffbg157/afffffffbf3bffffffafffaf7ffffbffffffeg19/effffffff7ag21/",
  "abff3fffff7f7fffffffffbfbfffaff7ffag594/bfffffffafffb37g28/bg22/bfffffff3g39/bffffffef",
  "fffff7g14/afffaffffbg12/efffefffffbfffffffffbbg16/efffbg27/abg16/efefbfbfbg47/efffeg17",
  "/bg11/bfffffffeffffebffffbffbffag22/bg11/bfafafefefffeag18/7ffffeg59/6g23/7g51/bffffff",
  "f3ffffbg16/bfffffff7g15/bbffffff6g17/7g10/bg22/bbfffffe7fffffffff3g163/3g59/7fffffbfff",
  "ffbg15/7g16/abfffffff7ffebfffff7g14/bg17/bffbg11/7f7g24/3ff3ffbfffffff7ff7g11/7fffffff",
  "f7fffffefffffffffbffff7fffbf7g172/bg11/bg25/bffbbg13/bg10/bg10/abg21/bg11/bfbbg22/effb",
  "bbg11/bg15/bbbg18/eg38/bg12/bbg10/bbag14/efff3ffff3g12/afefffff7ffbg18/bg17/efffffff77",
  "f7g20/7g15/afefffffeff7g162/6fffffffff7fffffffefefefffff7g37/efffffff77g26/efffefffeff",
  "fffff7fffef7g163/eg17/efffbfffffbg23/bffffffefffbg24/eag10/bg28/bg10/efeg11/7g23/eg39/",
  "3g13/6g11/7g15/af6g21/bffffffff7g20/7f7g45/3g13/b3g20/bfbfffffffffbf3g295/"]

/-- Packed bitset 82 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask82 : Nat := sunMask% [
  "g15/bffffffbg10/bfffffffbg26/effffffbg10/bg17/bffffffbg10/efffffbfbffffbbg55/bg53/bg35",
  "/bg46/bfffffffffbg79/bfffffffffbg10/bg13/bg17/bg45/bg13/bfffbg23/bffbg10/bg24/bffffffb",
  "fffffbg49/bffbg42/efffffbg19/efffffffbbg10/bfffffbbg58/bg27/affbffag737/afffafeg24/bbf",
  "ffffffffbbg20/bg13/bg13/bfffffffbfffbfffffffefffffeg11/bffbbg51/efbg19/effffeffffffffb",
  "ffbg18/bfffbg15/afbffffffag83/eg11/eg77/eg47/eg231/bg52/eg20/bg32/efffffefffffabg20/bf",
  "fbg14/bffbg101/bg229/eg11/eg206/eg11/eg279/eg89/eg19/eg177/eg21/bfffffbg30/eeffffeg34/",
  "bg24/eg14/eg11/eg56/effffffffbg47/afbag14/bg11/bfbg54/effffffffbg13/bg33/bfbg295/"]

/-- Packed bitset 83 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask83 : Nat := sunMask% [
  "g17/bffffbfffffffffebbffffffbg26/effffffbg10/bg17/bffffffbg10/eg12/bbg19/eg29/eg59/ag1",
  "1/eg17/eg20/bg31/bfffffffffbg35/bg43/bfffffffffbg10/bg13/bg17/bbg30/bg13/bffbg10/bfffb",
  "g26/bg10/bg159/efffffbfbbg10/bffffffbffffffffeg49/bfffbg23/effbffag600/bfbg34/bg22/bg3",
  "1/bg23/bg10/bfffffffffabffafeffbg22/bfffffffffbbg20/bg13/bg13/bfffffffbfffbfffffffefff",
  "ffaffffbg64/bg19/effffeg11/bg18/bfffbg15/efffeffffag23/eg59/eg137/eg231/bfbg50/eg18/bf",
  "bg32/efffffefffffabg20/bffbg14/bffbg92/bffffffffbg313/eg89/eg29/eg14/efffbffffbg12/bg4",
  "1/eg61/eg165/eg35/eg53/eg11/efffffffeg11/eg23/effeg14/eg17/eg17/eg50/eg17/eg18/eg21/bf",
  "ffffbg30/eeffbfeg34/bg28/bg10/eg77/bg25/bg15/eg23/bbfffffbffffbfbg16/bg35/bfeffffffffb",
  "g13/bffffffefffbg22/bbbg295/"]

/-- Packed bitset 84 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask84 : Nat := sunMask% [
  "fffffffffbfffffffbg15/bffffffbbg59/bffbfffffbg17/bfbffffbg193/bfffffffffbg31/bg33/bg23",
  "/bg10/bg31/bg45/bg13/bbffbg23/bg13/bg157/afffffffffbfffffffbfffbfffffbfffffffeg19/efff",
  "bfffffbg21/bfffffffffbfbg15/afffffag607/bg29/bg22/bg76/afffaffffbg22/bfffffffffbbg20/b",
  "ffbg24/bg15/afbbeg17/bffbbg53/bg19/effffebffffbg28/bfffbfbg19/bfffbg18/eg59/eg83/bfffb",
  "fbg47/eg69/bg163/bg50/eg14/bfffffbg27/bfbffefffffefffffebg20/bg17/bffbg34/efffffffffbg",
  "37/eg18/bg408/bg17/bffffbg16/effffffffbg282/eg19/eg69/eg11/efffffffeg11/eg161/efffeg21",
  "/bfffffbg27/effeeffffeg23/ag10/bg21/eg17/effffffffbg59/effffffffbffbg11/eg50/bg11/bfbg",
  "54/effffffffbg14/bg14/bfbbg14/bg297/"]

/-- Packed bitset 85 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask85 : Nat := sunMask% [
  "feefeffbfbef3ffff2ffffbf3bbb733eab2ffbff7b7ffff7ffffffbbbbfbbbfbbf7eff6f3ffff3bafffbfa",
  "ff2fffffff7fff7afa2bf6bf3b7ffffffffaafffbfbfef7efb23fffffffeg10/6ffffeffffff3bffff6eff",
  "ff3bffff6g12/bffff3bffff6effff2effff7g10/effffff7afffe2effffbbffffeefffffbffff2fffffae",
  "fffe7g13/afefffffffffbfbbfffffffeafafffffbbffffefffbffbffffbbg13/efffffeeffbg16/bbfeag",
  "11/efefffffbfffffebfeafafffffbffffffffb33g14/bbbbffbfbbbfff73fbg12/bfbbbf3b73bf7f77ff3",
  "bfff33bfff3fff3f3ffffff7bffb3fb33ffff77fffffffffbfbffffbff3bbbbfbfbfbbg146/eefffff6f6f",
  "afffffffbf333f3f7b3fff3f3f7ffbfffffffeeff7ffbfbbffffff6f6fe7aefff32eeg16/effbbfe2ff3ff",
  "7f7fefffefffffff3f2fe3beafffff7fbg145/eg16/bff7ff37b33ffffffff7ff7ffefffff6be3f6ffffff",
  "fb73ffefeffefbfff3fb6ff3fb37g14/eb2ff2fff7ffefeffeebebffffaffbg13/effeffff76ffffff6fff",
  "ff7fbf373ffff2ffff33bfff767fffbf3fbfffffbfb3ffff76ffbfffbfbfffbfbfbbbfffffffbffbafef7f",
  "6fbf3fffeffeffbfbffffff7bfeff66fff7g155/3ff2ffffaffff3ffbf37baeffff7bfffb6fff673bffb3b",
  "bfbbb3bf3bfffffff6affff3bfff3fef7ffffffff7afff22ffbfag12/eafbbfafffeb6fff76ffffffffefe",
  "fffa3ffaffffbffffff3ffbfb3fbbbf7f77bfffffeffeb3ebffffbb3fffbf6e67ef3ffffb7e6fffff3baff",
  "ffffffeffbbg13/eefefeebfbf3ffffbffffff3f73bg23/bfffbfffeeg18/efbaffffffbfffbfffffffeff",
  "ffeaeeffbfefffeg12/eeeffebfbfffeeeffeffffbfafaffbaefffabfffbfeeffffff7fff7ffffeffffff7",
  "f7ff7feffffff7fffffffff6efff6g12/7f7ff7eefff77e7fffff7fffffffff7ffff66efff6ff7fffeffff",
  "efeg10/6ffffeg152/efffffebg15/b7b73ffffff7fffffffffef7eefe7fbbbbfffffff7f6f677afff3bae",
  "ffbfffb33ffffff7eff333afbfbffffffffeffffaafffff3f6f7bbbf3ff7b3fefeffffbabffbffff3g19/b",
  "fffbfff7f7g18/eefffffffff7aaeffbfef3fbg11/7aaf3ffbb7g10/aabffff7ff7ffebf3bb77ffffeffff",
  "fffffbffff7ffffffbffbff3ff3g11/7f73ff3f7bffbffff77ffffffff3ffff7bfffffff7ff7g11/7ff6ff",
  "fbf73ffffeffffffbff3f7ff73ffbf73f77g10/7f6fffffffff7fffff3f77feff6g11/77febfafffffffff",
  "7f3ffeff6efefffffe7g16/efffffebff2g13/ebfffffffe3g16/eg17/bbfbfffbbfffbg11/effeffeffbf",
  "bfbbffbbg13/bafffbfaffbbfffffffaffbbbffbfffffffffeffeffbfbffffffffbafbfbbg22/effbfbfff",
  "ffffbfbfbfbfffbfeffffffabbabg12/eeffefaefffefffffffbffaffffffffeffbaaefbfabbbbfffeffee",
  "ebfbffafffefaafbaafffbffefffffff63ff3ffff3fffffffff3f32fe33ffb733b6ff7ffffffffbbfbbf3b",
  "ff7ffffffffbfff3effffbfbf3b3ffffff7fff7ffffffffb7b3fefefffebebbfafeffb7fef777b73g10/67",
  "effffff7ff7f77ffbfffffa3g13/7ffb3a6ffffffff77g16/eg19/3g10/33fffffffffefffffaf77ffff26",
  "ffffffffefeffb737f2fffffff7f7f3b7bff2fe36g11/efabf3fffbfbg14/abfffffbffffff736ffffffff",
  "bffffabeffffb737fefffeffbebff3f6f7f6fef7ffffbffffeffffb337ffffffaffffff3b33f3bea3g12/6",
  "7bfa3f2g13/eefef3bfff37eeffffbbbaaffffff7aff3ffa2ff2bbf33ffeefeefaabbfbf2f737efff6g16/",
  "efeg16/befffafffffbfffffffeefbaag10/bfeeffeefffffffeg17/effbafffffffffbbg20/eg17/bafeg",
  "11/3g23/eg14/b7f3ffffffffafffffbfffffa3f2ffffffffaff7fffffffff3f3g15/2f6ffffffffb7f7ff",
  "fffffff3bfffffff3fffffffb73fffffffffb737bfffff7ffffffffbbbffbfbbffffffffbfffbff7ffffb3",
  "fbffffffffbff33fffffffbf37ffffffffbbfbfff3f73ffbb3g295/"]

/-- Packed bitset 86 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask86 : Nat := sunMask% [
  "feefeffbfbef3ffff2ffffbf3bbb733eab2ffb7f7b7ffff7ffffffbbbbfbbbfbbf7eff6f3ffff3bafffbfa",
  "ff2fffffff7fff72fa2bf6bf3b7ffffffffaafffbfbfef3efb23fffffffeg10/6ffffeffffff3bffff6eff",
  "ff3bffff6g12/bffff3bffff6effff2effff7g10/effffff7afffe2effffbbffffeefffffbffff2fffffae",
  "fffe3g13/afefffffffffbfbbfffffffeafafffffbbffffefffbffbffffbbg13/efffffeeffbg16/bbfeag",
  "11/efefffffbfffffebfeafafffffbffffffffb33g14/bbbbffbfbbbffb73fbg12/bfbbbf3b73bf7f77ff3",
  "bfff33bfff3fff3f3ffffff7bffb3fb33ffff77fffffffffbfbffff3ff3bbbbfbfbfbbg146/eefffff6f6f",
  "afffffff3f333f3f7b3fff3f3f7ffbfffffffeeff7ffbfbbffffff6f6fe72efff32eeg16/effbbfe2ff3ff",
  "7f7fefffefffffff3f2fe3beafffff7fbg145/eg16/bff7ff37b33ffffffff7ff7ffefffff6be3f6ffffff",
  "fb73ffefeffefbfff3fb6ff3fb37g14/eb2ff2fff7ffefeffeebebffffaffbg13/effeffff76ffffff6fff",
  "ff7fbf373ffff2ffff33bfff767fffbf3fbfffffbfb3ffff76ffbfffbfbfff3fbfbbbfffffffbffbafef7f",
  "6fbf3fffeffeffbfbffffff7bfeff66fff7g155/3ff2ffffaffff3ffbf37b2effff3bfffb6fff673bffb3b",
  "bfbbb3bf33fffffff2affff3bfff3fef7ffffffff7afff22ffbf2g12/eafbbfafffeb6fff76ffffffffefe",
  "fff23ffaffffbffffff3ff3fb3fbbbf3f77bfffffeffeb3ebffffbb3fffbf6e67ef3ffffb7e6fffff3baff",
  "ffffffeffbbg13/eefefeebfbf3ffffbffffff3f73bg23/bfbfbfffeeg18/efbaffffffbfffbfffffffeff",
  "ffeaeeffbfefffeg12/eeeffebfbfffeeeffeffffbfafaffbaefffabfffbfeeffffff7fff7ffff6ffffff7",
  "f7ff7feffffff7fffffffff6efff6ffffff7fffff7f7ff76efff77e7fffff7fffffffff7ffff66e7ff6ff7",
  "fffeffffefeg10/6ffffeg152/efffff6bfffffff7fffffffb7b73ffffff7fffffffffef7eefe7bbbbbfff",
  "ffff7f6f677afff3baeffbfffb33ffffff7eff333afbf3ffffffffeffffaafffff3f6f3bbbf3ff7b3fefef",
  "fffbabffbffff3g19/bfffbfff7f7g18/eefffffffff7aaeffbfef3fbg11/7aaf3ffbb7g10/aabffff7ff7",
  "ffebf3bb77ffffefffffffffbffff7ffffffbffbff3ff3g11/7f73ff3f7bffbffff77ffffffff3ffff7bff",
  "fffff7ff7g11/7bf6fffbf73ffffeffffffbff3f7ff73ffbf73f77g10/7f6fffffffff7fffff3f77feff6g",
  "11/77febfafffffffff7f3ffeff66fefffffe7g16/efff7fe3ff2g13/ebfffffffe3ffffffff7fffffffeg",
  "17/bbfbfffbbfffbg11/effeffeffbfbfbbffbbg13/bafffbfaffbbfffffffaffbbbffbfffffffffeffeff",
  "bfbffffffffbafbfbbg22/effbfbfffffffbfbfbfbbffbfeffffffabbabg12/eeffefaefffefffffffbffa",
  "ffffffffeffbaaefbfabbbbfffeffeeebfbffafffefaafbaabffbffefffffff63ff3ffff3ffffffff73f32",
  "fe33ffb733b6ff77fffffffbbfbbf3bff7ffffffffbfff3effffbfbf333ffffff7fff7ffffffffb733fefe",
  "fffebebbfafeffb7fef773b73g10/67effffff7ff7f77ffbfffffa3g13/7ffb3a6ffffffff777g15/eg19/",
  "3g10/33fffffffffefffff2f77ffff26ffffffffefeffb737f2fffffff7f7f3b73ff2fe36g11/ef2bf3fff",
  "bfbg14/abfffffbffffff736ffffffffbffff2beffffb737fefffeffbebff3f6f7f6fef7ffffbffffeffff",
  "b337ffffffaffffff3b33f33ea3g12/673fa3f2g13/eefef3bfff37eeffffbbbaaffffff7aff3ffa2ff2bb",
  "f33ffeefeefaabbf3f2f737efff6g16/efeg16/befffafffffbfffffffeefbaag10/bfeeffeefffffffeg1",
  "7/effbafffffffffbbg20/eg17/bafefffffffff7f3g23/eg14/b7f3ffffffffafffffbfffffa3f2ffffff",
  "ffaff7fffffffff3f3g15/2f6ffffffffb7f7fffffffff33fffffff3fffffffb73fffffffffb737bfffff7",
  "ffffffffbbbffbfbbffffffffbfffbff7ffffb3f3ffffffffbff33fff7f7fb737ffffffffbbfbfff3f73ff",
  "bb3g295/"]

/-- Packed bitset 87 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask87 : Nat := sunMask% [
  "fffffffbfbfffffff2fffffffbfbf3ffff6ffbff7g20/bffffffff6ffffff7fffffffbg15/affffffffbg1",
  "0/bafffffbffffffb67g158/efeg12/bg10/effffffbg11/bg62/efeg32/bf3g15/bg13/bfbg14/bbffbbf",
  "bff7ff7ff3bffff7ffffffff7f7g13/bb3g15/bfbffffbff7fffffffbfbg154/efeg11/73fffffbg11/bff",
  "ffffffeg17/efeffffff3feg17/efffbffbff3g10/eg12/7feag306/7effffff6fffffffff3f3ffff6ffff",
  "b7bfffffffffbfbfbfffffbfbfffff7effbfffbfffffffbfbfbg11/afffffffbfffffeffeg11/7ffeff66f",
  "ff7g155/3fffffffaffff7g24/7fffffffffbfbfffbffffffff6fffff7ffff7fff7g13/b7ffbg14/effbff",
  "ffffff6fff76g14/abfffffffbffffffbffbfbg22/effffffbffffffffefeffffffbffffffffbbffffffff",
  "fefffbg13/eefefeebfffbg67/effaffffffbg24/efffeg36/bfbfffaffffabg34/7g23/eg12/7g10/7g23",
  "/e7ffff7g11/efeg10/7ffffeg159/bg17/bfbffffff7g19/bg15/7ffff3fffffffffbf3g12/7ffbg16/bf",
  "ffffbf7f7ffbf3fffb7g18/7g27/7f7g18/eg10/7eefffffff7g17/7g15/efffffffff7fffffffff7g19/7",
  "ffffffbffbg19/7fffbg37/7g26/efffffffff3ffff73ffbf73g39/6g12/7ffffeg14/eff6efffffffeg17",
  "/eg33/7g37/bg34/bffbg15/efffffag11/eg25/bffffffffbaffffbg56/beg14/effefbg12/bg11/eg11/",
  "bbffffeffeffbfbffffffffbafbeg15/ebfffffff3fffffffff3f3fff7fffffbfbfff7g11/bffbg16/3eff",
  "ffffff3f3g24/efefffefebffbfffff7feff7fffbg153/bf3ffefffffffff7ffbfbfffff76g16/bfffffbg",
  "14/abg29/bfffffbffffefffeffbebffbfff7f6fef7g24/eg32/ebfag13/eefffbbfffbfefffffbbffafff",
  "ffffeg11/bfffffeefeffaabffbffffffefffeg16/eg37/effbeg13/efffeg134/bg23/abg10/eg12/bg17",
  "/bg10/bg12/bffffffff7fffffffbg11/bff7bg14/bg20/bfffffffbbg22/bg12/bfffffbf77ffbf7g295/"]

/-- Packed bitset 88 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask88 : Nat := sunMask% [
  "g17/ag14/ebefffff7b7g29/3ffff3g18/7fffffff2g17/afffbfffeffffb7g19/eg17/eg11/7g23/6g29/",
  "7fffff2g11/eg17/efffff7g15/eg23/effffffbffffeg71/eg12/bffffeg15/bg29/77fbg24/7f77ff3ff",
  "ffbfffffffff7f3ffffff7fffffff77ffff7g20/3g164/efeg11/7bg17/bffffffffeg17/6ff7fffff3g26",
  "/2ff3ff7g17/efe3ffafffff7g330/bfbfffffffffbg11/b7g12/bfffffffffbfbg40/7bg165/bfffffffa",
  "ffff7g23/eg76/bffffffebfffff6g14/abffeffffbg15/bg16/bbg20/bffffbffffffffbbg32/efbfffbf",
  "fffbg42/eg41/eg29/efeg23/efffeffffbg23/eg48/7ffff7fffff7g24/7g29/7g164/bg26/7g29/7ffff",
  "77g14/bf3ffffff7fffff3g31/bbfbff7b7g18/3g59/7fffffffff3g22/7g11/bbfffffff7fffbf3ff77g3",
  "5/bg11/7g16/77ffffffff7ffff7ffffffff7ff7g14/efffff7g15/bffff77ffbf7bg172/bg36/bffbg25/",
  "bg28/effffbg11/bfbbg22/eg48/eg35/effffeg12/efffffeg10/eg14/effffffff3g12/efefffff777b7",
  "ff7g14/3fff7g12/bfffffffff7f3ffffff7fff7fffffffff7fffefefffffffffafeffb7feff7g172/7fff",
  "ffffefefeg13/eg23/eg13/77g14/efefffffffffefffefffefffffff7f7fef7g24/eg14/eg17/eg17/eff",
  "f7ffff7g11/eg10/7g15/effeg10/7ffffff6g18/eg17/efffeg31/effffeg80/efeg75/3g23/3g17/ef6f",
  "ffffffff7g11/bbfffffff7g20/737bg35/bffffffff3g35/bg11/bf7g295/"]

/-- Packed bitset 89 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask89 : Nat := sunMask% [
  "fffffffbfbfffffffafffffffbfbfbfffb6ffbff7g14/bbbg12/7ffffff3g10/eg15/bg16/bag12/b6g19/",
  "eg17/6g11/7g23/7fffff6g29/7g11/eg17/efffff7g15/eg23/effffffbffffeffffffbg64/eg17/eg14/",
  "bbg16/bg35/bffff7ff7ff3bg13/7f7g31/bfffffffff7fffffffbg156/ef6g11/7bfffffbffff7ffffffb",
  "ffffffffeff7ffbffbg11/7fffff3g26/bff3g10/eg12/7ffag170/bfffff37bf3ffffffff7fffffefffff",
  "6ff7f6fffffffbfbfffffffffbfff3ffffffffb7g19/3ffffffeffffeeg33/6ffffff6fffffffbfbfbffff",
  "7fffff7bffffeffffbf3fbfffffbffffffff7ffbfffbfffffffbfbfbg17/7fbffffffffeg17/66g159/bff",
  "effffaffff7ffffbffeg11/6fffe7fffff7ffffffbffbffffffff6g29/7g20/bffbfffff6fff7g15/abfff",
  "ffffbffffff3ffbfb7ffbff7g14/7fffffffbg17/bffffffffbbg32/efbfff3g70/bffffffbg71/effffbg",
  "54/effff6g17/7effff7g29/7g11/eg12/effffeg158/ebg15/bfbfbffffff7g11/7fefe7fbbfffffffff7",
  "fff777bfff3fffffffffb73g12/7g13/effffbbfffffffff7bfbf3fffb7g18/7g59/7g90/bffbfffffbg13",
  "/77ffbg20/3ffff7g11/7g33/bff3ffff77ffbf73g39/eg12/7g22/7g36/7g23/7g37/bg29/bfbffbffbg2",
  "1/bg35/bfbfffffffffbfbffbg22/eg18/bg13/bbfbg18/bg12/bg23/bbfffffffffebfbffbffffffbfffa",
  "g14/ebfffffff3g12/6ff37ffffb7b7g11/bffbffbg16/3fffffffff3f3g24/efefffffffffbfffff7fef7",
  "77ff3g25/7fffffffff3g13/7fff7f6g77/7fffff6g28/7fffffff6ff76g13/eff7g20/eg41/efffefffef",
  "ff7fff7f6fef7g14/bbb7ffffffeffffff7ff7fffff3g16/a3f2g18/3ffff3fffffffbbg17/bff3fffffff",
  "feffefbabffbfff7ffffff6g18/eg138/bffeg74/bff6g41/7g21/bbfffffff3fffffffbf3fffffffffbfb",
  "7bg14/bbg15/bfffbffffffffbg22/bg11/bbfffffff77ffbf7g295/"]

/-- Packed bitset 90 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask90 : Nat := sunMask% [
  "fffffffffbeffffffag15/bag12/7g29/7g23/affbbf7ffbg11/afffffbfeffffbb7g160/eg11/bg11/eff",
  "fffbbffffeg36/bg34/eg34/bg20/bffbbffffbfbg21/bff7ff7ff3ffffb3ffffbfff3f3ffffff7fffb3ff",
  "b7g17/bffffbff7fffffffffbbg153/efefafffffffbf3bg12/7ffffbg24/6feff7fffff32g21/bbffbff7",
  "ffff7g15/aff7ffag331/bffffbbbfff7fffffbg11/bfffff7fffffffbfffffbfffbfbg10/bbg21/bfffff",
  "f7g10/7g155/bfffffffaffff3g29/bg30/3fff7g13/3fffbfbg15/bffffffefffff76g14/afffaffffbg1",
  "2/bffbbfffffbfffffffffbg15/efefffbffffbffffffffbbg12/bbg16/efefbfbfbg47/eg41/effffebff",
  "ffbfffffeg20/bg13/bfafafffeffffabfffbg13/7ffffeg48/7ffff7fffff7g23/7g17/eg12/7ffffeg15",
  "9/bg26/7g29/7ffff77ffff7fffffffffbf3ffffff7fff777ffbfbg20/bf7g10/b3g18/3g27/7f7g29/7ff",
  "fffbfff3fbg15/3g16/abfffffff7ffebfffff7g14/bg17/bffbg11/7f7g41/7g11/7g14/efffffffff3ff",
  "ff77ffbf73ff7g12/eg23/eg12/7ffffbg18/eg58/e7g34/bbffffffbfffbg11/eg13/bffbg25/bg10/bbg",
  "21/bg11/bfbbg22/effbfbfffffffbfffbg15/bbbg19/bg32/bfbffbg12/bffbffffffffbfeg14/efff3ff",
  "ff3g12/ag10/bg18/bg16/beffffffff7f3ffffff7g17/efefffffffffafffff7feff7g159/bff6fffffff",
  "ff7fffffffaffbeg16/bg20/ag14/3g26/efffefffebffbfff7f7fef7ffffbg19/eg50/eg20/eg26/efeg1",
  "8/eg16/eg29/bg25/effffeg29/ag10/bg41/eg11/7g23/eg39/bg25/3g15/af6g11/7fffffffffbffffff",
  "ff7g22/7bg35/bffffffffbg13/bg21/bfbfffffffffbf3g295/"]

/-- Packed bitset 91 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask91 : Nat := sunMask% [
  "fffff7fffbfbg21/bbfffffb3fffff7g14/bfbffffff7fffff7fffff7g17/bfffbffffbg12/bffffbfbfff",
  "fbf7g153/77fffffe3fffffffff333ffffffefffeg28/bfffff7f7afffffaffff3fff7g14/bff37fffffff",
  "afffafbffbbg13/bg14/3g26/7ffb33ffffffbfbffbffffffbffbbffff7ff3ff3ff3ffffbffb7f7fffffff",
  "ff7b3ffbbffffff7fffffffbffbbf3fbff7ffbb7ffffb3g147/efffffffffafffbfffbf3fffffffafefaf7",
  "fff3fffffffeg19/efff3fffffag25/bf3fffbf7fffffffbfbfbfffafffbfafff7g586/6fffbf7g10/37g2",
  "7/bbag21/bfffffff3g39/bffffffeeffff66ffff7fffffffffaffbafffag13/affbefffffbfffffffffbf",
  "bbg14/efffbffbg24/abg14/afabafafbfbg11/bffbbfefffeeg24/efffeeg17/effffffffbfbg12/eafff",
  "fbffaffag20/bfbfffbfbfffffbfafafafafffeabfffbf7feffeffeffe7g19/effe7ffffffff7fffffffeg",
  "15/7ffffeffefffffffff7g11/7g16/effeffefff7feg19/effffbf3ffffbfffffbbg15/bf3fffff7g23/6",
  "g17/7fffffffff7a7ffff3g16/bbfffffe6fffffffff3ff7ff7fffffbfb3g10/bg12/7ffff7fff77g24/77",
  "ffbf77ffff7fff7f3fffffffff7773ff33fffbfffffffbbffffffffbf3g10/77fffe7f7g39/7ffffbbfbg1",
  "4/efffffeff7fffffbfff7fbg15/3ffffbffffffffbffabffffeff7ffebfffff3fffff7ffffffffbg17/bf",
  "fbfffffbf7fff7f7g20/e7ff3fe3g10/eff7fffffffff7f7fffbffffffffbfefffffffff3ffff7bffbf7g1",
  "0/77g16/bfffffffffefafffffbbffff77ffbfbbffffffffbfbffffff7g11/7g17/bffbfbfffffffffefbb",
  "ffffffffafag11/3fffffeg17/bg10/bbg25/bffbbfffffffbfffffbg10/bg10/abbffbbg16/bbfffffffb",
  "ffbfbbfffbg21/bbbfffffffbg40/ebfeffeg24/bfbbbfffbfbfbfafefbffbbfbfffefbffbeaffffff6ff7",
  "f6ffffff3g17/ag10/3g18/bg10/7fffffeeffffbfff7fbfffffffff7ff3g17/afffff2ffff6fffff6g153",
  "/7effff7ff2fffeffff77fffffffafefefbfff7g31/afffffefffffffe7g14/3fff7fffffffefffefbfeff",
  "f3fff7fffef7g151/efffffffffeeefffeg23/bfffffefefffbag17/efffbg24/eafffbffffffbg28/bff7",
  "fffffffefff3fffag29/eg15/bfffffffffafeg11/bg13/eg25/afafafffffff7fffbffffff7ffbffb7fff",
  "ffffbf7g13/3fff73fffff7ffbffbg18/bg13/bg14/7g12/bfbfbfffbfbfffffffffbf7g295/"]

/-- Packed bitset 92 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask92 : Nat := sunMask% [
  "fffff7g35/7fffff7g29/7fffff7g227/7g47/7efffffeffff7g384/7g11/eg29/eg59/7g604/7g59/7g20",
  "4/effffeg29/eg17/eg35/eg36/efffffeffffeffffff7g34/eg17/eg65/effffff7g64/7g41/7g41/7fff",
  "ffffff7ff7g35/7ffffffff7g26/7fffff7g26/7g35/7g47/7g31/7fffffffff7g17/7g41/7g37/7fff7g2",
  "3/7g19/7g36/7ffff7g371/efffffeg59/effffff6ffff6g35/7g35/eeg23/7g23/6ffff7fffffeg153/7f",
  "ffff7g62/efffffeffffffff7g14/7g11/eg11/7g214/eg17/eg29/eg618/"]

/-- Packed bitset 93 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask93 : Nat := sunMask% [
  "fffffffffbfbg21/bffffffbbfffff7g16/bg12/7fffff7g17/bfffbffffbg12/bffffbfbffffbg162/ebg",
  "10/b3ffffffefffeg28/bfffff7f7bfffffaffff3g18/bff3ffffffffafffaffffbbg13/bg45/3g45/bff7",
  "g10/b3ffbg23/bff7ffbf7g163/afffbg13/afffaf7fff3fffffffeg19/efff3fffffag27/7fffbf7fffff",
  "ffffbfbfffafffffag607/3g29/bg22/bg47/bg12/eg15/affbafffag13/efffefffffbfffffffffbg21/b",
  "ffbg24/ag15/afabefbfbg13/bffbg32/efffeeg28/bg12/ebffffbffaffag22/bfffbfbfffffbg13/bg13",
  "/effe7g19/effe7ffffffff7g31/efffffffff7g34/eg37/bffffffbg17/bfffff7g23/6g17/7g10/b7fff",
  "f3g16/bbg16/3g196/bbg16/effffffff7fffffbfffffbg15/bg13/bffabg32/bg17/bffbg11/7g22/e7ff",
  "7ff3g10/eff7g11/7fffbffffffffbfefffffffff7ffff7fffbg174/bg10/bbg25/bffbbfffffffbfffffb",
  "g10/bg10/abffffbg16/bg11/bfbbg26/bbg48/eg33/bbfffffbg10/bbg10/bfag47/bg35/eg11/bg41/ef",
  "ffffeg162/6fffffffff7fffffffefefefffff7g37/efffffffe7g14/7fff7fffffffefffefffefff7fff7",
  "fffef7g162/eefffeg23/bg30/eg28/eag10/bg117/bg13/eg51/bffbffffffffbg65/bg27/bfbfbfffbfb",
  "fffffffffbg297/"]

/-- Packed bitset 94 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask94 : Nat := sunMask% [
  "fffffffffbg37/7g29/7fffff7g17/bfffbffffbg12/bffffbffffffbf7g233/bg101/bg21/bfffff7ff3f",
  "f3ff3ffffbffb7f7g11/3ffbg18/bff3fbff7fffffffffbg158/afffffffbfffffffffefffff7g11/eg19/",
  "efffbfffffag25/bfffffbg11/bfffffafffbfafff7g590/bg13/7g51/bfffffff3g39/bg13/6g14/afffa",
  "g17/eg19/bg17/efffbffbg40/affbefbfffbg11/bffbg32/effffeg41/ebffffbffaffag20/bfffffbfff",
  "ffffffafafffaffffabg13/efff7g22/eg41/eg38/effeffeg68/7g23/6g17/7g33/bfffffff7fffffffff",
  "3g11/bff3g23/7ffffffff7g26/7ffbf7fffffffff7f3g11/77ff3g13/bffffffffbg12/7g52/bbg25/7ff",
  "fffbfff7fbg15/3g13/bffabg10/ebfffff7g14/bg32/7f7g20/e7ff3ff3g13/7g11/7fffbg10/efffffff",
  "ff3ffff7bffbf7g47/bfffff7g71/bg84/bffbffffffffbg16/bg11/bfffbg17/bffffffffbffffbbg25/b",
  "bg49/eg33/bffffbfffffbffffffbg11/bfag18/3g17/eg10/bg18/bg16/eeffffbfff7fbg12/7g23/2fff",
  "f7fffff6g162/6g17/efffffbg35/afffffefffffffe7g26/efffffffefff3fffffffeg165/eg35/eg22/e",
  "g29/ag39/bg88/bg41/ag23/bg32/bg44/bg29/bfffffbg11/bg297/"]

/-- Packed bitset 95 in the quad geo8r04pos x certificate. -/
noncomputable def certificateQuadGeo8R04PosXMask95 : Nat := sunMask% [
  "g41/7fffff7g29/7fffff7g227/7g48/efffffeffff7g384/7g11/eg23/7fffffeg59/7g869/eg34/eg53/",
  "eg36/eg17/7g10/e7g23/7ffffffff7g41/7g11/7g19/eg65/7fffff7g41/7fffffffff7f7g29/6fffffff",
  "ff7ff7g11/7g23/7ffff7g30/7fffff7ffff7fffff7g11/7g45/7g73/7fffffffff7g59/7g37/7fff7f7g2",
  "7/7g13/7fffffffff7f7g29/7g371/efffffeg59/eg47/7g35/eg53/efffffeg153/7ffffffff7g65/efff",
  "fffff7g14/7g11/eg173/eg10/eg59/eg29/eg618/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R04PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R04PosXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R04PosXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R04PosXMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R04PosXMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R04PosXMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R04PosXMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R04PosXMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R04PosXMask8
private noncomputable def m7c0 : Nat := certificateQuadGeo8R04PosXMask9
private noncomputable def m8 : Nat := certificateQuadGeo8R04PosXMask10
private noncomputable def m9 : Nat := certificateQuadGeo8R04PosXMask11
private noncomputable def m10 : Nat := certificateQuadGeo8R04PosXMask12
private noncomputable def m11 : Nat := certificateQuadGeo8R04PosXMask13
private noncomputable def m12 : Nat := certificateQuadGeo8R04PosXMask14
private noncomputable def m12c0 : Nat := certificateQuadGeo8R04PosXMask15
private noncomputable def m13 : Nat := certificateQuadGeo8R04PosXMask16
private noncomputable def m14 : Nat := certificateQuadGeo8R04PosXMask17
private noncomputable def m15 : Nat := certificateQuadGeo8R04PosXMask18
private noncomputable def m16 : Nat := certificateQuadGeo8R04PosXMask19
private noncomputable def m17 : Nat := certificateQuadGeo8R04PosXMask20
private noncomputable def m17c0 : Nat := certificateQuadGeo8R04PosXMask21
private noncomputable def m18 : Nat := certificateQuadGeo8R04PosXMask22
private noncomputable def m19 : Nat := certificateQuadGeo8R04PosXMask23
private noncomputable def m20 : Nat := certificateQuadGeo8R04PosXMask24
private noncomputable def m21 : Nat := certificateQuadGeo8R04PosXMask25
private noncomputable def m22 : Nat := certificateQuadGeo8R04PosXMask26
private noncomputable def m22c0 : Nat := certificateQuadGeo8R04PosXMask27
private noncomputable def m23 : Nat := certificateQuadGeo8R04PosXMask28
private noncomputable def m24 : Nat := certificateQuadGeo8R04PosXMask29
private noncomputable def m25 : Nat := certificateQuadGeo8R04PosXMask30
private noncomputable def m26 : Nat := certificateQuadGeo8R04PosXMask31
private noncomputable def m27 : Nat := certificateQuadGeo8R04PosXMask32
private noncomputable def m28 : Nat := certificateQuadGeo8R04PosXMask33
private noncomputable def m29 : Nat := certificateQuadGeo8R04PosXMask34
private noncomputable def m30 : Nat := certificateQuadGeo8R04PosXMask35
private noncomputable def m31 : Nat := certificateQuadGeo8R04PosXMask36
private noncomputable def m32 : Nat := certificateQuadGeo8R04PosXMask37
private noncomputable def m33 : Nat := certificateQuadGeo8R04PosXMask38
private noncomputable def m34 : Nat := certificateQuadGeo8R04PosXMask39
private noncomputable def m35 : Nat := certificateQuadGeo8R04PosXMask40
private noncomputable def m36 : Nat := certificateQuadGeo8R04PosXMask41
private noncomputable def m37 : Nat := certificateQuadGeo8R04PosXMask42
private noncomputable def m38 : Nat := certificateQuadGeo8R04PosXMask43
private noncomputable def m39 : Nat := certificateQuadGeo8R04PosXMask44
private noncomputable def m40 : Nat := certificateQuadGeo8R04PosXMask45
private noncomputable def m41 : Nat := certificateQuadGeo8R04PosXMask46
private noncomputable def m42 : Nat := certificateQuadGeo8R04PosXMask47
private noncomputable def m43 : Nat := certificateQuadGeo8R04PosXMask48
private noncomputable def m43c0 : Nat := certificateQuadGeo8R04PosXMask49
private noncomputable def m44 : Nat := certificateQuadGeo8R04PosXMask50
private noncomputable def m45 : Nat := certificateQuadGeo8R04PosXMask51
private noncomputable def m46 : Nat := certificateQuadGeo8R04PosXMask52
private noncomputable def m47 : Nat := certificateQuadGeo8R04PosXMask53
private noncomputable def m48 : Nat := certificateQuadGeo8R04PosXMask54
private noncomputable def m49 : Nat := certificateQuadGeo8R04PosXMask55
private noncomputable def m50 : Nat := certificateQuadGeo8R04PosXMask56
private noncomputable def m51 : Nat := certificateQuadGeo8R04PosXMask57
private noncomputable def m52 : Nat := certificateQuadGeo8R04PosXMask58
private noncomputable def m53 : Nat := certificateQuadGeo8R04PosXMask59
private noncomputable def m54 : Nat := certificateQuadGeo8R04PosXMask60
private noncomputable def m55 : Nat := certificateQuadGeo8R04PosXMask61
private noncomputable def m56 : Nat := certificateQuadGeo8R04PosXMask62
private noncomputable def m57 : Nat := certificateQuadGeo8R04PosXMask63
private noncomputable def m58 : Nat := certificateQuadGeo8R04PosXMask64
private noncomputable def m59 : Nat := certificateQuadGeo8R04PosXMask65
private noncomputable def m59c0 : Nat := certificateQuadGeo8R04PosXMask66
private noncomputable def m60 : Nat := certificateQuadGeo8R04PosXMask67
private noncomputable def m61 : Nat := certificateQuadGeo8R04PosXMask68
private noncomputable def m62 : Nat := certificateQuadGeo8R04PosXMask69
private noncomputable def m63 : Nat := certificateQuadGeo8R04PosXMask70
private noncomputable def m64 : Nat := certificateQuadGeo8R04PosXMask71
private noncomputable def m64c0 : Nat := certificateQuadGeo8R04PosXMask72
private noncomputable def m64c450 : Nat := certificateQuadGeo8R04PosXMask73
private noncomputable def m65 : Nat := certificateQuadGeo8R04PosXMask74
private noncomputable def m65c0 : Nat := certificateQuadGeo8R04PosXMask75
private noncomputable def m66 : Nat := certificateQuadGeo8R04PosXMask76
private noncomputable def m67 : Nat := certificateQuadGeo8R04PosXMask77
private noncomputable def m68 : Nat := certificateQuadGeo8R04PosXMask78
private noncomputable def m69 : Nat := certificateQuadGeo8R04PosXMask79
private noncomputable def m70 : Nat := certificateQuadGeo8R04PosXMask80
private noncomputable def m71 : Nat := certificateQuadGeo8R04PosXMask81
private noncomputable def m72 : Nat := certificateQuadGeo8R04PosXMask82
private noncomputable def m73 : Nat := certificateQuadGeo8R04PosXMask83
private noncomputable def m74 : Nat := certificateQuadGeo8R04PosXMask84
private noncomputable def m75 : Nat := certificateQuadGeo8R04PosXMask85
private noncomputable def m75c0 : Nat := certificateQuadGeo8R04PosXMask86
private noncomputable def m76 : Nat := certificateQuadGeo8R04PosXMask87
private noncomputable def m77 : Nat := certificateQuadGeo8R04PosXMask88
private noncomputable def m78 : Nat := certificateQuadGeo8R04PosXMask89
private noncomputable def m79 : Nat := certificateQuadGeo8R04PosXMask90
private noncomputable def m80 : Nat := certificateQuadGeo8R04PosXMask91
private noncomputable def m81 : Nat := certificateQuadGeo8R04PosXMask92
private noncomputable def m82 : Nat := certificateQuadGeo8R04PosXMask93
private noncomputable def m83 : Nat := certificateQuadGeo8R04PosXMask94
private noncomputable def m84 : Nat := certificateQuadGeo8R04PosXMask95

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [26601, 34312, 37518, 9990, 157769, 34509, 94310, 69687, 34629, 10053, 27052, 161377, 78932,
    69361, 260718, 266336, 26955, 124436, 27270, 314902, 241169, 37561, 10030, 63108, 94190,
    260681, 64528, 205444, 104179, 100741, 128504, 285985, 53451, 34616, 79174, 220097, 239,
    279565, 139845, 106967, 34696, 34949, 139336, 94269, 208122, 161228, 100791, 293777, 42760,
    104261, 586, 311437, 27646, 94702, 169485, 186591, 66947, 195988, 27905, 370652, 115608,
    247084, 236290, 107899, 94745, 53691, 27486, 79285, 303824, 320568, 402495, 103169, 243125,
    53565, 136277, 243562, 49336, 11204, 280351, 27538, 53473, 53488, 79407, 150384, 267945,
    308868, 136307, 94980, 95454, 70915, 272403, 35268, 205679, 115651, 49474, 103299, 1117,
    94629, 129808, 802, 229036, 179933, 10848, 95194, 1662, 222014, 287450, 220347, 299040,
    169507, 163080, 330148, 27395, 168390, 39192, 70800, 115801, 104135, 80263, 217589, 180261,
    266568, 233568, 123151, 222461, 70886, 12179, 95247, 104097, 169579, 375413, 95005, 104431,
    28064, 79653, 303710, 123107, 27573, 299958, 115860, 199762, 71084, 260859, 286168, 188166,
    70577, 70798, 12071, 128733, 112530, 1155, 162039, 112334, 12166, 128747, 147242, 80484, 1282,
    233645, 1169, 96128, 226556, 53903, 208176, 38961, 11493, 68531, 44755, 299133, 254492, 44050,
    168474, 1804, 158370, 1573, 115766, 1833, 280396, 79951, 80389, 11435, 100993, 11058, 151011,
    71117, 71625, 344106, 164011, 280449, 82903, 54383, 30907, 5331, 211086, 81144, 364397,
    253958, 176029, 2696, 13803, 271562, 107333, 239790, 187745, 270905, 2879, 71847, 199912,
    255666, 96506, 30967, 221369, 29775, 95903, 101437, 200361, 104534, 80558, 44036, 150944,
    163894, 200004, 211627, 96231, 189656, 169878, 142938, 312062, 300371, 179299, 302524, 163909,
    236104, 243644, 325032, 169616, 268297, 266964, 325740, 151313, 163391, 200177, 54870, 186672,
    46832, 29671, 178059, 180027, 279312, 166271, 50069, 127783, 71358, 284715, 101387, 280940,
    185905, 30957, 211866, 128857, 14128, 170193, 54529, 299465, 360288, 371565, 400634, 317604,
    13291, 96610, 381185, 13346, 304077, 291355, 143124, 236439, 71472, 95606, 85653, 190082,
    83337, 153216, 82603, 176120, 320667, 278162, 418603, 83550, 140788, 229617, 137617, 181606,
    40465, 47140, 193827, 132729, 285724, 101252, 36083, 369135, 28737, 200018, 36103, 375434,
    96211, 193963, 294052, 239758, 200884, 196496, 236494, 36149, 261103, 36182, 180445, 49736,
    13709, 35529, 104858, 346718, 261342, 319429, 198557, 53006, 164072, 267023, 169786, 72074,
    81542, 130040, 142150, 103440, 159152, 140296, 128687, 72250, 262326, 31123, 46894, 304389,
    143799, 151620, 131739, 273027, 152293, 165868, 311608, 389549, 212296, 291654, 130765,
    228369, 3051, 302633, 170827, 96797, 152427, 136830, 53096, 159306, 105546, 241301, 278013,
    69244, 65537, 177289, 4740, 142412, 143498, 40372, 267096, 4878, 206687, 267127, 364410,
    259760, 291694, 273223, 153351, 162017, 50255, 206733, 40401, 147830, 98254, 178212, 190553,
    206096, 228406, 30443, 233820, 186725, 209721, 262265, 85462, 115183, 201469, 348133, 315574,
    273638, 5212, 193868, 44356, 3656, 206835, 142203, 130376, 269654, 62176, 209096, 107370,
    80823, 326523, 14979, 143154, 217983, 96688, 124689, 179463, 113127, 117522, 72316, 212237,
    130701, 325788, 143862, 228360, 97721, 83221, 83292, 137192, 159254, 304746, 169992, 304324,
    304753, 42820, 300124, 97890, 140414, 244331, 198707, 163204, 102152, 198735, 300506, 343417,
    205958, 130860, 144015]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [67496, 186011, 111592, 72531, 149959, 190400, 125911, 304822, 310498, 294614, 17006, 17020,
    117826, 368570, 181033, 168624, 113367, 166378, 84949, 46509, 31525, 201356, 317468, 67064,
    55958, 66599, 193815, 17186, 190427, 152697, 161009, 67300, 56446, 206699, 152766, 319405,
    163251, 14582, 147524, 259082, 171221, 47042, 190515, 368900, 344176, 144321, 177444, 206750,
    175991, 117199, 110326, 186439, 299589, 147542, 97121, 211051, 72670, 370690, 29218, 104727,
    5014, 170586, 223062, 136915, 294738, 383034, 131529, 126413, 220878, 131558, 153042, 334922,
    117941, 31947, 313147, 267200, 153602, 103874, 208988, 218177, 112918, 206247, 353858, 40685,
    82411, 143177, 322736, 97683, 229883, 220519, 282546, 249588, 217865, 212335, 127584, 123395,
    211966, 388289, 262078, 4198, 16747, 166038, 101464, 247131, 4503, 170907, 72602, 389169,
    344133, 85759, 168660, 67546, 195720, 300699, 107548, 83758, 162326, 3479, 83871, 102270,
    14638, 56131, 102309, 341055, 149328, 51193, 164792, 350921, 117334, 3684, 102356, 396428,
    405731, 418645, 418669, 381542, 222422, 415314, 316742, 313212, 126477, 262484, 380317,
    295233, 418678, 392150, 32089, 190770, 196757, 300793, 221555, 331785, 390781, 147953, 47212,
    418695, 405788, 273979, 341272, 408296, 248661, 301669, 337994, 352162, 383556, 262648,
    139647, 327514, 262656, 417030, 418708, 352206, 253807, 305214, 118480, 86434, 86449, 223794,
    320769, 5788, 171676, 230219, 393753, 404110, 237445, 244557, 247294, 251030, 392949, 98691,
    405819, 408509, 285029, 313345, 182285, 6333, 348937, 6363, 262970, 258663, 288661, 86940,
    315269, 288682, 244870, 198923, 368420, 319693, 230555, 32220, 322073, 218902, 418730, 182443,
    269047, 243246, 145713, 87464, 230732, 393882, 408074, 44938, 191324, 198954, 418743, 249691,
    146136, 240850, 148304, 207170, 263444, 219068, 41553, 171978, 87634, 207237, 194675, 371934,
    87695, 242568, 188778, 6892, 309707, 68889, 74606, 371284, 381929, 353980, 323470, 230912,
    74767, 172258, 355842, 389248, 269134, 182951, 292219, 263687, 327880, 255470, 57825, 349136,
    214310, 234304, 418753, 358237, 418777, 338423, 57975, 167771, 172389, 224686, 331153, 256719,
    256723, 418793, 418807, 227334, 346082, 406495, 88280, 326438, 285797, 47413, 355046, 323808,
    388514, 346918, 7394, 7432, 7488, 317169, 355967, 364620, 418820, 321795, 364654, 397752,
    58324, 287099, 418839, 183393, 108604, 269215, 379105, 418859, 418103, 347011, 192112, 252083,
    360640, 357019, 263940, 418865, 88901, 289142, 172897, 263999, 338836, 398912, 177709, 126661,
    408163, 173007, 382102, 343538, 229191, 203092, 418891, 332741, 318417, 264080, 387434,
    275552, 406761, 275594, 395345, 388572, 399821, 89318, 173200, 155006, 124246, 222119, 279949,
    306708, 75807, 299664, 198001, 219332, 22376, 395377, 192437, 128119, 75926, 275849, 377670,
    155103, 8167, 287719, 89576, 159983, 173389, 395395, 89663, 418900, 418916, 349343, 406496,
    409058, 306883, 249911, 215177, 221317, 401461, 328478, 173557, 365006, 367151, 173585,
    257302, 22853, 225294, 401485, 379591, 215336, 329809, 418943, 59443, 8570, 249170, 392348,
    173797, 23123, 23146, 418956, 418962, 388638, 8596, 90368, 339222, 23236, 293347, 363358,
    276082, 245978, 210273, 188971, 418254, 285191, 346195, 418989, 419005, 370046, 386564,
    419017, 232011, 246114, 348012, 360051, 246169, 160038, 23595, 419032, 302075, 177199, 47671,
    90683, 111017, 307332, 378413, 321066, 184458, 297352, 379660, 162736, 9283, 419048, 391944,
    271915, 215847, 358831, 186292, 339361, 187463, 215920, 364927, 38672, 406531, 178702]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [33646, 318783, 227480, 281923, 246335, 179821, 303474, 184791, 121396, 165477, 342505, 410533,
    91369, 265003, 42017, 174559, 186324, 286525, 45049, 403647, 419060, 77219, 257701, 419087,
    347787, 384271, 333271, 366487, 9918, 204398, 384274, 9929, 387418, 379984, 410574, 134111,
    53292, 324541, 377783, 350691, 291295, 219626, 24732, 91839, 289716, 356487, 185073, 128400,
    366553, 51929, 111122, 156802, 330696, 391514, 404654, 319888, 280665, 174913, 375775, 325455,
    390316, 278841, 403840, 419098, 403858, 238793, 399425, 419116, 318970, 235911, 388822,
    308136, 92554, 277195, 221894, 185192, 175074, 419129, 336964, 134935, 60957, 291192, 308294,
    252571, 252584, 249435, 406392, 410885, 226101, 374510, 388014, 329391, 93189, 419137, 291458,
    34173, 26016, 401878, 359259, 412700, 419152, 419181, 333572, 205032, 338023, 303630, 138605,
    139254, 241926, 217309, 419194, 61426, 168293, 330313, 239446, 353686, 391166, 26404, 26441,
    175617, 389092, 100585, 78650, 185706, 300074, 93881, 331315, 391386]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [26586, 39, 34351, 62, 160676, 127252, 34410, 69619, 78784, 93922, 93965, 69672, 34421, 69795,
    109179, 63097, 10401, 79079, 125511, 94351, 178917, 64036, 26984, 282294, 10139, 205598,
    26923, 38853, 299006, 279242, 69848, 42548, 161797, 266355, 44566, 48508, 49251, 768, 34568,
    315972, 266459, 100695, 94286, 111565, 756, 94509, 301585, 193388, 37637, 61576, 205457,
    157871, 260770, 179221, 199531, 248593, 161291, 369109, 107767, 247743, 266400, 68263, 53597,
    42741, 94038, 42532, 27517, 236142, 112548, 11286, 112182, 150539, 259368, 360375, 303859,
    128598, 45865, 104553, 114900, 37935, 220391, 285670, 35293, 161274, 266581, 300282, 205689,
    101222, 385129, 46052, 236088, 287359, 140098, 70996, 158065, 101539, 377869, 10930, 11031,
    43944, 70611, 281642, 54036, 101234, 127798, 400917, 82798, 54060, 12315, 158209, 139345,
    97341, 70954, 28238, 1765, 61780, 95138, 124917, 1638, 43758, 95638, 268474, 272350, 112561,
    28402, 66982, 11591, 63216, 180463, 252819, 158475, 12894, 367343, 279309, 329638, 162049,
    54705, 56243, 30621, 150123, 5161, 267651, 160784, 299062, 293908, 46126, 261040, 129948,
    53796, 1782, 28558, 103318, 205861, 1720, 150941, 103338, 170653, 69218, 35476, 140218,
    101666, 81745, 30807, 151244, 96284, 29562, 327187, 38232, 116239, 189197, 294192, 13817,
    168888, 127431, 28864, 185842, 240750, 96395, 167052, 46182, 209504, 236569, 107353, 337861,
    16418, 82998, 304019, 13266, 82438, 222204, 239666, 136783, 31160, 256094, 36469, 127574,
    292492, 341126, 55096, 15267, 305039, 381020, 15446, 132077, 4545, 201313, 159470, 193799,
    105756, 98116, 63452, 56042, 197505, 15784, 242455, 171113, 16212, 200705, 3647, 270845,
    16280, 364113, 206182, 337380, 50391, 269881, 49856, 11140, 129934, 136404, 49609, 95660,
    158268, 61809, 208759, 150610, 79981, 37969, 280353, 49599, 12265, 40594, 200837, 407897,
    3805, 250171, 294126, 196491, 46743, 28764, 170679, 208879, 68428, 147444, 38006, 211641,
    377553, 300396, 127750, 250230, 37945, 82001, 350420, 101184, 101796, 201047, 29695, 209162,
    378809, 201100, 62241, 2945, 340883, 221168, 312888, 223265, 158595, 226588, 48976, 130485,
    160851, 206586, 158673, 268601, 375276, 128888, 147652, 273380, 105422, 117591, 14444, 143891,
    123388, 239858, 270022, 299266, 164530, 4465, 147500, 31390, 244089, 335619, 62351, 152619,
    50223, 270580, 255854, 259759, 159502, 152717, 190444, 197726, 53156, 45588, 110338, 261486,
    357855, 82772, 140563, 159562, 244185, 132770, 201501, 84205, 85550, 5280, 419212, 365543,
    196734, 392702, 352057, 419218, 132989, 390763, 133003, 32116, 108538, 258682, 57115, 383670,
    381344, 110539, 311304, 148834, 332164, 202700, 62639, 414140, 397463, 269076, 407128, 224497,
    408896, 110696, 75271, 7336, 251764, 367730, 263874, 245537, 378305, 419234, 316447, 159908,
    225022, 419259, 297011, 275940, 417286, 370921, 184067, 173665, 280605, 197132, 155784, 8999,
    379252, 203495, 76922, 198099, 350603, 184442, 276419, 174258, 367212, 156215, 23841, 156232,
    99861, 403674, 419267, 24786, 412393, 358965, 146639, 78453, 78470, 377811, 383451, 419287,
    419302]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [108714, 284606, 48221, 377, 94143, 123054, 66925, 208488, 100714, 63067, 111514, 272392,
    125789, 68224, 27325, 27498, 248820, 10226, 107957, 196422, 34531, 115568, 125596, 79329,
    272429, 111341, 361395, 199446, 103054, 272239, 260835, 28513, 310445, 70521, 70530, 150882,
    39050, 403186, 317576, 11767, 11632, 43601, 104255, 35925, 112282, 321884, 189549, 158404,
    95411, 123231, 44646, 150525, 150697, 302310, 80077, 2629, 273303, 38068, 43847, 27195,
    150380, 686, 70939, 150774, 12035, 28417, 125673, 179060, 11406, 64729, 14705, 193934, 189711,
    158461, 97492, 101325, 321291, 178944, 40022, 187681, 408598, 169253, 167293, 54888, 137017,
    227813, 371271, 217684, 170750, 96730, 290881, 170290, 127113, 109872, 252898, 282588, 288119,
    65661, 387363, 338197, 86024, 41549, 419324, 89774, 366351, 215814, 419334, 419344, 91506,
    77243, 419367]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [43579, 48221, 78986, 284606, 123054, 66925, 169403, 100714, 557, 26802, 63067, 34467, 10925,
    64686, 125789, 94143, 27325, 248820, 34531, 115430, 79329, 361395, 260271, 294010, 63270,
    293030, 150882, 28289, 39050, 114, 279879, 260835, 112282, 70521, 112266, 317576, 43601,
    103054, 35925, 63282, 189549, 158404, 95411, 123231, 44646, 188155, 179062, 104471, 70443,
    236779, 242354, 43847, 27195, 303805, 686, 100909, 136935, 150774, 291517, 80234, 39637,
    36036, 199538, 302310, 11406, 64729, 266895, 29411, 12768, 158461, 101325, 2068, 178944,
    187681, 200267, 84438, 103782, 280808, 278071, 170290, 66843, 109872, 144278, 149089, 153087,
    295144, 419389, 224483, 309748, 89774, 215814, 419334, 384634, 419344, 91506, 419404, 60717,
    193309, 51940, 419367]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [108714, 377, 66925, 100714, 111514, 557, 61740, 10226, 260271, 272392, 248820, 361395, 27671,
    125596, 199446, 103054, 34531, 64686, 104255, 79329, 260835, 63270, 114, 303805, 95466, 28513,
    70521, 107957, 70530, 150882, 169225, 403186, 317576, 69380, 686, 35925, 310445, 67004,
    293882, 95411, 123231, 42808, 11406, 80077, 111353, 206491, 2237, 273303, 288119, 208961,
    43847, 150380, 112282, 101213, 150774, 63282, 293030, 80234, 272429, 39637, 28021, 14705,
    415799, 266895, 189711, 312949, 158461, 2629, 389756, 101325, 2068, 321291, 304235, 187681,
    199887, 200267, 136569, 130546, 103782, 280808, 110101, 96730, 316129, 242354, 327209, 267082,
    84851, 109872, 152592, 233932, 176183, 309141, 282588, 144209, 338197, 38070, 290295, 295144,
    86082, 295678, 237678, 283215, 377351, 419415, 419429, 309748, 32964, 285572, 235613, 419449,
    89774, 419344, 91506, 403658]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [111274, 43579, 48221, 284606, 123054, 94143, 63067, 78986, 68224, 34467, 112113, 346676,
    111341, 260271, 27325, 63136, 125596, 279879, 63270, 125789, 28289, 39050, 11632, 199446,
    34745, 115568, 260835, 64729, 43601, 103054, 189455, 686, 294010, 35925, 28513, 321884, 63282,
    107957, 44646, 179060, 104471, 302310, 217684, 100909, 136935, 35086, 150774, 291517, 199751,
    80234, 189549, 158404, 199538, 150525, 28021, 14705, 217651, 189711, 261401, 227813, 371271,
    130647, 170290, 66843, 127113, 14682, 149089, 379011, 41549, 365101, 224483, 289082, 364663,
    202841, 409279, 51940, 238621, 419367]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7c0 : List Nat :=
  [114814, 69637, 93922, 43579, 93965, 193314, 63097, 78892, 69799, 78813, 169403, 66925, 557,
    46034, 125130, 43847, 26923, 48508, 254, 107767, 260671, 27089, 49320, 178917, 768, 282294,
    49251, 260271, 27257, 127347, 94016, 26861, 268, 283, 260747, 100695, 45353, 34568, 123062,
    124456, 66376, 10419, 27195, 189457, 34904, 115430, 293857, 94143, 260770, 125765, 80181,
    179221, 80429, 205689, 319310, 129466, 360375, 150697, 100942, 299148, 107841, 94574, 199531,
    112266, 101222, 27984, 94911, 10909, 10925, 294010, 35293, 317576, 10984, 104471, 69781,
    42842, 61576, 303805, 317031, 248572, 53597, 196009, 303859, 70443, 42771, 70954, 45381,
    188159, 179062, 910, 94889, 175794, 61592, 79222, 70026, 136404, 1150, 150882, 112548, 293885,
    28289, 112182, 114900, 107054, 52732, 210730, 10599, 287359, 277871, 373912, 95466, 268241,
    129948, 48925, 80048, 242276, 79329, 101213, 63270, 63282, 61780, 80234, 129797, 369109,
    64797, 54070, 101014, 150610, 103318, 39637, 54036, 150400, 13589, 267651, 12130, 377869,
    158209, 128709, 136935, 266628, 49609, 124925, 129903, 28402, 208198, 74276, 36036, 11075,
    45322, 2574, 286953, 189197, 162049, 243753, 82998, 4096, 102050, 80573, 261022, 107968,
    61726, 272350, 61809, 28558, 11250, 111394, 181245, 12768, 52970, 158461, 38232, 321347,
    116252, 2068, 211093, 279309, 292373, 164169, 17803, 124665, 73093, 110091, 250326, 131636,
    242354, 178273, 313073, 4545, 96936, 164418, 5161, 117347, 100909, 53854, 1474, 163821,
    266895, 255689, 101666, 2519, 116155, 379812, 301873, 229422, 101751, 151451, 151297, 71729,
    187098, 71325, 186927, 50554, 82344, 54920, 80888, 81564, 222204, 212469, 131617, 103782,
    360468, 171139, 236779, 143853, 36469, 299266, 189805, 40212, 128900, 96840, 170068, 279634,
    4225, 83515, 365416, 55096, 4348, 16869, 313088, 218041, 241363, 243921, 4645, 55891, 144096,
    250520, 196234, 109872, 159502, 105756, 36625, 144278, 53171, 343880, 18089, 132440, 83963,
    299988, 65723, 84093, 140537, 273621, 181623, 178801, 131364, 5098, 244185, 261896, 270835,
    16314, 74163, 153087, 168968, 178419, 272089, 95660, 1694, 205855, 200795, 331688, 68409,
    196465, 46155, 123270, 29411, 147303, 170679, 299171, 64128, 170135, 116142, 211063, 81768,
    80736, 286934, 139382, 140229, 211641, 375447, 258446, 29541, 117411, 81951, 185842, 54404,
    13047, 158546, 187681, 226791, 199887, 201100, 228190, 261190, 235715, 54421, 14934, 46409,
    130485, 181288, 123664, 338004, 270914, 272885, 268601, 233870, 278071, 176074, 84468, 147652,
    393646, 117591, 378836, 389149, 170281, 123388, 261968, 102033, 15127, 233758, 327209, 83312,
    407621, 96811, 340994, 152411, 362064, 419459, 181421, 212027, 50880, 73528, 337872, 180672,
    3241, 115132, 267082, 338268, 84851, 408617, 105668, 344157, 30155, 262131, 304860, 15589,
    161997, 17180, 82708, 197726, 164718, 29120, 322648, 105788, 170550, 17443, 144374, 294675,
    294701, 38486, 294359, 103832, 16093, 97146, 98345, 113511, 161627, 152964, 144488, 250577,
    150123, 30680, 166469, 140583, 419212, 295144, 262505, 18393, 247268, 309301, 32116, 213153,
    171589, 396771, 313259, 419389, 258682, 19442, 57115, 230575, 110539, 393806, 256552, 110600,
    202700, 283215, 305938, 331474, 182847, 87785, 362761, 377344, 392090, 357278, 227242, 380480,
    360565, 408896, 129257, 354450, 289003, 256782, 419476, 263751, 21085, 401268, 345064, 32874,
    367730, 259447, 315364, 383392, 275315, 179267, 341864, 22000, 332704, 178873, 419494, 224916,
    402560]
private theorem eq7c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, 1) (0, 1, 1) c7c0
  = m7c0 := by decide +kernel
private noncomputable def c7c450 : List Nat :=
  [203204, 154914, 214926, 311855, 407248, 275774, 124256, 215054, 415512, 338992, 76027, 328320,
    264308, 330547, 237890, 419516, 417286, 106542, 311381, 406771, 309908, 184067, 194908,
    173679, 186998, 380826, 392396, 339235, 419531, 47663, 155784, 321054, 379252, 189016, 174084,
    384605, 37275, 419334, 156215, 23840, 156232, 186572, 376840, 216003, 409231, 339470, 33706,
    197196, 337340, 193159, 419548, 400319, 339487, 9559, 361906, 186306, 24405, 403628, 184904,
    419344, 216235, 91628, 358899, 24556, 60717, 193309, 236260, 324501, 400014, 412393, 285261,
    100167, 281987, 156820, 403720, 308011, 342721, 51966, 382418, 404727, 314544, 308159, 238861,
    169114, 160284, 148469, 92590, 333395, 385960, 258102, 232955, 92777, 402385, 233225, 371851,
    417384, 246921, 377209, 26052, 389446, 350180, 208454, 126910, 135870, 419563, 122737, 343099,
    52466, 160553, 281366, 302894, 384523, 383451, 239461, 157508, 419302, 252710, 147073, 359677]
private theorem eq7c450 : m7c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, 1) (0, 1, 1)
  c7c450 = m7 := by decide +kernel
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, 1) (0, 1, 1) (c7c0
  ++ c7c450) = m7 := (fastChain eq7c0 eq7c450)
private noncomputable def c8 : List Nat :=
  [39, 34351, 160676, 78784, 69619, 48221, 69672, 266355, 106977, 43601, 279242, 284606, 125511,
    64036, 100754, 10393, 64686, 94038, 517, 111565, 61671, 114, 10484, 44566, 79090, 300282,
    69848, 70996, 11286, 220391, 266400, 248593, 70521, 125789, 385129, 236088, 70405, 301585,
    27517, 94797, 49465, 34530, 315972, 189455, 236142, 12315, 108765, 52881, 44646, 287985,
    43960, 147198, 385410, 260835, 160784, 140098, 1638, 189549, 103338, 348630, 82798, 193444,
    45865, 54060, 266853, 11140, 1765, 11031, 53796, 95638, 158268, 281642, 205861, 1720, 53916,
    12265, 42970, 64729, 71178, 13731, 101325, 28864, 367343, 337863, 223265, 151497, 73193,
    256094, 177078, 273380, 292492, 290083, 4467, 291603, 15784, 242455, 123909, 149089, 16280,
    364113, 50376, 337380, 49856, 46126, 291517, 293030, 268474, 95411, 12053, 280353, 2378,
    200837, 256036, 68428, 147444, 180463, 151244, 344234, 116239, 71268, 343932, 167052, 82001,
    108845, 101796, 206491, 209162, 67407, 127553, 176958, 107925, 200267, 381001, 72016, 226588,
    72261, 84438, 375276, 128888, 31160, 130647, 131689, 127574, 105422, 362052, 5371, 5382, 4284,
    153257, 301925, 355331, 305039, 147500, 15439, 50973, 241389, 159470, 177939, 158800, 255854,
    259759, 63452, 262148, 152717, 190444, 54705, 171113, 31900, 140563, 3647, 85521, 50391,
    138886, 344345, 414748, 393905, 352444, 397463, 269082, 245183, 419415, 309748, 224591, 88036,
    57962, 255479, 390224, 254808, 411406, 263874, 165079, 106351, 419571, 338981, 215087, 297011,
    280605, 120918, 419584, 198099, 176530, 174258, 350973, 336803, 276812, 403674, 419610, 91701,
    24786, 216462, 376947, 366570, 284372, 78453, 78470]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39, 26685, 34361, 217461, 43601, 334, 61564, 43628, 94430, 10393, 42579, 201, 268030, 10272,
    27154, 303686, 150253, 103034, 301585, 45789, 64686, 94232, 69889, 272228, 377, 78906, 94456,
    94119, 10661, 272309, 69388, 70405, 80069, 315972, 211444, 157960, 70521, 70264, 217634,
    222588, 49525, 169457, 272324, 10530, 35006, 1497, 61740, 94797, 177039, 34794, 193444,
    107247, 44686, 43685, 114880, 64729, 61605, 368553, 268096, 127400, 221081, 80018, 220391,
    228033, 13113, 105343, 284889, 64777, 53978, 28465, 35827, 123214, 158268, 12053, 111865,
    44646, 177301, 372480, 158982, 220154, 28864, 187078, 179427, 38257, 292437, 200267, 54174,
    411217, 131689, 177078, 311620, 4284, 110166, 41040, 67253, 105082, 123911, 82798, 291494,
    160784, 269623, 266853, 80583, 53792, 189549, 2296, 70606, 142802, 108383, 158132, 37969,
    39866, 28604, 61773, 49599, 2378, 170660, 127061, 288144, 209047, 101284, 29494, 71566, 13618,
    116239, 211793, 343932, 346724, 217767, 108919, 163585, 308968, 187427, 272464, 176958,
    151349, 109722, 2993, 201203, 277960, 15005, 73193, 152242, 137092, 226889, 187165, 386707,
    137217, 50730, 5375, 364428, 109575, 241269, 164585, 50940, 105553, 56387, 5444, 55114, 43189,
    159369, 108069, 143449, 272947, 144128, 412516, 262174, 54719, 170574, 270973, 31900, 212131,
    363980, 149089, 364113, 51253, 330014, 86069, 250910, 288503, 419629, 111733, 36932, 67714,
    20405, 269082, 245183, 390224, 355908, 260079, 414268, 165079, 88707, 357003, 408258, 234400,
    276259, 77037, 184413, 232119, 367156, 349560, 276491, 336803, 77319, 281309, 259979, 358959,
    246822, 314651, 34229, 284523, 377291]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39, 34361, 34351, 78784, 69619, 266355, 106977, 293757, 300212, 61564, 279242, 125511, 100754,
    64036, 157784, 64686, 61671, 150253, 270369, 94351, 94430, 27035, 161797, 111565, 10484,
    78906, 45789, 34522, 100664, 272228, 272324, 94797, 11286, 70264, 67004, 69380, 160868, 70405,
    377, 43685, 61740, 70996, 220391, 217634, 222588, 49465, 49525, 236088, 301585, 199190,
    293808, 1497, 70606, 287985, 42808, 80069, 279867, 44686, 293030, 1638, 95411, 205857, 42970,
    189500, 103338, 163585, 157960, 236142, 64777, 53978, 54060, 268223, 293908, 12324, 70521,
    53796, 43758, 158268, 39866, 1720, 53916, 221081, 177301, 104783, 189322, 81745, 54174,
    115054, 123748, 4284, 110166, 290083, 41040, 82798, 50376, 5280, 138886, 291494, 49856, 35827,
    108765, 112282, 310445, 52881, 11031, 44082, 123258, 95638, 268474, 12053, 280353, 101241,
    201560, 200837, 140114, 68428, 147444, 97429, 29494, 151244, 71178, 343932, 3975, 82001,
    38257, 308968, 272464, 2993, 200267, 226588, 299230, 201203, 277960, 167400, 128888, 137092,
    36457, 273380, 105422, 180917, 394223, 137217, 50730, 5371, 364428, 4265, 193754, 50940,
    56387, 291603, 73908, 108069, 272947, 294856, 262148, 300544, 85120, 412516, 153389, 262174,
    170574, 270973, 171113, 212131, 363980, 85521, 364113, 51241, 51253, 170623, 149496, 288503,
    105854, 315149, 36934, 6343, 267390, 352444, 269082, 323487, 309748, 162501, 255479, 415172,
    376509, 411406, 357003, 280557, 106351, 215087, 192871, 360036, 174258, 311923, 350973, 24200,
    234592, 91506, 77232, 281315, 249403, 322148, 246822, 78470, 106893]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [160676, 26685, 48221, 78784, 37539, 69619, 69672, 10071, 44556, 128471, 43601, 126940, 43628,
    100754, 45789, 44566, 10393, 284606, 37637, 208662, 111565, 205398, 94038, 157871, 112113,
    61671, 64036, 123080, 299006, 108775, 94232, 26768, 10272, 272228, 361591, 34794, 94458,
    103034, 94119, 10661, 129762, 123054, 312135, 139964, 79090, 315972, 266400, 272324, 400348,
    160784, 270044, 300282, 80018, 43960, 289950, 125230, 61605, 189455, 49390, 1497, 1765, 1638,
    1720, 111865, 63216, 64729, 169457, 193444, 338050, 28048, 266853, 52881, 44646, 114880,
    27687, 235523, 179427, 177039, 411217, 34530, 236142, 45865, 35827, 368553, 35062, 193502,
    123214, 49949, 205857, 199663, 294126, 180449, 344234, 29631, 167052, 178944, 277941, 223262,
    82266, 381001, 62299, 177078, 193726, 290083, 320678, 123909, 363980, 85521, 50376, 201531,
    291494, 269623, 101539, 129934, 291517, 310445, 53792, 189549, 2296, 158404, 142802, 70851,
    53916, 2378, 256044, 375295, 127061, 2511, 29494, 258462, 35517, 101325, 151283, 28864,
    346720, 127765, 108845, 40029, 169716, 107925, 194076, 299473, 272104, 229503, 84438, 128890,
    137092, 131689, 211951, 226889, 5375, 311620, 116502, 212045, 164585, 50940, 56387, 305039,
    15439, 241389, 65609, 242191, 108069, 84987, 278027, 105082, 63452, 262148, 15784, 15847,
    175828, 179415, 65702, 54705, 171113, 31900, 212130, 131410, 3647, 208811, 404923, 181925,
    67714, 357608, 224591, 390224, 385510, 165079, 359379, 106351, 358528, 419641, 419655, 99230,
    7984, 215087, 155167, 297011, 339131, 306986, 377398, 280605, 120918, 370262, 60451, 66076,
    276812, 257811, 397347, 259979, 292086, 78470, 359553, 289903, 334461]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [39, 114814, 34361, 34351, 160676, 78784, 93922, 69619, 93965, 34421, 63097, 150253, 34531,
    109179, 208153, 106977, 79079, 293757, 279242, 266355, 66925, 377, 100754, 178917, 27089,
    100664, 26923, 43847, 64036, 557, 260271, 282294, 127347, 69848, 94038, 300212, 123062, 61671,
    94351, 64686, 107767, 10484, 42532, 161797, 111565, 34568, 111514, 260671, 10419, 124456,
    303808, 66376, 10925, 125511, 260770, 385410, 299062, 236142, 205689, 94797, 42842, 64777,
    369109, 104553, 11286, 112182, 287985, 303859, 160868, 301585, 10597, 373912, 293030, 61740,
    114900, 109340, 259368, 27671, 95466, 136404, 150882, 281642, 70996, 221081, 42970, 37935,
    236088, 42781, 303805, 248593, 260835, 70521, 1638, 317576, 361395, 70026, 196009, 266581,
    10930, 70954, 129948, 80234, 67004, 220391, 205658, 69380, 42808, 70405, 287359, 79329,
    293908, 35201, 97341, 28238, 28402, 66982, 385129, 80069, 101539, 158209, 28217, 11031,
    129903, 43758, 95411, 11406, 147198, 168888, 343932, 226588, 269881, 54060, 49856, 377869,
    112282, 128709, 46126, 70872, 12324, 124917, 45381, 44082, 123258, 268474, 158268, 53916,
    12265, 139327, 3805, 28864, 2068, 206491, 367343, 329638, 136569, 292492, 329989, 83717,
    82798, 5161, 267651, 12315, 1382, 193502, 294036, 53796, 79617, 272350, 1782, 61809, 39151,
    103318, 39637, 205861, 54036, 1720, 103338, 69218, 68409, 103412, 415799, 355285, 68428,
    81745, 211641, 301873, 151244, 258446, 71178, 128641, 300396, 158461, 38232, 116239, 294192,
    127431, 3975, 112440, 163585, 162049, 337863, 54174, 82998, 4096, 109547, 221168, 326880,
    158595, 13314, 67484, 158687, 222204, 103782, 131636, 256094, 110101, 316129, 273380, 36469,
    115054, 95993, 190381, 123748, 185969, 279634, 83515, 365416, 16865, 15267, 301925, 369144,
    210996, 96936, 105756, 262148, 262174, 14682, 244185, 16212, 201501, 270845, 16280, 364113,
    208961, 51253, 30621, 50376, 138886, 117347, 108765, 261022, 266628, 198150, 208759, 158132,
    150610, 12053, 280353, 210730, 189322, 200837, 407897, 266895, 28764, 239762, 147444, 81768,
    13589, 43031, 344235, 378049, 250230, 37945, 101751, 81951, 71807, 82001, 108845, 308968,
    101796, 177375, 29687, 199887, 2885, 201100, 261190, 2993, 200267, 250156, 312888, 381001,
    247748, 130485, 80888, 161838, 200368, 167400, 130546, 128888, 84468, 242354, 212246, 36457,
    105422, 117591, 123388, 112763, 164530, 293669, 163637, 180917, 327209, 362052, 407621, 5371,
    419459, 4265, 193754, 170364, 290083, 313087, 381020, 16985, 267082, 291603, 338268, 84851,
    344157, 30155, 272947, 109872, 236278, 152594, 233932, 294856, 259759, 159473, 159502, 288119,
    82708, 300544, 144209, 179590, 197726, 53156, 164718, 97146, 113507, 171113, 56235, 85521,
    227886, 51241, 50391, 5280, 178419, 85891, 419212, 365543, 295144, 352057, 149496, 237257,
    182045, 56732, 335849, 6343, 419389, 258682, 57115, 87069, 331940, 110539, 87137, 267390,
    311304, 171905, 352444, 148834, 202700, 283215, 51267, 269082, 323487, 376458, 419429, 419679,
    309748, 162501, 354450, 88036, 255479, 289003, 358331, 75208, 177653, 401268, 251764, 367730,
    263874, 259447, 88824, 231493, 419234, 215054, 215087, 76113, 235613, 419259, 330547, 173426,
    409086, 297011, 89774, 231915, 360783, 417286, 406771, 309908, 184067, 276168, 186998, 192693,
    192871, 47663, 155784, 321054, 8999, 379252, 238481, 419684, 198099, 60066, 195116, 184442,
    174258, 311923, 349560, 350973, 225579, 419344, 388734, 91506, 134077, 168842, 391978, 412393,
    404727, 314544, 277172]
private theorem eq12c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 3, 1) (0, 1, 1)
  c12c0 = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [386137, 258027, 385960, 411986, 322148, 78470, 408252, 419302, 210715]
private theorem eq12c450 : m12c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 3, 1) (0, 1, 1)
  c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 3, 1) (0, 1, 1) (c12c0
  ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [69615, 26586, 62, 63075, 108714, 48508, 26984, 111317, 157784, 10401, 205598, 49251, 272392,
    199531, 127252, 10226, 38853, 61576, 285670, 35293, 150539, 199446, 150380, 45867, 28513,
    70530, 112561, 217634, 27431, 95138, 43944, 169225, 95020, 70611, 11591, 303901, 111353,
    252819, 273303, 341095, 378849, 389405, 41047, 38070, 101213, 49609, 300282, 158298, 403186,
    101222, 269967, 189500, 170653, 170679, 30807, 389756, 248892, 341060, 404019, 340055, 101353,
    236569, 105343, 54555, 253536, 280808, 136783, 31160, 299266, 341126, 305039, 240755, 4465,
    201327, 132770, 290295, 32116, 397463, 75271, 369934, 311381, 414572, 403658, 77771, 249403,
    78453, 419287]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [69637, 43579, 48508, 61564, 100695, 157784, 26861, 78892, 169403, 45353, 78906, 49251, 35811,
    94016, 317031, 270369, 279867, 80429, 910, 272324, 235255, 129696, 27195, 66364, 199531,
    294010, 28289, 302154, 35293, 360375, 222588, 129824, 129689, 79222, 43685, 49525, 341060,
    107090, 27431, 268223, 310445, 107968, 95020, 189500, 147303, 375284, 241207, 97429, 140094,
    189197, 211093, 360468, 378849, 389405, 4284, 110166, 98345, 181623, 109065, 34463, 103499,
    12130, 2298, 11075, 217634, 130320, 123278, 29411, 101666, 170135, 286925, 12768, 375447,
    379421, 248892, 360424, 272464, 273303, 164169, 54920, 201203, 137092, 278071, 299266, 137217,
    50730, 340994, 4229, 98038, 240755, 243921, 243950, 55891, 144096, 17176, 113439, 85120,
    412516, 16227, 188690, 36934, 305938, 166094, 360565, 408896, 172554, 285572, 311381, 419584,
    384605, 419698, 339487, 9559, 403628, 184904, 77232, 419404, 392118, 77771, 281315, 169114,
    249403, 281366]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69615, 26586, 62, 63075, 166770, 43579, 108714, 111317, 78906, 157784, 61564, 169403, 48449,
    112224, 205598, 368870, 270369, 235255, 45906, 28513, 222588, 127252, 150380, 112504, 70530,
    169225, 112561, 79853, 303901, 27431, 42645, 300282, 95020, 129782, 111353, 273303, 105343,
    378849, 389405, 109065, 104745, 12130, 35960, 124577, 2298, 150941, 403186, 49117, 217634,
    269967, 189500, 101666, 127750, 389756, 327253, 2020, 248892, 13931, 101353, 2237, 236571,
    294111, 304718, 15012, 14379, 278071, 341126, 236871, 181485, 72620, 243921, 243950, 316191,
    32116, 397463, 166094, 75271, 119567, 172554, 22767, 311381, 417558, 419584, 372380, 403658,
    392118, 77771, 285404, 92709, 281366, 139282]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [62, 69672, 127252, 44566, 48508, 169403, 100695, 517, 205598, 26861, 26984, 480, 78892, 26802,
    756, 10401, 260747, 315972, 49251, 768, 94143, 38853, 266459, 199531, 70530, 28289, 61576,
    150539, 129466, 360375, 79222, 285670, 294010, 302154, 35293, 49465, 129733, 45865, 95138,
    140098, 43944, 150941, 236318, 11591, 70443, 27195, 160784, 35960, 49609, 300282, 112548,
    70725, 70611, 80429, 179062, 40594, 189197, 95786, 105343, 31160, 273084, 4284, 63452, 266400,
    100909, 101213, 136935, 54070, 101222, 29411, 170679, 64128, 101666, 170135, 30807, 2519,
    12768, 167052, 340055, 209504, 236571, 54555, 82438, 250326, 136783, 278071, 393646, 127574,
    104982, 299266, 279624, 340994, 5382, 300342, 153257, 305039, 4467, 4545, 241389, 152619,
    17176, 242455, 54705, 132770, 3647, 392702, 32116, 383670, 397463, 305938, 407120, 408896,
    311381, 287301, 173679, 280605, 197132, 419584, 174084, 384605, 403628, 419404, 285261,
    258968, 146639, 78453]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [39, 63067, 160676, 48221, 34410, 93922, 43579, 69619, 63097, 193314, 284606, 205598, 78813,
    69799, 43847, 43601, 169403, 123054, 100754, 34467, 44566, 127347, 26802, 64036, 34530, 78986,
    260747, 61671, 112113, 49251, 260271, 282294, 107767, 268, 107093, 299006, 315972, 61605,
    34568, 26768, 157871, 79090, 61576, 94038, 123062, 112107, 37637, 100695, 94143, 756, 103054,
    338033, 10925, 10503, 70113, 27902, 221354, 360375, 43719, 27195, 94574, 199531, 300282,
    129466, 260671, 189455, 115430, 400348, 107841, 293185, 338050, 294010, 43960, 335150, 39318,
    46126, 79222, 27517, 128598, 45865, 150774, 63282, 35293, 188155, 101222, 288026, 193444,
    266400, 686, 1765, 291517, 205689, 44646, 236318, 111341, 104471, 385129, 64729, 199446,
    26861, 107968, 140098, 1638, 95638, 142802, 1782, 49949, 1720, 28289, 125673, 160736, 199663,
    289950, 12315, 139345, 63270, 61780, 80234, 112548, 281642, 125789, 208198, 280353, 199538,
    11591, 63216, 302310, 242278, 28021, 101539, 39843, 123214, 11031, 101014, 335507, 269932,
    12894, 82266, 62299, 160784, 269623, 266853, 293908, 129934, 53880, 129948, 45381, 11075,
    158065, 111394, 256044, 217651, 127061, 205733, 96284, 116239, 189197, 211089, 167052, 82912,
    54404, 71829, 236569, 103656, 337861, 351864, 95864, 82998, 151497, 221190, 130647, 131689,
    233758, 313088, 158800, 17176, 159502, 54705, 273621, 82798, 272089, 136935, 1121, 12324,
    53796, 189549, 11260, 36036, 37969, 205857, 49599, 2378, 292425, 240481, 181245, 101664,
    101302, 344234, 81223, 28864, 221138, 68634, 185842, 2068, 96395, 108845, 197398, 178944,
    71325, 226791, 209162, 201081, 209504, 162049, 107925, 2945, 223262, 187112, 163369, 170721,
    158673, 250326, 222204, 103764, 212206, 84468, 127574, 292492, 189805, 102129, 116502, 362064,
    126149, 273097, 149208, 299541, 299280, 300342, 73528, 280821, 218033, 4467, 147500, 241363,
    50973, 15446, 4545, 51002, 159470, 196234, 3367, 270580, 131099, 255854, 105756, 63452, 15784,
    144278, 55293, 123909, 41265, 171113, 164418, 82772, 294995, 220569, 132770, 149376, 5161,
    100909, 1474, 101213, 321884, 163821, 95660, 28558, 1694, 200837, 294126, 95711, 140218,
    170679, 299171, 170135, 147444, 2511, 2519, 379812, 286934, 200130, 206446, 270013, 346720,
    177375, 229447, 67407, 127553, 16409, 340883, 346182, 351637, 142968, 227813, 206586, 65355,
    272104, 200368, 72234, 84438, 128890, 31160, 226868, 143853, 178267, 229897, 170290, 15127,
    290922, 299266, 327209, 218295, 340994, 127882, 5382, 83398, 338136, 153246, 83493, 218028,
    212027, 50839, 50880, 244049, 355331, 180672, 130928, 15439, 408617, 144096, 304860, 84987,
    250520, 177939, 278027, 288363, 271615, 304514, 300660, 218089, 262148, 181093, 56019, 152717,
    123450, 98345, 85414, 45588, 131364, 262233, 31900, 212130, 140563, 84205, 85550, 270835,
    149089, 141087, 337380, 201531, 153087, 168968, 295144, 404923, 181925, 98499, 32116, 419719,
    182045, 198856, 398661, 98685, 344345, 57045, 108538, 213557, 230575, 6566, 351697, 137986,
    110600, 350543, 41549, 219090, 419731, 62639, 397463, 194733, 419744, 224483, 224497, 405899,
    414147, 357608, 227242, 224591, 360565, 408896, 88042, 7000, 341755, 289003, 344912, 110696,
    419767, 45634, 254808, 374902, 58223, 254597, 306388, 367730, 172664, 313779, 287768, 58340,
    21676, 106351, 316447, 376604, 89404, 7984, 338981, 215087, 400735, 237890, 297011, 417286,
    419783, 106542, 309908, 306986, 377398, 316493, 173665, 297139, 51618, 412790, 23092, 379630,
    419796]
private theorem eq17c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, 3) (0, 1, 1)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [128317, 419816, 391935, 128337, 210257, 211327, 280605, 120918, 76741, 155784, 174032, 384035,
    162720, 174084, 184405, 257481, 99709, 184476, 215814, 419334, 419827, 156232, 99861, 24405,
    99969, 246458, 193309, 403674, 24786, 216462, 366570, 156820, 387939, 257811, 342721, 258970,
    176621, 397347, 238817, 403889, 400591, 265578, 146639, 78453, 78470, 383451, 284523, 324974,
    359864]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, 3) (0, 1, 1)
  c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, 3) (0, 1, 1) (c17c0
  ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [111274, 298901, 60, 85, 94351, 68224, 205412, 108348, 10401, 27325, 93965, 161797, 94016,
    178917, 69848, 129733, 94470, 63136, 128563, 10471, 369109, 266355, 34745, 235272, 70026,
    161274, 112182, 39050, 220391, 222547, 236088, 11632, 71268, 301585, 53429, 61750, 54036,
    150525, 279879, 35925, 35086, 95148, 1335, 150941, 351616, 348630, 149158, 223524, 267651,
    35396, 10930, 97341, 266628, 199751, 161534, 70611, 103318, 12083, 28417, 250171, 40649,
    299355, 81869, 194047, 223265, 48976, 261401, 371271, 160933, 161943, 161838, 112733, 273380,
    117591, 83109, 83312, 236684, 153257, 137368, 66843, 127113, 201313, 132155, 387363, 261486,
    30474, 200705, 50391, 258682, 414140, 365101, 417088, 6971, 167778, 349261, 385510, 7468,
    202841, 297918, 238621, 281309, 382418, 259020, 239461, 419287]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [85, 69637, 10071, 43628, 93965, 266355, 69781, 205412, 178917, 94458, 26923, 34794, 78892,
    46034, 139297, 94016, 94470, 45789, 10393, 53429, 260770, 189457, 1150, 124499, 94232, 70026,
    111865, 317031, 267651, 377869, 43944, 39050, 94830, 303859, 125159, 34745, 94935, 279879,
    70111, 10909, 199465, 248820, 28048, 270044, 139964, 222547, 52970, 71268, 277941, 36307,
    177078, 303805, 35396, 260874, 35078, 136412, 125765, 95148, 112182, 150697, 42881, 250185,
    281662, 180354, 101184, 367343, 149158, 110091, 236779, 112733, 40212, 4348, 4645, 30513,
    150745, 63683, 293885, 161534, 103318, 150602, 29411, 229422, 29541, 179427, 177039, 40029,
    161883, 201100, 228190, 261190, 54421, 14119, 124665, 268601, 212469, 103782, 411217, 393646,
    211951, 36469, 117591, 29942, 83109, 244252, 170069, 4181, 164585, 313073, 66843, 46990,
    242191, 250509, 109872, 229753, 132155, 170574, 163274, 244185, 207306, 182847, 396134,
    414167, 349261, 191877, 385510, 7468, 202841, 378305, 407248, 328320, 419516, 245947, 380826,
    382258, 379252, 333035, 156215, 184904, 281309, 51966, 382418, 259979, 175514, 302894]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [114814, 62, 78784, 85, 94351, 93965, 66925, 109179, 178917, 266355, 129733, 108348, 10401,
    78892, 26923, 94470, 111565, 69848, 260770, 517, 79079, 66376, 301585, 69781, 179221, 150882,
    369109, 46034, 303805, 373912, 54060, 150941, 112182, 39050, 112266, 220391, 124456, 287359,
    70026, 248593, 279879, 248820, 260835, 28048, 377869, 35925, 124917, 43944, 103318, 54036,
    287985, 103393, 303859, 236088, 367343, 267651, 125765, 114900, 317576, 150697, 151244,
    348630, 71268, 46182, 223265, 48976, 149158, 110091, 103782, 256094, 236779, 239858, 364113,
    285670, 236142, 49856, 35396, 266628, 136404, 66982, 12265, 103338, 3805, 250171, 81768,
    211641, 375447, 229422, 299355, 82001, 187681, 279309, 201100, 261190, 54421, 80888, 268601,
    278071, 393646, 273380, 36469, 105422, 117591, 14444, 290069, 83312, 419459, 279634, 153257,
    66843, 291603, 132077, 108051, 4645, 201313, 109872, 259759, 244185, 50391, 341370, 258682,
    245183, 20757, 405885, 167778, 390224, 378305, 419571, 419584, 379252, 386888, 333035, 174258,
    367212, 156215, 358899, 60717, 382418, 239461]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [111274, 298901, 100770, 85, 68977, 68224, 43628, 94223, 69637, 205412, 266355, 161797, 94408,
    93957, 34794, 94016, 94470, 128514, 161274, 124499, 94232, 10393, 129733, 10471, 157798,
    46034, 139297, 39050, 220391, 236088, 34745, 108721, 94935, 303805, 70111, 1150, 150525,
    94830, 222547, 200091, 53429, 94458, 285670, 157914, 61750, 35925, 260874, 35086, 95148, 1335,
    126966, 226737, 282399, 281662, 67371, 236184, 149158, 177078, 394216, 30513, 35396, 150745,
    108876, 111865, 28417, 267643, 42881, 111369, 299355, 43031, 81869, 179427, 299221, 292505,
    160933, 161943, 168441, 103782, 236779, 112733, 393646, 143891, 196181, 83515, 153257, 102168,
    151737, 66843, 127113, 4645, 201313, 132155, 163268, 30474, 30667, 419841, 87725, 207306,
    365101, 371663, 349261, 385510, 202841, 374044, 328320, 216544, 281309, 371781, 302894]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 26603, 34353, 160677, 38775, 43562, 26685, 103, 93965, 217463, 111514, 69667, 27154,
    266336, 94430, 94232, 268030, 303686, 128484, 27089, 199190, 10272, 43624, 26768, 69361,
    196411, 78906, 242108, 129689, 34467, 239, 208122, 103034, 557, 377, 104091, 260741, 94269,
    27195, 34697, 34794, 69916, 400, 293777, 94456, 79001, 10377, 139976, 111303, 169457, 211444,
    104525, 293803, 375997, 272248, 351837, 95454, 107247, 10622, 70070, 10521, 10530, 94537,
    10661, 279884, 27431, 10718, 115430, 266383, 35006, 136277, 103229, 249576, 179221, 703,
    95466, 2296, 35293, 70264, 80167, 27538, 27669, 221055, 319343, 43685, 96128, 124925, 266536,
    80206, 220125, 49463, 69388, 114880, 53740, 228033, 139316, 107250, 70386, 375413, 285658,
    242278, 1215, 247970, 39059, 79678, 39389, 44686, 48925, 272089, 142828, 1497, 268096, 142802,
    127400, 111867, 195263, 302145, 412986, 211534, 180227, 44019, 269623, 158200, 80232, 53792,
    61726, 64779, 70684, 150963, 79617, 268474, 158279, 1662, 158936, 3726, 94629, 28489, 261032,
    10930, 125765, 79947, 115762, 151021, 169545, 198150, 63705, 70592, 95660, 36036, 108367,
    35036, 368555, 229060, 293885, 112334, 35922, 30731, 150610, 49572, 2274, 35201, 1117, 54070,
    346724, 208895, 315713, 13113, 71881, 30967, 42978, 95694, 104579, 169813, 158982, 71566,
    255886, 81194, 28784, 300371, 302524, 364397, 176873, 12890, 176029, 343922, 261559, 177260,
    288174, 101342, 81324, 268279, 167052, 82001, 247990, 322712, 201040, 235715, 196074, 268304,
    4046, 2993, 300089, 82420, 181288, 61935, 50596, 169658, 130505, 110091, 107391, 31123,
    151626, 218278, 83246, 389545, 189769, 386707, 170019, 50730, 152440, 212041, 116949, 40970,
    243893, 140788, 144128, 212618, 273528, 51080, 3517, 49020, 72670, 147577, 147597, 350921,
    161642, 105287, 148978, 357750, 28741, 97353, 3773, 29404, 170660, 255871, 116677, 288144,
    81768, 13589, 82853, 97479, 221135, 71632, 211793, 2010, 71662, 101751, 243741, 96395, 108919,
    294442, 247092, 97573, 372203, 189239, 187427, 272464, 44835, 279309, 95833, 222396, 95866,
    211876, 29775, 95903, 107370, 147384, 71446, 379856, 142244, 301829, 73108, 258505, 130564,
    233724, 212469, 273366, 152267, 137092, 217843, 147693, 212335, 343691, 223366, 40281, 97991,
    241303, 259274, 147755, 290205, 31400, 159383, 212746, 126017, 288322, 144096, 62351, 201742,
    105082, 152587, 288363, 30198, 131056, 132155, 131099, 295064, 375456, 301996, 348538, 312211,
    97121, 113511, 40479, 40480, 117300, 144486, 250581, 218168, 84201, 143713, 340098, 259621,
    248255, 205894, 85601, 375434, 29411, 269997, 97407, 258446, 35529, 46801, 294244, 96431,
    117973, 277892, 267032, 116005, 259185, 14967, 229503, 103790, 212206, 15044, 185941, 136795,
    273009, 278100, 187786, 249588, 15127, 190082, 112763, 97819, 189805, 153208, 362051, 407623,
    164564, 44272, 236701, 73620, 40333, 117767, 43189, 140824, 67253, 72544, 16944, 15394, 49004,
    16978, 115132, 65588, 149262, 273180, 5513, 105633, 321306, 244098, 4708, 411341, 151928,
    181093, 304569, 30246, 82738, 62355, 153360, 270826, 3556, 186725, 51197, 74022, 96081,
    131489, 376110, 346822, 51253, 35461, 255544, 243150, 272580, 350420, 381618, 282445, 108955,
    243795, 14311, 147462, 15005, 273380, 170267, 102033, 73344, 320169, 175923, 181384, 170402,
    84802, 31300, 326678, 73742, 84835, 241363, 66581, 63411, 31525, 397877, 241407, 144209,
    248021, 55526, 31900, 171292, 305073, 419212, 126418, 181848, 362312]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [305140, 123948, 171449, 290315, 239950, 190883, 113758, 419865, 419883, 256150, 419899, 419916,
    86449, 335788, 274099, 171708, 148142, 313345, 32137, 365734, 348911, 244818, 182285, 63846,
    36932, 334383, 230555, 133588, 57131, 322077, 87069, 419922, 419950, 419953, 333809, 354820,
    245054, 57553, 393900, 20207, 419972, 365809, 419991, 337216, 230783, 146184, 410722, 210050,
    305962, 302749, 172107, 6838, 227149, 74606, 387703, 420011, 325940, 283282, 270277, 420024,
    286726, 214265, 196328, 230955, 227255, 312449, 214310, 296458, 191676, 228623, 393081,
    352687, 352703, 362883, 420042, 418388, 222328, 389068, 7167, 251672, 340424, 338548, 374884,
    119467, 248625, 177653, 315886, 285797, 346349, 263751, 420063, 260079, 7327, 417918, 355929,
    7436, 296567, 306355, 397509, 47449, 418820, 326736, 231385, 357003, 315891, 398015, 360255,
    345193, 58505, 330074, 291856, 280547, 315388, 41784, 51433, 420064, 260580, 291116, 255248,
    252137, 267479, 378081, 275380, 177727, 120078, 183784, 306734, 8002, 286368, 120142, 407284,
    124256, 128109, 76012, 8156, 155099, 391003, 22552, 394814, 243260, 420083, 275915, 173518,
    389662, 301111, 302061, 120498, 353012, 228731, 249122, 44994, 22853, 363293, 377398, 108189,
    283889, 129603, 394963, 364105, 155454, 23030, 311914, 392348, 76567, 420108, 210261, 203409,
    414859, 192685, 241699, 418254, 286758, 334037, 289345, 59705, 240886, 420112, 375550, 203467,
    339235, 419531, 286440, 23515, 419017, 369450, 8995, 286454, 286476, 360982, 155919, 289509,
    184342, 257429, 168100, 108196, 347620, 60066, 289563, 60087, 375050, 349560, 420128, 417488,
    377746, 23807, 165359, 409208, 311556, 348566, 287156, 349796, 276757, 336803, 420146, 271212,
    24450, 168825, 420174, 394048, 420183, 185073, 342550, 91884, 111113, 106704, 77735, 366528,
    329191, 216524, 403737, 257832, 363534, 384778, 265391, 252324, 420198, 216683, 225923,
    404727, 246641, 281325, 386280, 25133, 411294, 265500, 238812, 219832, 252424, 376989, 25394,
    353550, 134886, 204624, 315519, 279800, 239011, 316884, 420209, 107740, 298321, 381309,
    373886, 322189, 382869, 394112, 287434, 404773, 298453, 163695, 135512, 298723, 408253,
    226358, 357681, 415619, 277764, 185593, 329577, 371880, 298862]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [315678, 114814, 93922, 9990, 69637, 43579, 178917, 78813, 94286, 66925, 69687, 150253, 26861,
    78824, 27270, 10030, 94016, 27257, 10393, 94182, 10156, 34671, 26923, 79063, 94119, 768,
    10419, 34580, 26955, 220097, 128504, 61576, 78892, 124456, 107841, 45353, 272228, 586, 222027,
    193432, 268037, 52637, 272149, 299042, 303844, 103152, 221081, 258391, 107054, 308864, 303805,
    317031, 272324, 714, 11260, 129797, 28289, 802, 259580, 104227, 279846, 35861, 12130, 1299,
    136404, 105256, 222588, 70800, 10944, 11075, 79836, 112182, 52732, 43738, 195988, 100909,
    100993, 163821, 205855, 114900, 49525, 70405, 291494, 103290, 28078, 310445, 158268, 317100,
    64662, 158209, 53854, 107968, 68531, 95410, 70851, 299133, 177301, 2641, 35825, 1573, 1474,
    52881, 74276, 331688, 170135, 200866, 81951, 13836, 186672, 338088, 131636, 278071, 95614,
    393646, 3051, 113167, 83493, 198707, 46959, 117801, 268432, 284889, 109872, 144278, 282604,
    80573, 128717, 95247, 272350, 64919, 61809, 1694, 28136, 294285, 2378, 199819, 348722, 2507,
    54216, 372480, 127513, 36237, 228087, 104858, 127431, 163118, 104906, 151349, 109534, 2945,
    243753, 200287, 129480, 46391, 50116, 338004, 81564, 200361, 397524, 405697, 343332, 357155,
    124689, 233870, 360468, 96738, 170281, 16561, 137217, 311620, 84606, 117680, 300506, 153271,
    105525, 131979, 110166, 68696, 74518, 273122, 17006, 4549, 415018, 30155, 273486, 45559,
    82708, 132248, 43271, 365474, 266816, 131358, 54719, 273621, 170574, 104725, 304999, 212131,
    30586, 208811, 50377, 12287, 97308, 261022, 136935, 11493, 28402, 280398, 208176, 149030,
    266895, 12645, 147328, 147303, 375295, 103438, 197597, 158461, 330272, 346718, 151283, 13801,
    243644, 107335, 55644, 71325, 13047, 127783, 71847, 186927, 71358, 280936, 117431, 28968,
    164169, 54537, 80823, 38377, 73093, 222204, 244233, 131617, 143797, 167428, 36469, 35704,
    290069, 187165, 178273, 82583, 170000, 83312, 249774, 280134, 273410, 317780, 310235, 69244,
    4393, 130897, 180672, 15356, 218041, 159369, 170907, 3241, 200450, 267082, 84851, 127121,
    4645, 250520, 196234, 161997, 151915, 36625, 209660, 218427, 197726, 123911, 65749, 67317,
    41288, 98370, 139170, 47178, 287257, 220864, 5161, 168955, 313145, 244389, 402675, 380317,
    416306, 190934, 198856, 288503, 262678, 56690, 133174, 309340, 378990, 408745, 348918, 145608,
    6625, 309543, 283142, 374213, 194582, 256552, 323328, 395776, 331474, 412900, 420232, 367563,
    420240, 327853, 420261, 296278, 420273, 420300, 167742, 74932, 163288, 251576, 318169, 338423,
    88136, 316344, 119305, 390224, 75357, 355908, 400460, 411866, 183305, 32874, 58407, 395977,
    418416, 347011, 7768, 88816, 360640, 291882, 386761, 58681, 47471, 407248, 391818, 8222,
    328320, 361251, 419516, 198018, 311381, 41880, 184067, 8823, 220967, 37207, 162709, 360059,
    77037, 414876, 412636, 47688, 203689, 215847, 264953, 392772, 372380, 403628, 77319, 60698,
    384271, 42084, 91713, 225649, 134122, 324501, 420311, 234648, 290613, 42167, 51966, 25039,
    25148, 317235, 326590, 240571, 148469, 138318, 92590, 188200, 246822, 378663, 314627, 314651,
    301491, 25678, 277401, 162932, 25756, 370519]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [157769, 78932, 346, 61605, 61564, 235255, 107090, 127347, 139851, 64686, 37561, 282294, 268,
    94359, 66376, 94143, 128471, 100695, 43847, 260671, 169403, 48508, 124436, 260271, 53451,
    168474, 27660, 267945, 303824, 69781, 27411, 271366, 243486, 42842, 199531, 100741, 287359,
    53490, 136244, 236327, 199663, 205621, 10053, 279565, 79174, 94921, 66364, 79490, 39192,
    128733, 70954, 1833, 42771, 186591, 247080, 104431, 70698, 80585, 266628, 101014, 158132,
    351630, 310450, 3908, 321347, 116252, 255666, 55911, 70884, 94997, 12179, 104542, 158370,
    3705, 112514, 64797, 61780, 111851, 80429, 28558, 5308, 94799, 229036, 271481, 68409, 101666,
    81144, 284715, 101387, 14119, 339678, 419459, 181421, 4284, 304860, 304344, 294856, 195720,
    209316, 153042, 5255, 266853, 1150, 129903, 108383, 303710, 12053, 150400, 272517, 211627,
    181245, 54799, 211063, 101712, 13618, 200958, 71585, 235523, 163909, 117411, 68632, 239790,
    67179, 67413, 261190, 200267, 3019, 14128, 62291, 299230, 130040, 80888, 12584, 236439,
    211918, 72234, 268601, 73193, 84468, 242354, 143853, 178267, 83109, 389149, 73528, 105553,
    186011, 240755, 190400, 72575, 4606, 108069, 84949, 262131, 272947, 30183, 55995, 83717,
    31582, 259082, 266835, 281099, 16300, 393806, 391433, 420328, 369812, 418793, 253305, 7402,
    370872, 251830, 114375, 222119, 329789, 173533, 375899, 120899, 189016, 297291, 60055, 297709,
    234592, 359470, 350645, 359491, 91863, 146497, 385960, 141627, 92777, 48429, 161758, 138446,
    291242, 363708, 359235]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8, 298910, 10002, 48117, 66778, 346, 26637, 266331, 61564, 94296, 10200, 34511, 64035, 94359,
    147107, 70216, 10234, 157784, 39274, 94008, 66376, 27660, 27411, 1082, 291479, 104179, 215,
    69781, 260788, 38868, 49251, 42849, 10848, 346698, 80398, 199663, 222485, 27873, 233644,
    42790, 150400, 42781, 53943, 80484, 1283, 294036, 70531, 1782, 124497, 49117, 241318, 80585,
    1146, 49623, 44082, 199769, 5308, 189559, 282382, 12608, 81144, 299399, 198673, 81382, 83092,
    389149, 142340, 164537, 272947, 131365, 149383, 16300, 10049, 186587, 70698, 268222, 12003,
    80381, 108383, 38987, 54042, 139964, 27837, 109631, 228328, 284801, 161842, 13661, 186354,
    344051, 14852, 404024, 299435, 303143, 178060, 71365, 12449, 195859, 330190, 304405, 312970,
    167166, 107440, 181421, 229946, 170847, 243909, 130855, 267882, 144077, 390696, 85719, 31513,
    278027, 304870, 164326, 55995, 273223, 344261, 171207, 31582, 229626, 162378, 127900, 153034,
    74092, 237570, 274421, 19607, 333806, 118764, 219063, 420343, 119087, 352599, 75059, 420328,
    183288, 258826, 401331, 192112, 154566, 332769, 89711, 225241, 120925, 347576, 9131, 232133,
    216180]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [93888, 166770, 48117, 26637, 94296, 61564, 268, 37561, 169403, 127347, 64686, 48509, 107090,
    129144, 34511, 94143, 10200, 139851, 66376, 260671, 69781, 64035, 42842, 43847, 161242, 39274,
    226465, 38868, 168390, 124491, 103061, 70216, 287359, 235255, 260271, 157784, 53451, 222485,
    260788, 233644, 293175, 70698, 11286, 271481, 104179, 94921, 66364, 42781, 271366, 128733,
    294036, 266628, 288037, 123258, 49117, 268073, 321347, 153181, 10599, 109249, 186591, 1283,
    351630, 42790, 29389, 67093, 198673, 52997, 330190, 83092, 419459, 83465, 181421, 272947,
    294856, 195720, 344261, 16300, 80484, 104745, 72779, 53789, 80558, 293030, 1146, 269907, 5308,
    12053, 189559, 12608, 68409, 12365, 211062, 3908, 81144, 161842, 13618, 71585, 206409, 169174,
    211816, 360424, 299435, 303145, 81382, 12449, 109722, 158178, 164179, 66539, 208282, 31018,
    181297, 80888, 12584, 73124, 168565, 143790, 84468, 178267, 83109, 389149, 97735, 124750,
    279656, 127660, 108069, 84949, 55999, 83717, 31582, 73998, 270845, 153042, 191018, 6343,
    348981, 333806, 386416, 172682, 192112, 283728, 89709, 329789, 120453, 225241, 320332, 379214,
    60055, 232133, 234592, 359470, 359491, 24512, 91863, 368083, 375573, 161758, 277387, 138432,
    265760, 102943]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [48101, 34340, 26637, 100677, 129144, 10200, 103061, 61605, 94143, 128471, 260271, 43847, 27064,
    169403, 49251, 215, 282294, 104069, 127347, 136265, 38868, 94921, 136244, 236327, 291479,
    271470, 260681, 64035, 34530, 300231, 104431, 139964, 28048, 124499, 199663, 157798, 94359,
    39274, 53943, 80585, 168478, 3742, 94799, 150400, 95281, 220405, 94010, 70781, 64797, 1150,
    49623, 61780, 63683, 101614, 44646, 282382, 299435, 81382, 209535, 266741, 43087, 330190,
    357799, 131365, 10049, 186587, 293844, 70698, 45218, 71089, 101014, 1833, 95277, 108383,
    12608, 68409, 272517, 109631, 211627, 97376, 228328, 112633, 181245, 54799, 116142, 101284,
    320461, 178944, 340055, 178060, 67179, 67413, 255741, 14128, 62291, 158178, 164199, 270811,
    211918, 72234, 95965, 31149, 110110, 84468, 178267, 389149, 142340, 229923, 181421, 229946,
    4250, 73528, 180992, 72575, 267882, 46990, 304860, 84987, 31513, 278027, 304870, 30183,
    304344, 344263, 209316, 363941, 4978, 281099, 31990, 32025, 191018, 353912, 394477, 274421,
    118764, 311758, 219063, 324171, 397164, 264572, 189016, 9131, 328882, 378235, 235358, 216180,
    359470, 350645, 302429, 368111, 42337, 146497, 326493, 358982, 292106, 134935, 141627, 52270,
    277387, 373330, 420357]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8, 298910, 9971, 66879, 48117, 10002, 26637, 66778, 52558, 37539, 280295, 27257, 34511, 266331,
    34383, 157784, 10234, 43606, 107018, 346, 147107, 42569, 94286, 78824, 10030, 10049, 10156,
    64035, 301745, 78986, 26802, 104335, 272228, 70216, 27290, 10419, 94008, 44634, 222027, 42849,
    27411, 291479, 104179, 10128, 124456, 268037, 53520, 157995, 802, 49251, 354, 312809, 70698,
    221081, 258391, 891, 871, 94119, 44082, 199663, 39193, 10673, 42708, 129777, 270574, 42790,
    187502, 959, 640, 186587, 101614, 317051, 284714, 290997, 27873, 115784, 70800, 80398, 81382,
    208897, 80484, 44035, 1150, 193878, 177301, 107306, 44131, 81351, 178060, 291549, 71365,
    82229, 53943, 268222, 45218, 35861, 260945, 95104, 95247, 158255, 12003, 49623, 52895, 44078,
    68531, 95277, 80429, 36028, 208198, 299133, 205882, 189559, 1848, 44118, 12608, 170135, 54216,
    354405, 197587, 169176, 284695, 250257, 13836, 125255, 14852, 404024, 261347, 198673, 48345,
    127826, 82502, 83092, 278071, 35704, 143879, 151689, 16563, 178987, 17180, 268459, 31580,
    266816, 162378, 131514, 35825, 35063, 39125, 72779, 95194, 70531, 11059, 35133, 80381, 108383,
    10944, 28278, 64949, 105275, 140199, 266895, 147328, 378819, 96227, 180533, 209035, 228328,
    101681, 268124, 117956, 372480, 81812, 127513, 127431, 163929, 321405, 311544, 299435, 2842,
    159105, 13047, 303143, 321372, 12449, 237091, 397524, 304709, 164492, 299534, 211951, 304405,
    44707, 233895, 312970, 150088, 167166, 212490, 15162, 217863, 240587, 268663, 65051, 40888,
    97890, 83454, 279634, 273410, 39800, 102186, 130855, 84765, 229515, 69244, 166355, 15363,
    105619, 53134, 211016, 132060, 249528, 85719, 278027, 40352, 164326, 261683, 55995, 82708,
    273223, 344261, 17224, 131358, 229626, 137603, 304361, 304999, 201462, 123469, 131458, 17683,
    287257, 126413, 149383, 16300, 5146, 168955, 348753, 402675, 316744, 198398, 378976, 19311,
    258617, 287833, 6533, 274421, 420370, 118764, 182727, 242551, 267768, 420343, 420300, 164844,
    416052, 263632, 47401, 381971, 400460, 258826, 263921, 360640, 313818, 386765, 328091, 334783,
    406496, 245774, 227449, 184188, 420396, 347576, 249206, 9131, 60060, 174178, 232133, 260413,
    372187, 77319]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [93922, 9990, 61564, 310425, 94296, 94182, 95520, 222588, 260997, 34671, 45353, 103152, 308864,
    195988, 70851, 105256, 139964, 10200, 291494, 80585, 28114, 1782, 208176, 27837, 282382,
    284801, 117801, 43271, 310725, 272324, 64662, 12287, 310445, 205855, 150400, 282427, 13661,
    71699, 243644, 280120, 186927, 151349, 36469, 126107, 290069, 160986, 170847, 68696, 390696,
    301954, 272947, 123911, 220864, 380317, 348918, 19607, 333806, 176234, 327853, 296278, 162487,
    183305, 32874, 420403, 361251, 8665, 120925, 37207, 210347, 232071, 203689, 215786]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [52536, 470, 267, 100677, 27150, 34641, 43677, 34614, 27078, 94182, 299100, 138, 49425, 198494,
    35852, 38897, 27613, 271373, 72795, 27837, 34671, 310425, 26734, 281605, 80585, 49120, 52953,
    185867, 10200, 12287, 35041, 11693, 188386, 5309, 150400, 64960, 97376, 181238, 284801, 13661,
    185782, 151349, 143756, 131591, 73272, 84518, 160986, 170847, 316714, 301954, 123909, 18151,
    241439, 50338, 295200, 333806, 352483, 371283, 219142, 420403, 420419, 215786]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [114814, 470, 61564, 169403, 53394, 34641, 34614, 48509, 293465, 26734, 199226, 95520, 27837,
    299100, 138, 308864, 35852, 105256, 10200, 291494, 123258, 28114, 49120, 71268, 55665, 16559,
    200417, 260835, 70872, 115705, 64960, 29389, 308910, 284801, 13661, 71699, 97534, 186927,
    151349, 73272, 84518, 36469, 126107, 124712, 68696, 144015, 188519, 272947, 365474, 123909,
    18151, 127679, 50338, 19607, 333806, 19624, 352483, 219142, 176234, 327853, 420439, 256819,
    409546, 7468, 120925, 37207, 366308]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [48101, 34340, 199433, 9990, 27078, 34641, 100677, 299100, 94182, 42741, 34671, 38897, 271373,
    27837, 107054, 280966, 310425, 310725, 80585, 48908, 43749, 72795, 208176, 49120, 282382,
    185867, 195693, 12285, 188386, 150400, 64960, 97376, 282427, 143158, 143243, 163646, 160986,
    312694, 316714, 301954, 36700, 123909, 220864, 218623, 19268, 19607, 388366, 404284, 90179,
    297113, 8665, 420419, 210347, 179843]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [315678, 114814, 53379, 10002, 93922, 66778, 26637, 48117, 34511, 108348, 301745, 94296, 27257,
    94286, 34614, 26923, 235255, 10156, 10200, 104179, 10234, 768, 157784, 61564, 27270, 44634,
    26955, 10128, 48509, 38876, 10419, 94223, 26734, 64035, 215, 138, 169403, 39274, 272228,
    70216, 220097, 226465, 66376, 222027, 26802, 45353, 70167, 10848, 27411, 11286, 10049, 52637,
    123258, 627, 53630, 160709, 124456, 586, 308864, 266407, 112207, 78892, 66364, 70698, 124497,
    49117, 303859, 222588, 70044, 291494, 222485, 1283, 48846, 221081, 189474, 270574, 114900,
    268073, 70405, 42781, 27873, 186591, 115588, 294036, 12003, 44082, 68531, 95285, 115784,
    260945, 1146, 101614, 272324, 35827, 35861, 35063, 101553, 288037, 199769, 105256, 11075,
    3742, 49525, 372480, 80484, 260835, 12179, 233644, 70800, 310445, 70531, 80381, 28114, 95410,
    10944, 189559, 12365, 54216, 128641, 13661, 13836, 186927, 66539, 341095, 126107, 164537,
    272947, 365474, 104745, 12112, 300359, 293908, 95247, 11493, 28402, 5308, 105275, 12608,
    12645, 147328, 228328, 348722, 170135, 200866, 101681, 236494, 3908, 127513, 81144, 71585,
    197587, 158461, 330272, 354747, 151283, 13801, 194052, 127431, 163929, 311544, 293607, 299435,
    198673, 2842, 36296, 13047, 2879, 127783, 151349, 81382, 82229, 242146, 266741, 164169,
    299230, 270809, 397524, 143776, 83092, 278071, 360468, 35704, 389149, 151689, 15162, 170847,
    74518, 170434, 158798, 170473, 401981, 344261, 268459, 31582, 162378, 304999, 131514, 103290,
    12287, 72779, 53789, 128717, 28664, 70872, 293030, 54042, 243687, 103551, 272545, 177385,
    29389, 36102, 266895, 96227, 109501, 211062, 268124, 248905, 81812, 346718, 169174, 303991,
    71699, 404024, 261347, 198557, 71325, 29687, 151147, 95786, 117431, 321372, 12449, 312888,
    14128, 158178, 46391, 13291, 208282, 280085, 181297, 80888, 101910, 96650, 81571, 330190,
    168936, 261908, 130670, 36469, 273027, 304405, 290069, 187165, 16559, 84632, 65433, 40888,
    242369, 83454, 279634, 270181, 46959, 300506, 243909, 130855, 290088, 68696, 144015, 255767,
    343433, 69244, 286263, 4393, 180672, 252894, 139487, 365519, 170907, 200450, 211016, 127121,
    249528, 186031, 278027, 179564, 288119, 55999, 218427, 229626, 266835, 47136, 98370, 54741,
    31941, 3648, 420449, 190658, 348825, 380317, 198398, 420465, 335722, 375390, 420493, 191018,
    274139, 397731, 348918, 394490, 213495, 6533, 333806, 374213, 256552, 195919, 389032, 197939,
    62667, 102515, 176234, 420240, 327853, 420300, 338377, 47401, 74932, 163288, 128072, 318169,
    364546, 119305, 355046, 420509, 420439, 183288, 183305, 51395, 21726, 192112, 360640, 357019,
    386765, 328077, 89438, 287340, 155030, 283728, 76060, 89711, 419516, 198018, 120453, 22805,
    363269, 306937, 76333, 227449, 320332, 90045, 120925, 347576, 184375, 307316, 392412, 232133,
    372187, 204330, 77319, 134139, 297828, 406282, 91863, 392118, 368083, 48780, 165615, 285918,
    122230, 138318, 232887, 134906, 42380, 385960, 188200, 314627, 238955, 138432, 265760, 62874,
    162932, 25756, 102943, 397379]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [93888, 166770, 45157, 48449, 43579, 69637, 10030, 37561, 107090, 42842, 301585, 127347, 26861,
    128504, 351630, 53451, 27052, 317031, 52818, 470, 193432, 261022, 205855, 289985, 271366,
    1474, 128733, 136404, 354392, 361629, 109722, 117506, 83109, 153181, 279656, 45559, 36625,
    294995, 149383, 226733, 79685, 103499, 268223, 45218, 12130, 52881, 193878, 158268, 317092,
    211611, 199819, 200943, 104841, 13773, 71268, 14852, 360424, 71845, 338004, 84468, 168621,
    105408, 278128, 113167, 311620, 181421, 362150, 131979, 268432, 96947, 131086, 195720, 82708,
    83717, 370727, 266816, 123911, 170574, 139170, 47178, 208811, 267200, 247294, 6343, 380374,
    358125, 32533, 332268, 296278, 420273, 420513, 402092, 382034, 88816, 214866, 329789, 225241,
    184067, 174258, 165942, 234592, 276843, 383461, 354353, 161758, 320133]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8, 298910, 9971, 37539, 52558, 45157, 66879, 166770, 38766, 10030, 43606, 280295, 34383, 48449,
    53394, 346, 27052, 107018, 69746, 53520, 802, 78986, 49251, 640, 94119, 42943, 27290, 199226,
    312809, 470, 94008, 268222, 45218, 35852, 44035, 95104, 101009, 44078, 205882, 317051, 354405,
    71268, 14852, 178060, 284714, 200417, 42849, 103499, 128735, 42790, 258391, 44118, 378819,
    209035, 117956, 250257, 84495, 44707, 143879, 312970, 124712, 229515, 161580, 53134, 84987,
    56454, 266816, 123911, 149383, 267200, 258617, 19624, 267768, 219142, 7468, 258826, 291882,
    375358, 174178, 393590, 234592]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [93888, 166770, 52558, 45157, 48449, 43579, 38766, 53394, 69637, 42842, 69746, 42943, 163748,
    37561, 94119, 301585, 26861, 127347, 115527, 63108, 292404, 107090, 53451, 27052, 317031,
    351630, 248199, 470, 354, 271366, 43758, 289985, 139944, 109722, 194082, 84495, 83109, 153181,
    279656, 151947, 149383, 157817, 109269, 103499, 268223, 45218, 12130, 1474, 128735, 196114,
    142186, 101009, 44078, 158268, 71038, 308910, 101278, 104841, 29608, 14852, 284714, 164133,
    338004, 15033, 168621, 278128, 15218, 362150, 73562, 84987, 96947, 83717, 267200, 6343, 19624,
    358125, 332268, 219142, 74821, 402092, 88816, 214866, 341932, 329789, 393590, 165942, 276843,
    259357, 407511, 320133]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8, 298910, 9971, 66879, 52558, 266331, 43579, 69637, 10030, 34671, 94182, 346, 26861, 802, 640,
    27837, 104335, 49251, 147107, 43738, 317031, 1082, 157817, 94119, 195988, 317051, 44131,
    94008, 44078, 61809, 70851, 42790, 258391, 14852, 178060, 284714, 241318, 43271, 56454,
    131365, 61576, 42849, 268222, 261022, 52895, 80398, 282382, 354392, 209035, 199819, 354405,
    13773, 299399, 71845, 109534, 222204, 117506, 44707, 143879, 312970, 142340, 53134, 45559,
    137486, 273223, 197726, 266816, 137603, 123911, 170574, 149383, 208811, 220864, 295019,
    295307, 378976, 19311, 258617, 19607, 118764, 219063, 267768, 296278, 420273, 258826, 313818,
    361251, 184067, 210273]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [48101, 8, 298910, 34340, 10002, 66778, 26637, 93922, 27257, 9990, 27078, 10234, 68222, 178917,
    10049, 10030, 94182, 78986, 64035, 147107, 100677, 94008, 136265, 34671, 38868, 268037, 802,
    236327, 79063, 42708, 139964, 27837, 104335, 61605, 27873, 107054, 199663, 49251, 310725,
    44646, 291479, 310425, 195988, 42741, 187502, 128504, 272228, 186587, 70698, 268222, 80585,
    44082, 208176, 53943, 28078, 101614, 1833, 205855, 129777, 150400, 241318, 158209, 95352,
    49623, 95277, 1782, 177301, 331688, 44166, 247167, 48345, 81382, 64662, 150708, 52813, 70781,
    1150, 52881, 36028, 3742, 205882, 404024, 280120, 220496, 178060, 291549, 54448, 109813,
    209316, 144278, 282606, 131365, 223062, 208811, 220864, 74092, 12285, 45218, 35825, 35861,
    39125, 261022, 128717, 1283, 95194, 136404, 95247, 12003, 101014, 28114, 95410, 108383, 10944,
    299133, 107306, 267684, 282382, 140199, 12608, 193895, 272517, 109631, 266895, 12645, 378819,
    96227, 228328, 282427, 285494, 71807, 299435, 221160, 71358, 255741, 28968, 237091, 397524,
    262327, 217972, 95965, 293476, 357165, 330190, 83092, 278071, 360468, 299534, 142340, 244045,
    212490, 178987, 113167, 268663, 160986, 325218, 115083, 143356, 5382, 65051, 40888, 312694,
    288197, 229946, 46955, 170364, 167476, 74518, 84768, 166355, 50187, 117801, 161602, 105619,
    4549, 168624, 301954, 31513, 278027, 304870, 284889, 67528, 164326, 45559, 41163, 85760,
    17180, 164350, 344263, 171207, 131358, 123911, 170574, 171113, 104725, 181182, 127900, 241439,
    282613, 50377, 168955, 348753, 416306, 86821, 378976, 418730, 274421, 271057, 118764, 183955,
    420540, 361251, 419506, 313942, 324171, 184067, 297113, 22967, 372435, 22988, 420553, 411566,
    238285, 339218, 245947, 90495, 8665, 210273, 37207, 420568, 249206, 420582, 9131, 328882,
    367194, 378235, 179843, 314344, 77319, 60698]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [69687, 69637, 37539, 112127, 43579, 94286, 34530, 10393, 10198, 26861, 34616, 94143, 45353,
    124456, 10419, 768, 112159, 28048, 127347, 271470, 124499, 176834, 169403, 43749, 43738,
    70800, 280362, 72234, 110110, 103488, 199232, 163821, 310445, 71089, 48908, 168478, 64919,
    72795, 11075, 147328, 211621, 181245, 178944, 71325, 340055, 13047, 67179, 164111, 82252,
    233870, 143243, 163646, 127584, 3069, 105525, 218427, 167627, 201480, 244389, 31990, 380317,
    348918, 194582, 256552, 245774, 237907, 264572, 69164, 403628]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [48117, 280295, 37539, 69637, 112127, 107018, 100820, 52558, 34530, 43606, 94286, 34511, 10128,
    10419, 124456, 112159, 271470, 249491, 104179, 42849, 157995, 271373, 871, 341059, 284714,
    129719, 354, 43738, 103488, 44035, 72795, 164111, 110110, 107787, 40533, 48908, 43749, 68531,
    44118, 97376, 180533, 185867, 178944, 198673, 321372, 311144, 195693, 143243, 163646, 97890,
    83454, 36700, 266840, 304361, 149383, 31990, 19268, 245774, 227449, 307057, 307122, 60060,
    232133, 225556]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [48117, 69637, 52558, 94286, 34511, 10393, 222588, 104179, 10128, 10200, 10419, 45353, 124456,
    768, 221081, 124497, 260997, 43738, 157995, 70800, 70531, 43749, 64949, 70216, 42849, 233644,
    72795, 71365, 110110, 31580, 162378, 310445, 68531, 11260, 11075, 189559, 3790, 147328,
    147311, 180533, 200866, 268124, 185867, 198673, 13047, 303143, 151349, 321372, 95972, 164537,
    3069, 105525, 84765, 344150, 218427, 229626, 304999, 149383, 244389, 380317, 348918, 6533,
    395776, 235603, 89711, 22737, 227449, 232133, 225556]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [69687, 280295, 37539, 69637, 112127, 48805, 34530, 34511, 10393, 199229, 28048, 127347, 112159,
    271470, 176834, 52581, 70216, 42849, 287245, 123261, 12035, 136226, 129719, 142068, 43738,
    271373, 103488, 38082, 280362, 164111, 110110, 45170, 95104, 71089, 48908, 43749, 136612,
    72795, 63632, 112959, 64989, 299413, 178944, 82252, 294504, 195693, 143243, 151689, 163646,
    127584, 170816, 105599, 170463, 144127, 313026, 259082, 266840, 31990, 19268, 348918, 393780,
    57538, 89711, 237907, 227449, 332936, 76616, 264572, 69164, 203857, 420594]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [39, 26601, 114814, 166770, 34361, 160677, 43579, 34511, 111506, 301585, 235255, 26955, 37561,
    61564, 63108, 10049, 268, 198430, 10156, 150253, 270369, 78892, 27097, 169403, 303686, 125496,
    220097, 26861, 768, 557, 27257, 26923, 78906, 157784, 312788, 139851, 94351, 104179, 107090,
    66376, 42842, 127347, 53451, 124456, 129689, 377, 292404, 260770, 10521, 10530, 627, 267937,
    52637, 10641, 64633, 27646, 115527, 39192, 107247, 94512, 211444, 157960, 10848, 317031,
    27905, 303824, 27431, 271366, 107107, 272324, 586, 70044, 235419, 69380, 236361, 158394,
    123258, 161329, 222588, 108788, 49525, 61576, 150814, 79951, 11075, 189474, 27538, 107250,
    104227, 70405, 242276, 124934, 125208, 221081, 211526, 112019, 1474, 294036, 1694, 351630,
    177301, 114900, 107899, 12130, 35960, 10930, 44050, 80232, 61809, 270574, 2274, 261022,
    128709, 129950, 268474, 12053, 104097, 70674, 35199, 254492, 1573, 124925, 100909, 35201,
    310445, 129903, 151021, 158132, 269907, 150610, 79685, 80484, 95352, 79617, 5308, 269623,
    35827, 3705, 115762, 70606, 158268, 158415, 28402, 28728, 64777, 1146, 150882, 95466, 70884,
    293030, 123231, 127513, 158461, 36247, 321347, 112676, 72014, 82411, 299230, 61935, 13314,
    73150, 104783, 2378, 288055, 123278, 140114, 96231, 147303, 64128, 101666, 38006, 54216,
    286925, 229422, 372480, 81144, 243983, 378049, 302514, 68576, 104841, 101751, 127431, 193683,
    343932, 2020, 163585, 308968, 112702, 187427, 71325, 270905, 95786, 158546, 2885, 50069,
    50084, 54174, 4096, 151482, 29775, 248935, 17803, 66539, 147405, 142291, 97663, 278071,
    151626, 105408, 268630, 153181, 272947, 4793, 294856, 195720, 190427, 105176, 47140, 178801,
    11260, 1870, 116058, 201560, 375434, 200866, 189692, 1909, 81768, 209047, 285494, 258446,
    71566, 300371, 330272, 321992, 97534, 2749, 293609, 38257, 360424, 371385, 101796, 198673,
    104906, 166271, 127783, 199912, 186927, 13097, 284715, 261190, 117431, 268532, 243753, 292437,
    4046, 2993, 13291, 181290, 169658, 14249, 266772, 101910, 159152, 338004, 229503, 95584,
    111886, 261910, 14379, 117506, 143797, 84468, 360468, 242354, 273009, 393646, 96742, 327370,
    83109, 83124, 389149, 187165, 256065, 16606, 72405, 407621, 279634, 248230, 279656, 83515,
    105517, 4298, 378439, 273448, 337872, 111592, 250376, 267082, 338268, 243921, 108051, 55179,
    206668, 344157, 187201, 96936, 194282, 143498, 85048, 348697, 319405, 259082, 132698, 69250,
    51197, 104727, 152964, 98370, 212131, 311693, 96081, 17742, 364113, 153042, 51253, 30637,
    16328, 168955, 303081, 178419, 84332, 1848, 303967, 40577, 211611, 266895, 116685, 61866,
    97429, 211641, 116239, 272464, 71845, 109722, 30928, 14087, 243309, 116793, 73193, 282518,
    110122, 170267, 290069, 85653, 190092, 178273, 112763, 290922, 104982, 170793, 137217, 50730,
    153216, 218295, 340994, 419459, 282678, 97890, 181421, 362150, 152440, 4284, 281036, 102187,
    193754, 255924, 98038, 127660, 259274, 110166, 313073, 206635, 4393, 137384, 117006, 84851,
    212746, 113294, 147783, 344133, 152587, 236278, 401981, 17176, 170505, 82708, 209660, 181093,
    83717, 337422, 300544, 98139, 139127, 3517, 108857, 164718, 62372, 206733, 53171, 113439,
    412516, 282604, 229093, 305014, 315574, 56235, 30586, 51241, 74104, 226733, 3648, 168968,
    149407, 116142, 286934, 140229, 301873, 236500, 2879, 81350, 242146, 258505, 273380, 273027,
    83148, 386707, 55726, 109018, 170364, 15356, 381010, 201307, 3241, 268194, 73839, 130998,
    108069]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [206699, 31582, 85120, 153389, 248057, 98345, 348133, 136915, 126413, 273638, 327382, 218533,
    212850, 273820, 357453, 420623, 262543, 419219, 86069, 18372, 181963, 113696, 198390, 291394,
    331803, 149496, 419865, 221575, 41425, 98622, 56638, 213101, 282910, 288503, 285537, 295405,
    5778, 56743, 237447, 274139, 251030, 148142, 420635, 283075, 380175, 188690, 36932, 6343,
    6363, 394490, 145433, 202088, 244844, 357518, 333789, 6483, 57115, 322077, 6568, 333806,
    389829, 191280, 110539, 393806, 256552, 365809, 210015, 274656, 213914, 191324, 6686, 195919,
    419991, 133912, 395762, 133948, 420644, 20405, 354877, 325907, 263506, 271155, 412900, 250074,
    110633, 362761, 269082, 263593, 362824, 380458, 245183, 417416, 420658, 274914, 420300,
    368463, 357276, 163288, 128072, 214310, 420675, 256655, 354450, 119134, 323579, 413978, 57977,
    88184, 214457, 289068, 227334, 385103, 338548, 371479, 315886, 420703, 420705, 191917, 355908,
    127191, 318292, 321323, 7394, 306355, 301085, 380576, 416507, 378472, 88600, 263874, 414268,
    88715, 357003, 172682, 51405, 32950, 347011, 253664, 88816, 192112, 252083, 183570, 124246,
    311855, 120142, 199048, 340204, 128119, 286116, 215054, 59286, 420730, 129569, 275853, 369914,
    173331, 76060, 373006, 418900, 416147, 89709, 329789, 419506, 368500, 316785, 89732, 199087,
    120384, 22735, 313996, 380732, 376725, 198018, 215245, 22813, 363269, 353012, 311381, 406771,
    339172, 414342, 276002, 394963, 8823, 353117, 248132, 336488, 8854, 59705, 240886, 359843,
    76829, 67994, 418989, 380834, 289452, 59753, 321054, 348012, 189016, 417007, 269269, 257429,
    336591, 155952, 418012, 77037, 386888, 51736, 358772, 232119, 195042, 9065, 307316, 282216,
    392408, 267549, 380896, 420744, 195116, 375078, 321066, 369244, 174258, 420753, 311923,
    321079, 393530, 23840, 264953, 77106, 24200, 297709, 372380, 257648, 404563, 265040, 60596,
    9709, 276780, 234592, 339614, 257701, 176994, 77365, 184941, 42084, 359491, 400819, 193309,
    236260, 257730, 420779, 161143, 138215, 391978, 219714, 221863, 392118, 368083, 285261,
    412413, 146381, 259933, 420789, 420805, 77904, 24979, 363496, 51966, 420820, 129311, 363537,
    134646, 394256, 281315, 92336, 406925, 368194, 259020, 265504, 92453, 238861, 260541, 165615,
    366604, 148469, 375177, 409385, 138314, 270557, 134910, 60920, 207835, 385960, 314651, 126836,
    185362, 207885, 258149, 363610, 185397, 161758, 277381, 157177, 410879, 289811, 92933, 265760,
    392015, 162932, 420841, 233129, 335368, 141752, 25771, 420858, 356615, 25790, 383223, 148541,
    359235, 281366, 217313, 420877, 93652, 157498, 48082, 239429, 400772, 157508, 124361, 235637,
    106940, 233518, 185710, 93836, 106957, 378113, 357433, 329609]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [93888, 37518, 93965, 69637, 78784, 34351, 48449, 94093, 48509, 138, 34531, 103014, 34463,
    10030, 178917, 208122, 107767, 61671, 43847, 66925, 94016, 248201, 69687, 161377, 34614,
    300212, 124491, 293757, 27052, 34696, 69361, 100741, 123062, 106967, 10419, 37611, 100885,
    26734, 260271, 189461, 10909, 10925, 10750, 95452, 10599, 35811, 287359, 186591, 168407,
    109340, 42771, 236142, 70323, 299040, 279867, 303805, 402495, 70521, 289985, 299024, 210730,
    103338, 260671, 27626, 222485, 94574, 233645, 229036, 49117, 129824, 104261, 66364, 193878,
    220391, 361395, 303859, 255604, 111353, 94911, 100791, 70915, 43685, 95247, 53796, 1833,
    95411, 11286, 45263, 52818, 160868, 163080, 293908, 266628, 136404, 112530, 44082, 61740,
    12071, 369109, 377869, 112282, 53825, 44662, 12324, 2298, 169225, 67004, 79653, 70996, 287985,
    217634, 53978, 158209, 260945, 11031, 1155, 45297, 217589, 42808, 50329, 95005, 268223,
    112504, 104534, 158370, 1382, 115860, 61781, 128747, 97368, 104858, 266759, 124689, 131636,
    73274, 95606, 117988, 117591, 378849, 55836, 102152, 105756, 158851, 62529, 147882, 386189,
    70026, 108765, 100993, 38961, 43758, 1662, 205689, 54036, 29389, 241207, 326657, 282730,
    344235, 179299, 353858, 364397, 163909, 2696, 168900, 35572, 54870, 108929, 129472, 81454,
    206527, 279890, 317604, 142261, 200361, 273330, 110101, 212246, 36469, 325788, 131739, 123388,
    131776, 288303, 185969, 83465, 300130, 4213, 4265, 123763, 84957, 85759, 201356, 229602,
    109872, 159473, 291694, 69061, 262174, 241074, 109065, 235506, 244185, 132729, 363980, 335688,
    383034, 270851, 227886, 30621, 117941, 138886, 117347, 70577, 103499, 260835, 104745, 44036,
    42645, 44755, 11435, 12164, 103318, 266544, 53903, 39637, 280353, 68409, 255544, 375284,
    130445, 54242, 13602, 243706, 286202, 39705, 81180, 81194, 71585, 346710, 365073, 13801,
    81951, 201004, 208895, 268297, 248892, 62216, 186672, 206491, 193603, 303145, 315721, 65014,
    30907, 273303, 280940, 200267, 169928, 95899, 40685, 49807, 400634, 301835, 335572, 116407,
    130040, 101892, 80888, 294111, 331076, 167373, 128687, 167400, 375277, 97683, 170768, 212233,
    36457, 130701, 143862, 178267, 228360, 196604, 389405, 212296, 83292, 95993, 42820, 5371,
    262055, 123748, 40266, 300506, 343417, 268432, 96947, 55958, 193815, 15784, 36732, 16147,
    97146, 40465, 110338, 270973, 29218, 18139, 164792, 124789, 16227, 270845, 208961, 287002,
    310318, 5280, 228134, 170621, 208988, 400391, 313212, 126477, 113649, 364154, 418686, 390751,
    32089, 362358, 311228, 337986, 182060, 376145, 86434, 313349, 244870, 383670, 19465, 67710,
    374299, 87530, 256582, 224200, 389032, 358125, 87558, 274680, 283215, 182768, 420881, 323487,
    391721, 166086, 332336, 338398, 419429, 419679, 111474, 275006, 316344, 162556, 58022, 183362,
    67904, 398015, 345193, 306463, 345200, 360640, 7915, 173200, 338918, 306708, 299664, 285572,
    264293, 283728, 364031, 237955, 354555, 321006, 371445, 184067, 373009, 364104, 9320, 419698,
    381440, 364949, 184868, 165509, 197448, 372187, 91506, 77219, 77232, 60717, 24732, 128400,
    342575, 146317, 91912, 77771, 336884, 404727, 25148, 238777, 238793, 168301, 391166, 419302,
    26507, 391386]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [69615, 53379, 63075, 108714, 9990, 69619, 310127, 27123, 34421, 157769, 62, 180166, 94310,
    64505, 161797, 111317, 27270, 127252, 279242, 106977, 241169, 64036, 128464, 285985, 27486,
    94038, 193317, 10337, 303901, 282294, 79245, 266581, 147198, 109179, 69848, 100812, 147242,
    11999, 288037, 79853, 188166, 169800, 168621, 201469, 82798, 266355, 78932, 42532, 129145,
    248593, 125698, 124577, 95020, 226556, 199762, 94629, 403186, 46052, 200837, 211627, 208879,
    147444, 142938, 389756, 168888, 13931, 180027, 2237, 101387, 371565, 46894, 152293, 115054,
    164530, 128922, 163204, 44302, 113507, 287250, 16280, 50376, 337379, 418743, 167771, 328263,
    306883, 78632]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [48128, 45157, 310127, 27064, 108720, 94310, 64505, 27270, 128464, 10162, 199190, 26738, 42943,
    298930, 241169, 161242, 45353, 10337, 27486, 129145, 175771, 94764, 136210, 260696, 161262,
    161322, 112207, 228033, 39389, 28252, 287450, 303901, 26768, 104339, 169800, 78932, 150256,
    44686, 288037, 54070, 127423, 266536, 247970, 46052, 101241, 319441, 168621, 284927, 125698,
    11999, 107968, 95376, 96128, 293885, 94629, 62121, 12645, 200943, 71632, 50435, 222810,
    317638, 197614, 180027, 115988, 142946, 80823, 362099, 14337, 127452, 143824, 126101, 152293,
    273393, 165873, 46532, 220832, 211126, 161997, 113507, 181623, 31900, 123469, 367110, 287250,
    212923, 237374, 335788, 263435, 418743, 399728, 333921, 251561, 51286, 98976, 386064, 172873,
    183784, 22397, 249986, 301103, 306883, 326140, 91863, 412445, 160588, 26441]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [69615, 53379, 45157, 108714, 310127, 34421, 108720, 180166, 94425, 161797, 252727, 111317,
    64505, 127252, 301745, 10162, 279242, 161242, 106977, 161262, 26738, 27486, 128464, 195238,
    129145, 94764, 193317, 10337, 104518, 303901, 147198, 282294, 79245, 27522, 46052, 45353,
    147242, 286833, 127423, 169822, 389756, 168621, 248593, 282176, 125698, 124577, 288037,
    268110, 95020, 11538, 403186, 247970, 200884, 294424, 13931, 247990, 116301, 180027, 142946,
    50631, 362099, 181327, 14337, 115054, 338151, 96897, 113507, 181623, 55516, 248610, 123469,
    367110, 287250, 16364, 418743, 333921, 251561, 43386, 328263, 183811, 22397, 398988, 249986,
    215107, 306883, 89928, 160588]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [69615, 45157, 9990, 157769, 34421, 124436, 27270, 161797, 34629, 208153, 45353, 94310, 69848,
    106977, 10162, 285985, 10337, 279242, 241169, 64036, 27486, 247084, 100754, 115608, 188166,
    28252, 222466, 288037, 35268, 28289, 361611, 312809, 147242, 95020, 28136, 79853, 101241,
    29411, 371565, 169800, 168621, 115054, 163204, 186725, 181623, 82798, 201501, 78932, 248593,
    107968, 96128, 268110, 129808, 285724, 62121, 12645, 211627, 142938, 2574, 180027, 101387,
    247748, 226588, 304275, 201203, 73093, 152293, 329989, 50751, 113507, 201469, 16280, 223794,
    418743, 305942, 338423, 167771, 328263, 306883, 9559, 403628, 391514, 61426, 26441, 78632]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [93888, 53379, 45157, 38775, 69637, 34351, 43562, 103, 48449, 48509, 10272, 42943, 138, 108720,
    27064, 94286, 94166, 27154, 49509, 208114, 10200, 34614, 66925, 103034, 196411, 199190, 69361,
    26768, 215, 69667, 27052, 27270, 124491, 70216, 10419, 26734, 298930, 114863, 45836, 161242,
    10661, 70167, 351837, 94296, 112107, 38876, 266407, 279859, 375997, 109318, 94537, 293175,
    10873, 42781, 186591, 303859, 34580, 222485, 266383, 49117, 66364, 112276, 53789, 268096,
    68531, 289985, 287364, 217634, 330148, 205578, 53854, 293885, 195263, 11286, 112207, 80167,
    52818, 247970, 68370, 28252, 53792, 39548, 2298, 150440, 220125, 228033, 45353, 35063, 49901,
    39389, 44686, 233644, 288037, 80371, 63705, 1465, 49957, 302145, 268073, 35867, 35922, 11435,
    114880, 150509, 107075, 282398, 348722, 272089, 103499, 268223, 11693, 43685, 54070, 150963,
    71051, 266536, 210921, 42808, 169813, 101681, 139081, 71662, 233624, 288275, 124689, 153145,
    153160, 126101, 189769, 4773, 30198, 144128, 206056, 30483, 147882, 284927, 143713, 248255,
    142828, 158200, 260945, 293908, 61781, 44082, 43758, 193467, 189559, 2320, 292425, 29411,
    63733, 170135, 211062, 151401, 200943, 13661, 167277, 50435, 113020, 354747, 29592, 169174,
    294192, 107327, 43995, 116300, 294244, 97573, 206491, 222055, 101831, 142946, 270093, 82420,
    270809, 181297, 244233, 273330, 143790, 131636, 74362, 83092, 130670, 218278, 282546, 35704,
    16559, 262008, 279348, 50751, 273393, 165877, 28638, 316574, 344261, 82727, 82738, 158851,
    113511, 40480, 294995, 30621, 287002, 201540, 260835, 272040, 104745, 112504, 125765, 11489,
    272350, 64949, 103551, 369135, 272700, 97353, 272545, 29389, 12645, 112598, 101278, 101726,
    248905, 266917, 165854, 81812, 243706, 286202, 103586, 282730, 71585, 221135, 81223, 346718,
    151283, 357778, 248892, 247990, 351848, 294259, 193603, 82165, 222396, 319441, 169928, 292311,
    158617, 140241, 107362, 49807, 116005, 279890, 80823, 301829, 73093, 110091, 12584, 56290,
    127836, 212469, 127452, 168621, 130701, 282573, 239682, 137130, 152393, 96914, 83465, 270181,
    97982, 163215, 98006, 84743, 137284, 161997, 288119, 268459, 51080, 229626, 241074, 162378,
    181623, 31900, 250581, 123469, 74561, 228069, 147597, 288381, 126467, 362312, 380317, 380141,
    137779, 213046, 335788, 313349, 397731, 268970, 383670, 270258, 371142, 337216, 118800,
    230783, 256582, 142548, 389032, 358125, 399728, 146229, 332268, 253135, 420900, 290453,
    219142, 274891, 420240, 327853, 47401, 402092, 389736, 166895, 386416, 346963, 315388, 41784,
    360640, 214866, 183784, 89438, 286368, 264293, 283728, 339039, 188901, 219416, 371445, 373009,
    60087, 376802, 264656, 216124, 165509, 165942, 372187, 204330, 276843, 259357, 420915, 249297,
    342550, 91863, 354353, 91967, 165677, 138432, 298359, 25756, 61128, 128442, 160617, 372424,
    357681, 53375, 377291, 185718, 353810]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [63066, 178917, 107767, 34531, 260696, 93965, 310127, 64505, 69687, 43847, 128504, 123062,
    26738, 10337, 287359, 129145, 94016, 293757, 236142, 260271, 12324, 299040, 53825, 189461,
    95005, 1833, 109340, 94764, 248201, 106967, 63605, 158209, 45297, 220391, 259167, 94911,
    50329, 235506, 34696, 10750, 44662, 128733, 266628, 115874, 112530, 266478, 286833, 96128,
    361395, 317092, 46052, 97368, 29404, 308910, 2696, 14337, 36469, 131739, 84957, 109872, 36625,
    132727, 227886, 129520, 158370, 125698, 38961, 229060, 43921, 61740, 39151, 12164, 158940,
    28578, 12071, 94629, 80988, 3773, 2397, 62121, 13589, 364397, 104858, 13801, 52997, 206527,
    67484, 110101, 325788, 3051, 185969, 222990, 4265, 102152, 268433, 170462, 211126, 229602,
    270845, 313212, 418686, 171439, 67710, 87530, 182782, 292989, 166086, 407162, 274992, 327916,
    22397, 226412]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [285613, 315678, 26685, 128484, 26637, 107002, 260696, 94430, 38766, 48519, 129145, 94456,
    104525, 42569, 34531, 236142, 94223, 10128, 301745, 45369, 12324, 69916, 27195, 34697, 11841,
    94764, 96128, 111867, 48846, 40560, 304213, 104091, 1497, 28186, 101009, 48907, 208792, 29404,
    361629, 222605, 14042, 14337, 73272, 159225, 157817, 248199, 470, 70698, 35414, 70938, 112514,
    107063, 300359, 128735, 115874, 196114, 101614, 54042, 94629, 11265, 116669, 308910, 310451,
    13589, 281662, 364397, 228342, 311544, 247092, 65308, 235715, 164133, 151543, 84495, 236785,
    164537, 15162, 123405, 112491, 15218, 268433, 170462, 46532, 3348, 179564, 151947, 131514,
    420449, 380374, 224399, 74767, 74821, 407162, 166875, 340424, 382034, 22397, 306937, 90045,
    350734, 277406]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [285613, 315678, 63066, 128484, 107002, 260696, 38766, 310127, 129145, 150256, 123062, 48519,
    287359, 34531, 104525, 236142, 94223, 10337, 10128, 252727, 299040, 161262, 260271, 26738,
    189461, 11841, 94764, 70010, 125698, 38961, 12324, 361395, 95005, 112514, 53827, 28186,
    266478, 286833, 11265, 46052, 304213, 325032, 12442, 14337, 327271, 84949, 129520, 35414,
    282176, 300359, 44662, 115874, 199744, 43921, 101009, 48907, 101614, 61740, 299084, 158940,
    205855, 123549, 61825, 97368, 308910, 81180, 71198, 54310, 2696, 101175, 54393, 65308, 164133,
    73272, 110101, 131739, 137111, 164537, 15162, 180928, 112491, 222990, 392836, 164629, 268433,
    170462, 235506, 132727, 127686, 420449, 313212, 337437, 74821, 291100, 57941, 166875, 382034,
    22397, 332806, 89928, 330582, 265237, 356590]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [315678, 26685, 128484, 178917, 93965, 43847, 94430, 69687, 128504, 94456, 104525, 287359,
    94223, 53825, 260271, 34845, 109340, 34794, 94016, 35293, 260671, 95005, 361611, 268030,
    64035, 69916, 104091, 27195, 470, 34697, 158209, 266628, 12071, 317092, 1497, 115874, 112530,
    96128, 193878, 61726, 95660, 111867, 46052, 62121, 29404, 372201, 36469, 164537, 378148,
    45559, 109872, 36625, 235506, 70698, 261032, 112514, 38961, 128733, 136404, 101614, 158940,
    205855, 11265, 68409, 3773, 2397, 97368, 308910, 13589, 43031, 222605, 364397, 104858, 311544,
    101175, 268170, 52997, 294483, 200267, 28968, 73272, 131739, 15162, 279908, 268432, 84949,
    97121, 170574, 40479, 144486, 139170, 131514, 270845, 313212, 224399, 74767, 312449, 372822,
    291100, 420513, 407162, 418388, 119305, 398015, 155030, 124256, 306937, 90045, 184067, 356388,
    168825, 315443, 265237, 239074]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [93888, 48128, 285613, 45157, 63066, 34351, 48449, 103014, 49509, 94093, 301745, 27064, 42943,
    107767, 34531, 138, 108720, 64505, 112224, 310127, 43847, 260718, 293757, 10162, 193317,
    37611, 252727, 26738, 10337, 26768, 129145, 161262, 106967, 26732, 161242, 34614, 279867,
    189461, 300212, 104339, 63605, 260671, 260271, 124491, 150256, 45353, 287359, 222485, 236142,
    248858, 10750, 66364, 330148, 49901, 299040, 289985, 27052, 112276, 49117, 94764, 303901,
    79678, 147198, 123062, 39389, 268110, 1833, 236318, 303859, 46052, 299024, 44662, 293908,
    286833, 369109, 11286, 243580, 220391, 104405, 52818, 247970, 217634, 228033, 129824, 94911,
    104534, 233644, 101553, 266628, 115874, 12324, 43921, 95376, 193878, 27522, 258409, 266620,
    210921, 161431, 44686, 95332, 43685, 199744, 11031, 299084, 95411, 45297, 96540, 272088,
    53978, 95005, 268223, 282176, 97341, 11999, 70525, 28186, 266478, 2298, 11435, 12164, 266536,
    42808, 37994, 261551, 288275, 272842, 360288, 49807, 50581, 14337, 327271, 110101, 103499,
    129520, 68370, 260945, 42645, 125698, 38961, 288037, 54070, 11489, 169225, 103318, 266544,
    158940, 39637, 28578, 127423, 200004, 97368, 29389, 286202, 200943, 221135, 389756, 222810,
    2696, 325206, 237081, 52984, 319441, 169928, 206527, 158617, 38033, 279890, 261269, 67484,
    294111, 273330, 50631, 130615, 362099, 143790, 73274, 168621, 31190, 282546, 325784, 137111,
    126101, 288303, 273393, 83465, 165873, 392836, 65467, 84957, 229602, 316574, 36625, 316191,
    147882, 235506, 123469, 200696, 124789, 228069, 335688, 270845, 104745, 61781, 44082, 43758,
    61740, 67004, 193467, 39151, 280396, 299133, 53903, 49957, 12083, 128747, 111353, 272700,
    80988, 254886, 180788, 29411, 270067, 310451, 211666, 71585, 169902, 71632, 29577, 346710,
    365073, 188329, 13803, 38243, 317638, 197614, 248892, 247990, 116301, 12440, 384888, 101353,
    193603, 303145, 315721, 343377, 164133, 346177, 115988, 142946, 67438, 175895, 163561, 163369,
    301829, 335572, 291592, 110091, 331076, 302614, 159183, 40797, 74360, 168936, 130701, 131743,
    178267, 282573, 137130, 196604, 180928, 3051, 169994, 123405, 42820, 152393, 262055, 65433,
    40872, 16731, 123750, 110151, 40266, 185969, 131949, 300130, 262370, 163215, 4265, 102152,
    300482, 268433, 170462, 211126, 109872, 3367, 206056, 82689, 294867, 282584, 288119, 344261,
    218427, 268459, 262174, 241074, 16147, 85842, 65767, 260633, 132727, 367110, 287250, 270851,
    282613, 287002, 138886, 348791, 313212, 126467, 212923, 221542, 418686, 171439, 213046, 98601,
    144856, 337994, 139647, 376145, 237374, 322938, 137894, 313349, 268970, 383670, 371142, 43386,
    51286, 323487, 274891, 327853, 87857, 292989, 391721, 296458, 291807, 402092, 119236, 162556,
    386064, 67896, 67904, 88873, 172873, 214866, 306704, 183784, 22397, 249986, 301103, 89879,
    89928, 420939, 371445, 324304, 326140, 373009, 364104, 216124, 265032, 184868, 372187, 234586,
    340787, 361221, 420913, 377783, 24732, 91863, 146317, 104014, 290619, 391059, 280260, 420959,
    240669, 284352, 285336, 280683, 138432, 321634, 366838, 271249, 160588, 234961, 226412,
    419302, 377291]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [69615, 53379, 100652, 78784, 69637, 127252, 94425, 161381, 108714, 111317, 100791, 199190,
    402495, 34421, 168407, 66925, 100741, 208122, 104518, 377869, 109340, 124697, 1382, 45263,
    255604, 29399, 30907, 97683, 93965, 112085, 44036, 95020, 260899, 11538, 179299, 151335,
    142261, 181327, 131636, 95606, 212233, 143824, 212246, 36457, 378849, 212296, 96897, 4213,
    97146, 110338, 62529, 227886, 228134, 396700, 32089, 224392, 371633, 283683, 398988, 237955]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [53379, 100652, 38766, 69637, 94425, 43562, 38775, 94166, 27270, 199190, 94537, 10200, 107002,
    45206, 114863, 109318, 266407, 94286, 10272, 70167, 327114, 10419, 68531, 311069, 38876,
    48519, 80371, 61721, 124689, 66925, 161322, 34580, 34696, 104194, 35414, 35922, 48907, 287364,
    308910, 304213, 136993, 130670, 112085, 69361, 470, 53827, 28252, 101009, 63705, 293885,
    195263, 220125, 148969, 123549, 81661, 61825, 101681, 165854, 151401, 97573, 294259, 222396,
    82266, 97683, 131636, 127452, 153145, 189769, 262008, 179564, 97146, 250581, 334925, 98402,
    420449, 270258, 41784, 360640, 99860, 370463]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [69615, 53379, 100652, 94425, 127252, 161377, 68982, 27270, 94166, 111317, 10200, 107002,
    402495, 45206, 66925, 34427, 38876, 311069, 100741, 48519, 104518, 327114, 1382, 300570,
    11841, 45263, 220125, 160868, 255604, 81661, 29399, 308910, 2921, 136745, 97683, 127452,
    74561, 112085, 64528, 64878, 53827, 63705, 260899, 199213, 2397, 304213, 236541, 151335,
    222396, 82266, 136993, 167355, 194126, 143824, 36457, 29942, 378849, 282459, 62529, 98402,
    228134, 396700, 32089, 213056, 357876, 224392, 371633, 398988, 33372, 99860, 232467, 381330]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [37518, 53379, 78784, 161377, 69637, 178917, 27270, 10200, 100791, 114863, 351837, 199190,
    402495, 94016, 208114, 93965, 48519, 266407, 248201, 70167, 303805, 168407, 377869, 28252,
    53796, 311069, 160868, 100741, 10419, 104194, 136404, 109340, 220125, 101241, 124689, 66925,
    161322, 27626, 300570, 255604, 81273, 127452, 279631, 50329, 69361, 34696, 94574, 158209,
    112530, 63705, 293885, 62121, 12645, 13589, 228089, 364397, 104858, 354747, 30907, 222396,
    292311, 97683, 131636, 95606, 212246, 36457, 140700, 222990, 110338, 250581, 62529, 74561,
    227886, 228134, 32089, 148148, 219142, 224392, 371633, 394650, 407162, 360640, 99860]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59c0 : List Nat :=
  [93965, 69637, 103, 48509, 94016, 248201, 43847, 94224, 208122, 201, 66925, 100791, 178917,
    260671, 69361, 69687, 272228, 199190, 27195, 103034, 27270, 34696, 106967, 64686, 34614,
    94143, 69781, 128504, 314904, 239, 10419, 79174, 241169, 42760, 107841, 123062, 266628,
    260271, 298930, 114863, 79517, 168390, 195988, 10622, 210730, 94286, 45353, 287359, 10925,
    109318, 136404, 70264, 361611, 49463, 10599, 375997, 249576, 53792, 78813, 34845, 109340,
    303859, 228033, 94911, 66364, 291494, 42771, 186591, 268223, 95247, 1825, 299040, 303805,
    189461, 1497, 43685, 193878, 12071, 802, 229036, 220391, 308868, 112530, 28252, 268096,
    105256, 287450, 112207, 217634, 53740, 80069, 714, 53825, 128733, 288037, 68531, 293885,
    28136, 112182, 317092, 221055, 158370, 44686, 28289, 375413, 268241, 53854, 107968, 1662,
    100993, 377869, 158209, 54070, 125765, 96128, 95660, 94629, 13589, 303646, 164179, 13346,
    294867, 147882, 272089, 95005, 80558, 1282, 38961, 48925, 11435, 208176, 62121, 97366, 63733,
    170135, 39917, 179299, 364397, 71662, 104858, 13836, 197614, 193603, 279312, 108929, 13113,
    82189, 280940, 236184, 292311, 80888, 81564, 152242, 124689, 131636, 212246, 170402, 43189,
    252796, 291694, 304999, 386189, 142828, 104534, 280396, 70855, 1469, 299133, 74276, 53903,
    39637, 205855, 12645, 170660, 13612, 13639, 71585, 222605, 221135, 211793, 344106, 261551,
    13801, 81951, 261559, 201021, 38243, 317638, 116300, 186672, 206491, 116307, 236549, 200267,
    129480, 270809, 73093, 130040, 12588, 212469, 131617, 262326, 143790, 411217, 233870, 73274,
    127452, 36469, 325788, 131739, 152293, 131775, 278127, 164564, 83465, 236701, 4225, 123763,
    241301, 140788, 53110, 65514, 180672, 149959, 190400, 310496, 200450, 4592, 201742, 105082,
    161997, 109872, 36625, 43271, 262174, 186725, 158851, 41288, 181623, 16162, 139170, 244185,
    132729, 363980, 131481, 261896, 270845, 334922, 16314, 117941, 259621, 313145, 330014, 70800,
    11493, 158940, 103551, 369135, 68409, 80988, 3773, 255544, 29411, 201586, 379812, 139382,
    375447, 37945, 346718, 325032, 268279, 2068, 97573, 13047, 303145, 71358, 72993, 299465,
    201203, 46393, 80823, 168918, 80877, 110091, 103440, 259185, 128687, 244233, 375277, 137092,
    130701, 35704, 196604, 394223, 42820, 50751, 165873, 300506, 343417, 365416, 68696, 69244,
    229528, 137341, 240755, 72531, 218041, 370712, 170907, 127121, 368570, 4645, 113367, 268432,
    84949, 31525, 3328, 4846, 137486, 132248, 218427, 233679, 197726, 312211, 312913, 241074,
    170574, 40465, 110338, 270973, 31900, 250581, 74022, 50329, 278251, 313212, 126477, 113649,
    380317, 418686, 351752, 124829, 98565, 418695, 273979, 398640, 381240, 198856, 86434, 335788,
    19465, 87534, 418743, 146114, 399728, 305942, 146229, 251561, 420240, 355838, 391721, 248357,
    419429, 227222, 379076, 372822, 296458, 338423, 274992, 316344, 327916, 58102, 415172, 75264,
    383890, 177653, 285797, 75357, 253281, 253305, 7436, 183288, 370872, 32874, 323880, 326554,
    418820, 420975, 367730, 346971, 395977, 398015, 408258, 380644, 287150, 280557, 360640,
    260580, 222119, 299664, 407248, 278449, 124256, 285572, 264293, 364031, 278466, 328320,
    418916, 410331, 397148, 184067, 120899, 23403, 339235, 155730, 386564, 8995, 286454, 241795,
    246114, 238481, 360059, 333015, 370144, 314229, 60055, 9320, 264660, 165359, 278640, 364949,
    403628, 350645, 276828, 384271, 168825, 60717, 384274, 420915, 278721, 246524, 24732, 121861,
    91863, 51878, 276947, 42167, 363534, 404727]
private theorem eq59c0 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, -1) (0, 1, 1)
  c59c0 = m59c0 := by decide +kernel
private noncomputable def c59c450 : List Nat :=
  [412437, 25148, 238793, 252424, 169108, 160284, 375928, 25330, 92590, 246822, 301447, 92777,
    375573, 25678, 420209, 370463, 138446, 413654, 25756, 408253, 165812, 168301, 302894, 350825,
    391166, 100531, 26441, 78634, 377291, 353810, 168328]
private theorem eq59c450 : m59c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, -1) (0, 1,
  1) c59c450 = m59 := by decide +kernel
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, 1, -1) (0, 1, 1)
  (c59c0 ++ c59c450) = m59 := (fastChain eq59c0 eq59c450)
private noncomputable def c60 : List Nat :=
  [93888, 37518, 45157, 157769, 9990, 26685, 78784, 34351, 300212, 100754, 61671, 94310, 34629,
    161797, 161228, 78932, 161377, 124436, 285985, 279242, 103169, 247084, 293757, 11286, 163080,
    188166, 10030, 100741, 260747, 35811, 279867, 70954, 103338, 27486, 10909, 222466, 236142,
    67004, 94797, 70327, 289985, 61740, 95411, 287985, 49117, 109249, 39089, 402495, 94574,
    233645, 129797, 369109, 217589, 52732, 117591, 140746, 34531, 312809, 70577, 112504, 112282,
    293908, 115860, 43758, 80389, 2298, 44755, 54036, 35268, 42808, 140094, 2574, 2696, 279890,
    317604, 168621, 95606, 117988, 180917, 128900, 279631, 185969, 4265, 102152, 159473, 105756,
    201469, 82798, 117347, 107767, 147242, 104745, 108765, 11693, 136935, 11031, 44082, 162039,
    39151, 12164, 303710, 129808, 211627, 200884, 130445, 142938, 180445, 200092, 243706, 282730,
    43031, 353858, 81289, 161864, 65014, 101387, 304275, 81454, 67186, 270089, 49807, 67484,
    294111, 167400, 124685, 389405, 212296, 118020, 159254, 130765, 228369, 170068, 123748,
    110151, 85759, 15589, 168660, 69061, 113511, 18139, 164792, 144488, 16227, 97259, 228134,
    170621, 208988, 32089, 376145, 171589, 223794, 244870, 269032, 383670, 267390, 256582, 274680,
    148871, 329758, 331474, 87695, 166086, 360565, 162556, 306463, 418859, 99275, 306883, 215340,
    238098, 381440, 358831, 9559, 91506, 77219, 204398, 77771, 366553, 227956]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [93888, 315678, 45157, 38775, 26685, 9990, 93922, 43562, 138, 10272, 94430, 10200, 34351,
    196411, 48449, 94456, 94296, 26768, 26734, 161242, 226465, 268030, 27154, 69667, 222485,
    124491, 34580, 104525, 266407, 266383, 351837, 27052, 34794, 260741, 70216, 70190, 272149,
    261032, 11286, 289985, 70167, 94537, 70954, 10661, 279884, 233644, 150963, 80371, 49117,
    299024, 43624, 39089, 112276, 61726, 2296, 95411, 302145, 150440, 107054, 247970, 169813,
    169457, 158200, 35922, 43758, 63705, 195263, 220125, 348722, 372201, 250326, 130670, 198707,
    30198, 82738, 294995, 143713, 103499, 104745, 53789, 80573, 293908, 44082, 111867, 189559,
    129797, 266536, 114880, 288144, 211062, 101726, 165854, 243706, 286202, 43031, 28784, 206409,
    2641, 294244, 222396, 270093, 82420, 206538, 181297, 67484, 294111, 14967, 95614, 226889,
    189769, 16561, 262008, 124750, 97982, 280827, 143449, 220832, 196234, 45559, 144128, 54719,
    113511, 40480, 144488, 47178, 30621, 362312, 123948, 190934, 113845, 408085, 337216, 256582,
    331474, 420513, 389068, 162556, 386416, 391771, 231412, 315388, 41784, 183784, 155030, 283728,
    379214, 364105, 47688, 232133, 156084, 420128, 165509, 276843, 228884, 316884, 239074, 345973]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [93888, 45157, 38775, 43562, 138, 34351, 10272, 108720, 136210, 10200, 37611, 10337, 48449,
    196411, 300212, 94296, 42943, 161377, 26768, 34580, 27154, 26734, 268030, 124491, 293757,
    61671, 27052, 222485, 161242, 70167, 279867, 351837, 289985, 34531, 27626, 12324, 80371,
    61740, 236142, 261032, 112276, 68370, 233644, 115874, 2298, 369109, 11286, 46052, 129824,
    299024, 100741, 10750, 229060, 1155, 95411, 52818, 49117, 287364, 303901, 169813, 282398,
    117591, 126101, 279631, 107767, 94574, 44036, 39389, 293908, 115860, 43758, 63705, 44755,
    12164, 45297, 150440, 361395, 247970, 52663, 29389, 348722, 2696, 270089, 317604, 273330,
    117988, 123388, 185969, 4265, 102152, 220832, 30198, 229602, 82727, 69061, 30483, 18139,
    284927, 30621, 70577, 104745, 112504, 260945, 44662, 1169, 44082, 54036, 280353, 189559,
    266536, 114880, 165854, 243706, 286202, 103586, 282730, 200943, 71632, 50435, 29592, 248892,
    222396, 169928, 101831, 206527, 49807, 279890, 67484, 294111, 167400, 168621, 95606, 212233,
    389405, 189769, 262008, 97982, 105525, 170462, 162378, 113511, 40480, 235506, 123469, 228069,
    270851, 287002, 212923, 32089, 190934, 182050, 322938, 113845, 383670, 118800, 256582, 224200,
    389032, 358125, 274702, 148871, 166086, 389736, 162556, 44462, 183784, 22397, 249986, 371445,
    307265, 184868, 165509, 372187, 128400, 316884, 420982, 372424, 142678]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [38775, 157769, 26685, 9990, 43562, 93922, 124436, 94430, 161228, 94310, 10272, 78932, 43628,
    27154, 125511, 94456, 94190, 100695, 94119, 61605, 26768, 95454, 268030, 69889, 115430,
    266383, 261032, 70954, 260741, 35006, 80429, 10750, 189500, 10030, 34580, 70190, 35293, 52732,
    34794, 279884, 272309, 247084, 94537, 303710, 163080, 100741, 27486, 70167, 150384, 199531,
    351837, 70577, 79653, 39151, 94797, 188166, 10661, 94574, 222466, 368553, 168474, 112334,
    322455, 104135, 217589, 169813, 2574, 255666, 284889, 169457, 163821, 80389, 2296, 63705,
    142802, 302145, 107054, 117411, 346720, 81384, 82420, 142244, 101892, 294111, 250326, 14967,
    168621, 95614, 339678, 128900, 102152, 186011, 65537, 313088, 30198, 144128, 193815, 82738,
    123911, 147242, 44036, 64797, 80573, 1169, 61726, 1215, 208198, 127400, 111865, 129797,
    319310, 150400, 114880, 27573, 101252, 331688, 288144, 13618, 71632, 250230, 2641, 325740,
    163391, 372201, 54870, 54410, 101387, 54537, 317604, 242317, 236439, 357155, 273366, 167428,
    143853, 226889, 170019, 311620, 109575, 170068, 198707, 73528, 40333, 67253, 304822, 159369,
    72575, 115132, 400132, 17006, 126017, 408617, 4634, 143449, 250520, 85759, 196234, 375470,
    144278, 97121, 54719, 113511, 40480, 164792, 144488, 376110, 220864, 5161, 206835, 32089,
    190934, 105854, 171589, 223794, 227011, 182285, 67714, 219068, 331474, 418793, 390224, 260079,
    21085, 199025, 154376, 44462, 327986, 88901, 183784, 375899, 414859, 188971, 419531, 222159,
    246169, 360066, 47688, 420128, 336803, 77319, 366553, 325455, 221894, 235929, 373817, 316884,
    421006, 277401, 394116, 163695, 357681]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [69637, 93922, 93957, 94143, 10030, 63108, 78813, 10071, 128471, 266336, 193314, 78906, 157798,
    94016, 260681, 26768, 205444, 34794, 46034, 10393, 69799, 178917, 34530, 43628, 34942, 49251,
    10295, 79063, 169403, 268030, 104091, 127347, 139297, 49307, 272228, 61605, 94458, 123062,
    79285, 125629, 179933, 228019, 10661, 35812, 303805, 303824, 79436, 199531, 695, 189455,
    199229, 260147, 45895, 291494, 199465, 10925, 79777, 402511, 314918, 107804, 115430, 294010,
    28078, 80583, 142802, 79213, 193432, 270044, 189549, 1833, 168478, 39881, 94605, 272149,
    54070, 1150, 61780, 169579, 10785, 63683, 280398, 269915, 299042, 188159, 11204, 139862,
    128709, 80429, 150539, 109336, 115661, 299148, 299133, 199663, 242278, 125230, 188166, 284623,
    101014, 101222, 335507, 114880, 52732, 175794, 269623, 368553, 107968, 195263, 412986, 44646,
    109444, 64021, 115710, 49415, 150400, 150602, 27687, 163080, 70288, 109437, 100993, 2274,
    28604, 42741, 107122, 266853, 104534, 70851, 140052, 353843, 802, 64797, 136935, 111851,
    112334, 208198, 303710, 35293, 139964, 236327, 311096, 111865, 11075, 95247, 30731, 52881,
    101213, 125789, 150948, 115766, 80558, 38961, 218177, 2378, 109631, 12645, 50021, 270013,
    68632, 261557, 198214, 167052, 107333, 178944, 158546, 71358, 62241, 103654, 82189, 280936,
    30947, 300093, 62291, 130505, 206586, 103732, 161943, 70798, 331688, 354392, 96231, 147303,
    170679, 170135, 2511, 29494, 188422, 96269, 229439, 71566, 243983, 344234, 101327, 189187,
    151283, 81951, 116252, 39967, 71699, 346720, 179427, 151455, 288174, 108003, 177039, 268270,
    178097, 169616, 108919, 280120, 101802, 277941, 294465, 176958, 67413, 235715, 2945, 95833,
    14934, 82266, 211724, 54537, 65332, 301829, 73108, 236439, 81564, 107391, 136516, 272517,
    357750, 111394, 211627, 375295, 97376, 294052, 127061, 190003, 198664, 101284, 42881, 136644,
    139382, 310450, 229422, 211086, 103438, 13618, 200958, 235523, 302524, 49157, 200114, 250230,
    250290, 81324, 2046, 185765, 211089, 266964, 371385, 236514, 294244, 189239, 71325, 71831,
    161883, 201081, 201100, 71847, 186927, 127553, 161914, 12449, 5331, 50554, 128822, 223262,
    14119, 400634, 103707, 181288, 244013, 96614, 242317, 109756, 312898, 270914, 272887, 14979,
    229503, 72234, 131617, 233885, 177078, 95606, 277973, 212263, 389549, 290922, 116502, 362064,
    270181, 83493, 392791, 56365, 102152, 164585, 131979, 317780, 36535, 181469, 72575, 267882,
    322024, 312196, 117024, 117041, 5547, 132096, 278027, 3328, 131060, 109872, 304569, 17242,
    261427, 178368, 55317, 175828, 117861, 65265, 212081, 16113, 273621, 163274, 262233, 47178,
    337380, 63516, 74206, 96167, 247869, 181245, 288144, 143025, 2519, 320604, 36190, 226565,
    2070, 340055, 222396, 292375, 28968, 128857, 3035, 71446, 200330, 46409, 343332, 103782,
    31149, 411217, 110110, 147654, 302332, 236779, 393646, 211951, 143853, 136815, 118020, 147703,
    357799, 211958, 229923, 5375, 244269, 102129, 282678, 236691, 198707, 138807, 171162, 212045,
    101464, 241349, 149220, 44313, 55044, 16833, 83552, 50940, 205958, 53110, 188482, 158737,
    240755, 313088, 218041, 31359, 3241, 267082, 73839, 407831, 236892, 63411, 250520, 170976,
    105082, 96936, 317468, 304344, 45559, 284911, 105130, 17180, 132155, 4878, 131128, 255854,
    137486, 65643, 218405, 47020, 337418, 212618, 62355, 233679, 3496, 365474, 50256, 144278,
    261769, 179401, 170532, 102248, 199933, 152868, 179415, 56131, 261804, 372507, 190307, 144374,
    164737, 227834, 97091, 299597]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [319375, 164776, 123909, 67317, 209403, 113511, 103844, 144488, 31900, 200745, 5631, 149089,
    220864, 74104, 194348, 112863, 206835, 153602, 46155, 211063, 44835, 38307, 405697, 212206,
    220519, 282518, 101966, 226889, 83148, 74378, 190092, 170305, 228369, 127584, 3051, 302633,
    249774, 170364, 255924, 74518, 54639, 180672, 117801, 16960, 211016, 273180, 65609, 31464,
    284889, 322221, 196234, 144136, 158800, 295064, 164350, 181093, 212592, 351089, 209316,
    259082, 212777, 17443, 223453, 136897, 226706, 38507, 131358, 126373, 40479, 47140, 51193,
    325815, 164418, 131503, 84201, 270851, 208811, 282613, 117941, 74163, 278271, 171139, 282453,
    31239, 65169, 247131, 73908, 83838, 117854, 171221, 29226, 55526, 139170, 413416, 43358,
    85922, 387574, 31990, 341165, 126428, 362271, 321456, 404923, 390498, 218623, 110386, 362312,
    380133, 364154, 262543, 352086, 410019, 372268, 197766, 190778, 273921, 18484, 98536, 381682,
    372553, 315745, 32116, 190883, 108478, 421021, 139617, 274006, 421024, 198856, 223794, 305242,
    309340, 5788, 230242, 313259, 5865, 235761, 105954, 270461, 421051, 355503, 390352, 113935,
    287528, 410911, 213361, 355505, 369652, 201901, 69113, 113994, 234102, 395699, 148814, 191075,
    378990, 108513, 256340, 374707, 394477, 365734, 348918, 414090, 32177, 397583, 313418, 198923,
    322073, 421067, 393780, 383110, 19693, 171877, 191280, 253078, 290437, 241523, 331000, 393816,
    398741, 47304, 295878, 19840, 292645, 344672, 251339, 125347, 310960, 409497, 133735, 402800,
    344755, 421080, 57432, 224124, 263249, 87387, 332098, 394601, 263303, 47334, 227917, 242059,
    406710, 349063, 20207, 98847, 365802, 20244, 419972, 323289, 327736, 256552, 305886, 67714,
    220915, 210028, 230796, 115264, 41549, 323328, 391466, 182798, 421101, 396903, 87725, 271136,
    188125, 20513, 305990, 172182, 230874, 87785, 420232, 74675, 274819, 283307, 361454, 263593,
    164831, 371638, 296278, 380472, 393034, 354001, 219175, 274946, 292217, 291765, 74955, 219223,
    306143, 74979, 408896, 417111, 164865, 311316, 417128, 364519, 162501, 358237, 421119, 182999,
    341716, 110649, 316344, 338459, 214406, 418793, 370839, 164940, 58032, 183061, 214423, 390224,
    191828, 323687, 124152, 388500, 224787, 331173, 406487, 301071, 414206, 285799, 278322,
    263751, 311839, 183203, 88391, 421131, 43436, 385510, 7394, 245438, 415825, 395225, 358443,
    253328, 183315, 245458, 301085, 352835, 231336, 21453, 367730, 381224, 387789, 165062, 287706,
    210091, 291835, 192046, 410203, 361480, 283572, 418103, 291856, 7768, 416911, 414809, 374975,
    183467, 183485, 41784, 358505, 363062, 7798, 363082, 7814, 418865, 291882, 386761, 58681,
    47471, 33010, 418579, 397003, 330972, 289163, 341795, 263999, 398912, 257031, 341864, 404431,
    360685, 231569, 347105, 231646, 340831, 377540, 186801, 383936, 207478, 110802, 126717,
    336299, 418891, 296761, 275594, 292692, 421148, 183737, 377641, 214869, 264211, 245698, 99239,
    214926, 306708, 299664, 7984, 8002, 407248, 120142, 278449, 395584, 162626, 374044, 8069,
    8143, 364031, 22487, 76019, 8222, 328320, 383161, 421163, 385703, 264308, 237890, 99301,
    247907, 215203, 301111, 364820, 237969, 311381, 44994, 363293, 377398, 382171, 184067, 421169,
    106554, 106576, 249157, 103953, 22967, 281247, 22988, 90238, 59443, 421193, 59500, 388638,
    419796, 403489, 23182, 76567, 90368, 245947, 410348, 8665, 276108, 8729, 367914, 8823, 155618,
    400260, 59673, 373047, 289416, 37230, 197132, 194977, 155771, 8970, 411951, 241791, 379252,
    373117, 360980, 162709, 318619, 412269, 421203, 77021, 343747]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1,
  1) c64c450 = m64c450 := by decide +kernel
private noncomputable def c64c900 : List Nat :=
  [333013, 177199, 307265, 37275, 207572, 314262, 260396, 376787, 360093, 184476, 33563, 349560,
    388050, 276463, 410451, 345531, 391953, 276474, 264827, 355096, 339361, 23937, 412302, 328989,
    62748, 276600, 60288, 121262, 60306, 281923, 47721, 91192, 225455, 91210, 121317, 342443,
    396443, 184815, 60451, 193146, 66076, 333185, 66088, 394418, 257628, 406554, 419548, 347705,
    267554, 9559, 361906, 358881, 248146, 9637, 364061, 184868, 24366, 186306, 186324, 24417,
    234586, 184904, 232503, 403647, 225619, 121636, 91556, 33805, 99969, 178738, 419087, 220737,
    384229, 24507, 91608, 225645, 421229, 407343, 400014, 401696, 126772, 185073, 265205, 134407,
    415556, 91965, 351391, 100180, 156820, 403720, 252287, 354274, 330696, 308011, 77918, 373679,
    141504, 363496, 280665, 42167, 51966, 374406, 238696, 390312, 25072, 363589, 368161, 259958,
    375167, 259979, 146497, 298101, 249388, 265500, 317235, 238812, 257962, 403889, 308159,
    413351, 358959, 373297, 388838, 240571, 292086, 141593, 325636, 279528, 25306, 92573, 148903,
    247629, 358982, 292106, 134935, 204543, 204580, 92621, 391349, 204592, 238920, 333395, 221013,
    246822, 399469, 298269, 138341, 282230, 413717, 239011, 277387, 277401, 48009, 138490, 421240,
    25790, 269524, 135405, 291242, 394112, 282049, 301549, 321664, 271953, 289903, 319139, 233225,
    135645, 277576, 226148, 408367, 412700, 135751, 359289, 93392, 401919, 248178, 334461, 205032,
    419561, 226268, 211385, 298702, 324880, 127229, 384523, 357681, 407546, 277733, 136058,
    353686, 284523, 26404, 93762, 277785, 138678, 138693, 421252, 147073, 302960, 68192, 34292,
    78729, 93863, 334332]
private theorem eq64c900 : m64c450 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1,
  1) c64c900 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  ((c64c0 ++ c64c450) ++ c64c900) = m64 := (fastChain (fastChain eq64c0 eq64c450) eq64c900)
private noncomputable def c65c0 : List Nat :=
  [48101, 37510, 26601, 9990, 63067, 34509, 37521, 37539, 43579, 48221, 27052, 43601, 94232,
    37637, 10053, 124438, 94223, 26955, 319, 123054, 94038, 94190, 100695, 157951, 208662, 284606,
    64648, 43847, 44566, 220097, 34745, 267993, 239, 340521, 128504, 254, 282294, 150289, 283,
    44556, 112113, 34616, 61576, 27195, 10311, 260271, 157871, 315972, 126940, 10471, 69862,
    100924, 279565, 272142, 94702, 46095, 243125, 277871, 115608, 26838, 64036, 357733, 402495,
    205480, 317031, 107107, 94574, 49474, 45865, 107054, 45273, 161228, 100847, 586, 195990,
    280334, 28289, 289948, 79090, 107841, 448, 243562, 160784, 35396, 124499, 63216, 222547,
    148644, 236290, 400348, 104431, 28048, 136412, 123214, 348594, 193502, 217618, 27815, 199538,
    53854, 233645, 129981, 53880, 1782, 79653, 49949, 37969, 287450, 101184, 272089, 260874,
    163821, 12324, 53796, 108876, 66982, 1694, 150927, 1718, 49599, 128747, 79818, 111521, 111341,
    272054, 67407, 284715, 255666, 36401, 70577, 94997, 101539, 1573, 129934, 115860, 291517,
    52865, 112548, 123261, 158404, 74276, 220795, 101664, 142930, 101174, 185842, 335555, 96395,
    12947, 108845, 163391, 209162, 340644, 304244, 151463, 221369, 292505, 221191, 200393, 294504,
    112733, 189805, 196645, 131410, 147242, 1256, 1474, 1282, 150745, 35086, 11031, 79951, 1155,
    151011, 11435, 12166, 199739, 12071, 35268, 126966, 205925, 142203, 256044, 200884, 97408,
    205733, 226791, 50069, 2248, 16409, 340883, 14923, 96510, 109547, 250156, 381001, 158624,
    373557, 40685, 96585, 261401, 304077, 159152, 161566, 164253, 229112, 304103, 84438, 46894,
    233870, 137100, 73284, 96719, 72316, 325788, 131775, 15127, 167445, 241064, 170827, 218295,
    125868, 299541, 320667, 170836, 50880, 85665, 73528, 170375, 369356, 84987, 294851, 36695,
    17298, 35772, 30342, 186039, 140537, 229617, 98345, 186725, 29233, 132729, 220569, 149376,
    199998, 168968, 254492, 44036, 80573, 1169, 161534, 11250, 36036, 200837, 116113, 96211,
    299171, 282399, 379812, 286934, 53006, 54448, 95864, 82420, 299221, 208263, 152165, 81483,
    229661, 250326, 212455, 179463, 128890, 131689, 96738, 327373, 273027, 165868, 311608, 249588,
    102033, 284768, 299266, 159254, 164558, 163458, 233758, 304746, 83337, 320169, 160990, 125852,
    55781, 170069, 212027, 418603, 241303, 140788, 322777, 130860, 310235, 407636, 125911, 147500,
    151737, 310498, 15439, 170907, 17006, 17020, 4524, 127121, 4545, 15497, 46990, 242191, 113367,
    144096, 142412, 288363, 140872, 161997, 66599, 195720, 193815, 83758, 315045, 108857, 189929,
    4907, 4918, 15784, 55293, 85122, 178356, 325800, 322648, 38468, 164413, 132529, 85288, 226961,
    109954, 278237, 97121, 54705, 85414, 171113, 270835, 200754, 5161, 31947, 5168, 350921, 3656,
    313147, 267200, 41331, 305073, 181925, 262505, 390751, 330017, 259789, 396771, 98685, 113866,
    405817, 320425, 368420, 230575, 182507, 126535, 305699, 305727, 305752, 32288, 394585, 388347,
    194582, 110600, 41553, 397463, 207306, 225158, 220688, 89732, 22760, 41869, 120419, 375899,
    419783, 155278, 106542, 326109, 225294, 276002, 394405, 215371, 192591, 166902, 287861,
    245892, 406871, 297139, 23236, 292913, 276082, 398369, 59610, 8742, 210257, 280605, 120942,
    382258, 402933, 345459, 188981, 246169, 162720, 302075, 366290, 168121, 368984, 192955,
    184458, 292260, 271915, 421277, 421281, 215920, 38672, 331234, 396415, 340848, 184791, 399234,
    121396, 343841, 99861, 386921, 45049, 366476, 419060, 77207, 42062, 361198, 350998, 347805]
private theorem eq65c0 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -1, 3) (0, 1, 1)
  c65c0 = m65c0 := by decide +kernel
private noncomputable def c65c450 : List Nat :=
  [384271, 289716, 356485, 246560, 228824, 297963, 156908, 216544, 257811, 397347, 252425, 134916,
    378635, 52224, 126853, 342969, 388014, 277472, 359553, 343006, 319182, 61216, 359259, 207963,
    355147, 93536, 228972, 236014, 354630, 383451, 242827, 324974, 359864, 354931, 239528]
private theorem eq65c450 : m65c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -1, 3) (0, 1,
  1) c65c450 = m65 := by decide +kernel
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -1, 3) (0, 1, 1)
  (c65c0 ++ c65c450) = m65 := (fastChain eq65c0 eq65c450)
private noncomputable def c66 : List Nat :=
  [111274, 34410, 63097, 160676, 85, 94408, 78781, 157769, 103054, 277817, 123080, 100758, 299006,
    27573, 10458, 94980, 95454, 94512, 94629, 221067, 69619, 53429, 139336, 39050, 100741, 285985,
    34949, 157914, 222014, 267643, 226737, 79174, 94470, 70886, 35925, 1299, 80389, 95638, 193934,
    80774, 151497, 200368, 114842, 1382, 139345, 70800, 150774, 1765, 129948, 28417, 42978, 28737,
    54109, 136529, 180418, 239758, 39774, 149158, 103764, 117522, 151637, 170290, 291650, 169992,
    123395, 325218, 300342, 66843, 270580, 152697, 124991, 83944, 54696, 30443, 208234, 325253,
    181737, 41265, 30474, 294995, 315574, 30667, 418669, 380317, 421297, 260234, 256151, 118480,
    398661, 258564, 230305, 348911, 57045, 243246, 274496, 24786, 302251, 216570, 413340, 410885,
    419181, 122737, 302894]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [41, 34340, 26685, 111316, 27154, 78892, 215, 34671, 114842, 34580, 129689, 103034, 315700,
    95454, 94010, 42708, 70070, 169545, 27064, 94119, 27870, 267656, 94625, 208122, 45789, 43738,
    70886, 112182, 80059, 125159, 220405, 12287, 44017, 35825, 70781, 139345, 268474, 208176,
    79542, 228033, 221067, 30750, 243334, 81336, 169717, 299473, 50581, 280473, 360468, 261752,
    181737, 168955, 64662, 80542, 158209, 261022, 80232, 80389, 95277, 1662, 205855, 12035,
    280362, 42978, 301869, 193917, 28741, 29411, 81047, 308930, 80774, 3896, 372201, 322347,
    115031, 151497, 158178, 17803, 142244, 147405, 239855, 357165, 152293, 291650, 169992, 97819,
    109575, 259274, 212530, 409849, 56387, 294831, 55885, 270580, 152802, 15794, 137617, 31852,
    5092, 315059, 330000, 418669, 295144, 380317, 407660, 113758, 402750, 177609, 118764, 76170,
    275957, 320983, 245810, 66704, 309965, 372435, 238155, 76465, 411566, 312105, 395414, 215663,
    234411, 381135, 312687, 333229, 139714, 77672, 91884, 279998, 314583, 78544, 302894]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [34410, 160676, 26685, 157769, 69619, 314902, 63097, 69687, 27154, 78892, 215, 299006, 10458,
    103054, 53429, 34949, 277817, 139336, 320568, 94119, 100741, 266421, 123080, 66947, 312135,
    95454, 285985, 139845, 42708, 27905, 94980, 205689, 94629, 27573, 208122, 338050, 376029,
    266568, 82903, 43738, 70886, 139345, 150774, 1765, 63282, 222014, 112182, 205679, 226737,
    54404, 294995, 128598, 377869, 128733, 129948, 125765, 80389, 272350, 39318, 125159, 299332,
    54870, 236569, 54421, 151497, 130040, 338000, 72250, 261752, 137617, 181737, 181606, 193827,
    45789, 64662, 12179, 293908, 70800, 1662, 115833, 301869, 28737, 54109, 29411, 268297, 200191,
    2879, 115031, 194076, 124665, 149158, 103764, 143797, 117522, 193726, 170290, 291654, 169992,
    123395, 218028, 147755, 4348, 56387, 229753, 206687, 267127, 152697, 291694, 15794, 29120,
    83944, 16093, 5098, 244185, 315574, 418669, 295144, 380317, 379783, 118480, 398661, 230305,
    243246, 359935, 402550, 221317, 192547, 66704, 418943, 419816, 76656, 246124, 381135, 162736,
    417016, 307674, 286525, 24786, 302251, 314583, 277274, 410885, 419181, 122737, 78544, 302894]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [111274, 41, 26586, 26685, 85, 111316, 34340, 160676, 103054, 10420, 161274, 125483, 299006,
    34580, 94629, 221067, 303058, 285985, 27870, 80059, 114842, 79174, 43738, 27168, 193917,
    294995, 64662, 61750, 12178, 267656, 80542, 70781, 150774, 1765, 80232, 46703, 67005, 299013,
    49648, 30750, 243334, 42978, 28741, 81047, 226737, 151497, 149158, 168441, 73183, 151637,
    4348, 66843, 262130, 261752, 16140, 299309, 315574, 66626, 421297, 57045, 177609, 197901,
    296109, 230816, 139714, 276947, 61390, 78544]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [48101, 41, 26601, 9990, 26627, 43562, 37539, 103, 48221, 26685, 37521, 38775, 34340, 10198,
    94232, 94190, 123054, 27089, 27064, 10053, 215, 94119, 112127, 27257, 199190, 64153, 27154,
    34580, 79001, 103034, 44566, 48508, 377, 208122, 10377, 150289, 100695, 94223, 100677, 94269,
    34616, 34671, 42579, 68305, 128504, 94010, 129689, 169457, 112159, 10718, 186587, 315700,
    95454, 39245, 52637, 243580, 69380, 124499, 293987, 139316, 136265, 195990, 271470, 179221,
    10547, 169545, 94625, 107054, 293777, 94921, 317031, 112140, 272309, 70070, 34992, 302145,
    196422, 291477, 228033, 42708, 160780, 161274, 12285, 28048, 46078, 150963, 205855, 112182,
    27837, 103488, 44019, 158209, 11059, 268096, 158270, 12035, 208176, 94799, 67449, 35078,
    163821, 136412, 49623, 108876, 150977, 95277, 61773, 220405, 36326, 38379, 64662, 70781,
    261022, 199232, 129981, 43685, 80232, 2296, 28114, 1782, 79653, 280362, 193895, 96395, 82044,
    164111, 151463, 109547, 211876, 158178, 142244, 164199, 229361, 287379, 189769, 201480, 70577,
    38082, 35825, 35861, 158202, 49572, 52813, 287245, 1299, 35133, 79947, 163881, 61726, 123261,
    268474, 151021, 95660, 66982, 63303, 108383, 11250, 36036, 107306, 13430, 222707, 117384,
    308930, 46299, 320461, 104793, 81336, 71807, 282504, 299435, 211826, 372201, 294259, 247167,
    82252, 272787, 261382, 40685, 82420, 123617, 376078, 17803, 270811, 50596, 139417, 72151,
    294504, 212469, 280473, 109813, 365489, 330190, 137100, 360468, 299516, 112763, 212490,
    212335, 113167, 160986, 325218, 407623, 190390, 311620, 5382, 4250, 4264, 229528, 67253,
    288216, 84835, 304870, 67528, 229815, 43287, 241077, 167627, 16183, 50377, 168955, 35062,
    35922, 70725, 163786, 282382, 42978, 148978, 28741, 255544, 126966, 200836, 63632, 96211,
    196491, 170660, 256044, 65293, 248907, 46756, 112065, 322347, 54448, 95864, 30967, 261401,
    169658, 262327, 293476, 357165, 176096, 273009, 142340, 278100, 131775, 102033, 317107,
    343691, 137217, 97819, 83312, 153220, 175923, 167470, 55823, 46955, 241301, 259274, 147755,
    84768, 170402, 273113, 4395, 273122, 294831, 126259, 16944, 180992, 17006, 127121, 126017,
    4549, 46990, 5513, 261656, 198380, 280524, 262130, 84987, 149276, 30166, 51049, 144127,
    411341, 143528, 30215, 162011, 267127, 364410, 82708, 209660, 85071, 171207, 300707, 255002,
    137617, 248056, 85414, 370698, 186725, 171113, 194325, 72689, 252968, 17712, 376096, 178409,
    408433, 305116, 132819, 351999, 374653, 144800, 256166, 353912, 402750, 283085, 182285, 57045,
    177609, 320425, 230575, 269062, 393900, 118764, 421323, 361251, 76170, 401453, 419506, 237907,
    225175, 275957, 120419, 227449, 332911, 283889, 120572, 192607, 420553, 411566, 76616, 203409,
    397164, 240886, 264572, 37207, 419531, 372339, 69560, 318642, 69164, 168125, 312687, 421330,
    358808, 328882, 386921, 421353, 403620, 347751, 77319, 350998, 410547, 258930, 415534, 91839,
    324545, 302429, 246560, 297919, 91884, 92049, 329191, 302852, 403737, 368111, 252324, 301348,
    42337, 257984, 52145, 258095, 168229, 25580, 279800, 52270, 277335, 298321, 420357, 298438,
    414658, 269577, 314721, 302894, 236030, 314806]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [48805, 69687, 34509, 282294, 43579, 254, 78892, 34745, 100847, 114842, 157871, 27195, 69862,
    100924, 43847, 150280, 94702, 104431, 272142, 61576, 45865, 125159, 124438, 260271, 267993,
    10273, 283, 52581, 357733, 94590, 340521, 43738, 10597, 46095, 142828, 35396, 161534, 1694,
    217618, 222547, 43601, 315972, 107841, 27870, 322201, 64779, 38109, 293885, 1662, 36028,
    158936, 28289, 221067, 142203, 97573, 168514, 152165, 292505, 131689, 189805, 73528, 30198,
    193815, 101539, 44036, 1497, 129934, 310445, 125765, 68531, 37969, 272054, 116113, 335555,
    299413, 226791, 53006, 299221, 142232, 38359, 81483, 212455, 72276, 151689, 244045, 241064,
    153208, 125852, 85665, 310235, 105688, 55885, 144100, 85759, 164322, 270580, 294851, 206699,
    229617, 250577, 131410, 149376, 31947, 56732, 36932, 368420, 194582, 110600, 219063, 155136,
    324171, 320983, 341959, 281225, 245894, 23236, 184316, 189016, 413799, 59856, 366290, 90706,
    410472, 405215, 24709, 421363, 329892, 162832, 134916, 25678, 373330, 330704, 108228, 370519,
    242827, 324974]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 298910, 34353, 10002, 69687, 196411, 69667, 66778, 10234, 303686, 48805, 70216, 147136,
    157950, 157871, 27195, 557, 27078, 10273, 64174, 68222, 38868, 27708, 114842, 52581, 100847,
    46095, 271373, 158936, 404024, 142068, 64779, 268222, 211534, 241188, 255869, 299413, 97573,
    178060, 195693, 239, 45218, 30716, 125765, 136612, 72795, 1662, 10944, 36028, 205882, 35461,
    266895, 378819, 64989, 268279, 222204, 83092, 143243, 151689, 189805, 105599, 55885, 44902,
    4708, 301954, 30198, 85760, 313026, 266840, 282606, 86821, 334383, 333801, 324171, 320983,
    281225, 90495, 421385, 192685, 184316, 203857]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8, 298910, 34353, 69687, 69667, 196411, 129144, 10234, 303686, 43579, 43847, 282294, 557,
    27078, 27195, 27708, 10272, 94702, 266383, 315972, 43738, 268222, 239, 52581, 38868, 142828,
    104431, 211534, 404024, 100847, 64779, 205829, 36028, 217618, 28289, 97573, 178060, 282606,
    103061, 261032, 30716, 1497, 125765, 72795, 1662, 28558, 10944, 158936, 28136, 35461, 266895,
    378819, 255869, 64989, 200287, 222204, 233870, 278071, 131689, 96738, 189805, 73528, 161602,
    4708, 30155, 30198, 82738, 104725, 389768, 36932, 334383, 324171, 281225, 90495, 184316,
    189016, 160038, 184458, 340617]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8, 298910, 69667, 10234, 43579, 34509, 114, 48805, 27325, 70216, 34745, 157871, 100924, 70113,
    43847, 27078, 285994, 254, 10273, 27708, 104431, 115784, 38868, 46095, 64174, 314938, 114842,
    267993, 283, 52581, 111316, 142068, 27870, 45855, 30690, 147219, 158936, 217618, 28289,
    340521, 315972, 69862, 271373, 1579, 125641, 241188, 404024, 311496, 178060, 159122, 222055,
    168514, 100847, 268222, 45218, 44036, 53880, 136612, 72795, 36028, 37969, 28136, 166950,
    35461, 378819, 255869, 64989, 335555, 299413, 226791, 53006, 212455, 222206, 44225, 131689,
    241064, 348516, 85665, 124763, 98023, 105059, 55885, 44902, 85760, 294851, 193815, 86821,
    194582, 89732, 324171, 320983, 414365, 367856, 421385, 413799, 51736, 366290, 203857]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75c0 : List Nat :=
  [48101, 26601, 100614, 9990, 157769, 43579, 26685, 314902, 27270, 69687, 94232, 78892, 10053,
    27154, 27089, 94119, 94190, 100695, 43847, 199190, 283, 79001, 48508, 34548, 34580, 220097,
    128504, 208122, 103034, 34671, 44556, 239, 282294, 260741, 254, 768, 42579, 27195, 45789,
    140006, 377, 315972, 126940, 26861, 125199, 94702, 94430, 260271, 186591, 49474, 103309,
    43738, 10597, 95454, 94590, 100942, 586, 169457, 315700, 39245, 107054, 10272, 94070, 272309,
    70070, 34992, 79895, 228033, 125159, 61576, 317031, 28048, 243580, 109357, 107841, 42708,
    195988, 277871, 94537, 2296, 129797, 229036, 312122, 375413, 1497, 136412, 268474, 94629,
    376029, 247080, 70886, 104431, 53854, 70954, 80232, 53792, 11250, 169545, 302145, 79836,
    287450, 94997, 163821, 205829, 48925, 112182, 272176, 100909, 12130, 310445, 125765, 37969,
    286168, 28289, 50581, 35825, 196009, 124925, 11493, 61726, 161534, 28558, 150610, 1694,
    205855, 217618, 101666, 101712, 140229, 82903, 255666, 46393, 142244, 80823, 338004, 377869,
    44036, 261022, 293885, 28402, 1662, 108383, 49956, 208176, 128747, 142203, 81768, 142938,
    54383, 372201, 13047, 115031, 228190, 30907, 211876, 30967, 29771, 299473, 376078, 61935,
    152293, 46959, 131410, 272089, 147242, 95466, 64662, 158370, 158209, 268241, 1474, 70800,
    49609, 96128, 95660, 95277, 74276, 272054, 68409, 28741, 147286, 220795, 379812, 286934,
    12768, 96395, 97573, 29718, 400367, 16409, 151463, 14128, 129328, 50596, 147405, 73093, 13346,
    110091, 250326, 200361, 365489, 128890, 137092, 73284, 131689, 96719, 84468, 360468, 117522,
    193726, 36469, 15127, 339678, 386707, 169992, 83312, 189805, 125868, 97887, 73528, 300506,
    229528, 31300, 130897, 67253, 125911, 249528, 415018, 198749, 31525, 55911, 195720, 193815,
    4850, 63452, 97011, 212648, 229617, 54719, 137617, 186725, 281099, 193827, 140563, 200754,
    50377, 168955, 350921, 313147, 315059, 3684, 36036, 61773, 301869, 104634, 29411, 308930,
    226791, 322347, 2178, 96491, 167310, 96585, 17803, 124665, 169658, 222204, 244233, 233870,
    50649, 152278, 96738, 233735, 178267, 278100, 102033, 291654, 317107, 159254, 233758, 82583,
    343691, 244252, 97819, 83337, 153208, 300124, 407623, 82603, 175923, 311620, 109575, 320667,
    244331, 212027, 50880, 73597, 241301, 140788, 147755, 310235, 186011, 55114, 69244, 17006,
    84851, 126017, 4545, 408617, 46990, 117826, 5513, 4645, 84949, 30155, 55891, 144096, 85759,
    194282, 161997, 151915, 30215, 267127, 364410, 82708, 132248, 85030, 189929, 309231, 322648,
    177444, 131278, 196645, 320678, 294675, 262216, 140537, 322243, 16075, 16093, 325253, 104727,
    250577, 74022, 241439, 84233, 346822, 270835, 131558, 51253, 31947, 3656, 168968, 389768,
    418669, 295144, 380317, 397557, 354192, 381240, 390815, 113758, 288503, 244588, 98685, 182285,
    368420, 230555, 230575, 213582, 362689, 349051, 182543, 421404, 126535, 359935, 358037,
    305727, 305752, 32288, 118691, 402550, 415375, 274627, 393890, 194582, 110600, 115261, 415389,
    194675, 331474, 118922, 309689, 315827, 207307, 62687, 361251, 419516, 221317, 375899, 419783,
    249122, 225210, 89972, 192547, 391878, 257312, 379605, 66704, 281225, 363316, 245894, 406871,
    420553, 340505, 238285, 76616, 23236, 90495, 120899, 210257, 203409, 421418, 339235, 419531,
    189016, 276259, 246169, 302075, 366290, 307282, 312687, 264675, 165359, 271915, 215847,
    207648, 297424, 358831, 421281, 339799, 187377, 276534, 187463, 111074, 121200, 225349,
    396415, 33666, 184791]
private theorem eq75c0 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -1, 1) (0, 1, 1)
  c75c0 = m75c0 := by decide +kernel
private noncomputable def c75c450 : List Nat :=
  [421430, 121396, 386921, 264953, 340617, 307674, 412807, 421353, 336803, 316082, 77319, 350645,
    384271, 420311, 381330, 258930, 402610, 24709, 289716, 121861, 92071, 421363, 405360, 25039,
    412437, 25148, 146467, 148469, 25394, 314627, 314651, 396577, 92854, 216990, 135253, 25678,
    403976, 298321, 370519, 308502, 414658, 271249, 363708, 163695, 298763, 302894, 242827,
    324974, 124363, 26441, 122975, 421447, 377291]
private theorem eq75c450 : m75c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -1, 1) (0, 1,
  1) c75c450 = m75 := by decide +kernel
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -1, 1) (0, 1, 1)
  (c75c0 ++ c75c450) = m75 := (fastChain eq75c0 eq75c450)
private noncomputable def c76 : List Nat :=
  [114814, 37510, 37539, 34509, 48221, 43601, 205398, 27052, 37637, 26923, 38771, 37561, 26955,
    557, 94038, 44566, 267993, 34616, 139336, 123054, 284606, 100924, 124436, 215, 61592, 285985,
    64036, 157871, 49320, 248572, 100791, 69781, 268, 26838, 100741, 139845, 357733, 287952,
    205679, 63216, 161228, 66947, 160784, 243535, 340521, 94574, 370652, 400348, 49336, 35396,
    233645, 43749, 64700, 111341, 124499, 220405, 243753, 94286, 150289, 272324, 94980, 236290,
    45865, 199232, 12324, 1718, 114900, 27573, 79090, 34568, 243562, 70915, 101539, 150745,
    128733, 291517, 63270, 112530, 123214, 45381, 1638, 158404, 79653, 185842, 2879, 162049,
    284715, 109547, 46894, 242354, 4907, 70577, 12179, 35062, 1282, 115860, 35078, 63282, 129948,
    11058, 79951, 80389, 151011, 66982, 11435, 12166, 104097, 260859, 35268, 79818, 200795,
    200837, 96211, 97408, 108845, 163391, 54870, 239790, 53006, 261190, 304244, 96510, 381001,
    130040, 209204, 84438, 124689, 131636, 179463, 85661, 178273, 299541, 130860, 190400, 170907,
    244093, 242191, 142412, 84987, 15784, 62387, 164413, 132554, 85288, 109954, 244185, 315574,
    85521, 126413, 149376, 267200, 102356, 362613, 421465, 6892, 76170, 22760, 22853, 225294,
    194908, 280605, 155925, 60055, 378235, 156254, 186639, 179821, 343841, 347805, 356485, 281987,
    397347, 235911, 92777, 78544]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [41, 114814, 34340, 34353, 37539, 48221, 303686, 37521, 10198, 43562, 64153, 129144, 27064,
    100677, 38775, 94223, 44566, 27257, 557, 267993, 129689, 112127, 215, 69388, 94038, 266356,
    52637, 128484, 266383, 136244, 123054, 94010, 714, 291479, 10718, 179221, 49336, 221081,
    124499, 53867, 340521, 10419, 94921, 370652, 199232, 80059, 10377, 271470, 236290, 10547,
    44019, 280362, 94799, 109547, 209535, 38379, 201480, 94286, 45353, 142828, 160784, 97308,
    158202, 108876, 163881, 268096, 123261, 63303, 114900, 220405, 170660, 255869, 162066, 270811,
    15005, 330190, 131636, 273366, 167428, 30198, 282604, 64779, 12304, 35861, 35062, 49872,
    70915, 261032, 35922, 70781, 44686, 43685, 11059, 70592, 158270, 68531, 1782, 79653, 282382,
    42978, 148978, 104579, 116142, 303917, 116155, 272464, 178060, 158178, 82420, 229361, 65356,
    259185, 287379, 242428, 397524, 212469, 262327, 124689, 143797, 212335, 50730, 84606, 55781,
    5382, 4225, 170907, 4708, 84987, 304531, 82738, 85071, 3556, 311675, 194325, 252968, 17712,
    376096, 353912, 362613, 36932, 118764, 210050, 283889, 120572, 186998, 60055, 328882, 399999,
    420146, 302429, 246560, 92049, 287734, 368111, 252324, 219781, 34229, 314806, 38750]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [34312, 114814, 37510, 34353, 303686, 43601, 27257, 61564, 37561, 26923, 38775, 267993, 34616,
    242108, 557, 26955, 124436, 161228, 100924, 69388, 266383, 100791, 79174, 268, 112127, 49320,
    139336, 714, 10530, 107247, 69781, 94359, 248572, 45865, 94911, 139845, 179221, 268096,
    221081, 201, 340521, 45353, 106967, 94574, 370652, 236290, 49336, 142828, 94799, 222588,
    27573, 53867, 243753, 10377, 272324, 158202, 128733, 105256, 114900, 109422, 70405, 13113,
    284715, 94286, 61592, 66376, 160784, 70915, 11059, 45381, 79653, 35268, 220405, 170660,
    308960, 272464, 151349, 81384, 268601, 15005, 278071, 244185, 100741, 70577, 64779, 12179,
    97308, 35882, 261032, 43685, 129950, 112530, 79951, 80389, 151021, 70606, 68531, 272350,
    63303, 104097, 39866, 260859, 127400, 3726, 104579, 116142, 303917, 209444, 209047, 116155,
    268279, 54870, 261190, 101387, 96506, 229361, 381185, 130040, 31074, 123664, 159152, 259185,
    287379, 242428, 212469, 124689, 131636, 273366, 242354, 389149, 170281, 178273, 50730, 84606,
    128900, 241269, 223428, 4225, 105553, 190400, 170907, 244093, 142412, 30198, 82738, 109951,
    344176, 83973, 132570, 3556, 282604, 40480, 270973, 315574, 376096, 256150, 362613, 111733,
    36932, 210050, 371934, 6892, 22853, 225294, 283889, 194908, 186998, 321054, 234400, 60055,
    413604, 290557, 184641, 232269, 216003, 318783, 37311, 409231, 359491, 236260, 349923, 92049,
    421474, 404727, 92590, 385960, 92777, 34229, 147061, 236035]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [41, 37510, 34340, 37539, 48221, 37521, 34509, 10198, 64153, 43601, 37637, 215, 100677, 38775,
    94223, 279565, 129689, 267993, 34616, 44566, 112127, 100924, 27064, 94038, 266356, 161228,
    150289, 94010, 179221, 111341, 291479, 124438, 123054, 157871, 94921, 357733, 267656, 80059,
    94574, 124499, 222547, 340521, 27870, 236290, 45865, 142828, 160784, 44019, 129981, 12324,
    268096, 150977, 11435, 280362, 94799, 348594, 220405, 35396, 158202, 70781, 35078, 123261,
    66982, 12166, 209162, 67407, 109547, 299221, 294504, 46894, 179463, 4907, 85414, 149376,
    70577, 12304, 35861, 35062, 49872, 101539, 1256, 1282, 150749, 129934, 291517, 79951, 108876,
    151011, 158270, 68531, 112561, 1782, 79653, 12035, 282382, 42978, 148978, 104579, 126966,
    200836, 116113, 170660, 256044, 65293, 97408, 81336, 112065, 53006, 82252, 54448, 168514,
    304244, 14923, 158178, 152165, 292505, 65356, 287379, 84438, 137217, 160990, 190390, 404040,
    55781, 170836, 170907, 55885, 84987, 15784, 252968, 5098, 17712, 376096, 19262, 36932, 118764,
    225158, 76170, 237907, 22760, 120419, 245810, 225294, 283889, 192591, 411566, 297139, 395414,
    343612, 192955, 405215, 350998, 356485, 246560, 92049, 329892, 252324, 78544]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [48101, 41, 37510, 26601, 9990, 48805, 37539, 34509, 48221, 103, 26685, 37521, 43579, 34340,
    94224, 43601, 94190, 10053, 124438, 94038, 94223, 157951, 111316, 215, 282294, 128504, 27154,
    123054, 64153, 94198, 150289, 34745, 340521, 157871, 315972, 44556, 48508, 112127, 69862,
    100847, 44566, 126940, 34616, 260271, 114842, 254, 34580, 267993, 94119, 34671, 27195, 43847,
    94010, 283, 129689, 79090, 52581, 104302, 100924, 112159, 70113, 272142, 46095, 448, 45865,
    94625, 42708, 205480, 271470, 161274, 28289, 124499, 289948, 123129, 221067, 10597, 94921,
    195990, 35396, 34971, 266568, 228033, 222547, 175717, 27870, 299013, 107054, 291477, 267656,
    28048, 44017, 35086, 35268, 217618, 205855, 37969, 303058, 159122, 400348, 70070, 103488,
    104431, 12287, 80542, 196009, 49872, 129981, 53796, 11435, 12071, 280362, 111341, 220405,
    36401, 70577, 101539, 70781, 1573, 38109, 53880, 11059, 95277, 66982, 1782, 79653, 74276,
    12035, 208176, 379812, 143051, 211646, 101174, 195858, 82252, 16409, 152165, 67449, 239855,
    272089, 64662, 35062, 158209, 1474, 129934, 260874, 163821, 1299, 136412, 79947, 108876,
    123261, 169218, 161534, 108383, 11250, 79542, 30750, 193895, 193917, 142203, 320461, 80774,
    104793, 335555, 81336, 96395, 311496, 299413, 67407, 2248, 168514, 304244, 151463, 109547,
    40685, 299221, 17803, 81483, 292505, 105363, 294504, 303242, 280473, 137100, 96719, 360468,
    163646, 241064, 137217, 189805, 160990, 325218, 348682, 118045, 348516, 85665, 170375, 212530,
    144015, 288216, 44902, 262130, 294851, 229617, 85414, 131410, 149376, 50377, 168968, 98430,
    94997, 1256, 268241, 44036, 1169, 291517, 68531, 150977, 112561, 49725, 28558, 1215, 36036,
    107306, 42978, 68409, 28741, 126966, 261086, 205925, 63632, 256044, 220794, 189693, 65293,
    308930, 46299, 12768, 321156, 372201, 226791, 322347, 53006, 54448, 95864, 381001, 158178,
    82412, 82420, 96585, 261401, 208263, 142244, 250326, 14966, 212455, 168441, 357165, 131689,
    176096, 151637, 327373, 102033, 50697, 151689, 164558, 163458, 97819, 190390, 311628, 125852,
    286991, 194174, 55823, 3121, 170836, 124763, 418603, 241301, 259274, 152496, 294831, 407636,
    137318, 126259, 16944, 84845, 310498, 180992, 170907, 17020, 127121, 4545, 46990, 105688,
    105059, 55885, 144100, 85759, 83695, 270580, 193815, 152802, 4918, 55293, 85122, 15794, 54705,
    31852, 116570, 110342, 171113, 5092, 43305, 17712, 30566, 273280, 408433, 305073, 400406,
    56732, 145057, 402750, 177609, 327575, 320425, 118764, 194582, 110600, 102558, 76170, 220688,
    89732, 249115, 22760, 41869, 275957, 320983, 341959, 237942, 120419, 324248, 326109, 179020,
    215391, 192607, 367870, 238155, 76473, 420553, 411566, 297139, 325414, 329865, 340725, 276082,
    342165, 215663, 343612, 189016, 413799, 59856, 257455, 366290, 90706, 168125, 368984, 418022,
    318681, 207648, 328882, 410472, 99861, 386921, 402607, 421353, 333229, 419060, 77319, 350998,
    187397, 410547, 402610, 24709, 139714, 356485, 246560, 279998, 276947, 301348, 122092, 419098,
    278894, 314583, 162832, 134916, 346445, 204698, 286149, 354630, 401951, 242827]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [111272, 26586, 93918, 69662, 160676, 26955, 64036, 100695, 299006, 61576, 125483, 94324,
    103034, 136308, 107841, 43738, 63067, 27168, 12324, 52865, 200393, 304746, 43902, 35421,
    35985, 196129, 293890, 116113, 101664, 286934, 304019, 50581, 212216, 322615, 233758, 147500,
    190204, 113367, 299309, 31947, 197901, 397463, 324974]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [26627, 38771, 43562, 150280, 70216, 100677, 142068, 125483, 27257, 226448, 27325, 103034,
    68305, 115784, 10273, 95454, 30690, 138723, 39245, 314938, 27064, 317031, 179221, 272309,
    136308, 64160, 227850, 241188, 284606, 45855, 271373, 160780, 12178, 35421, 45218, 35825,
    35922, 268096, 188386, 94799, 46078, 198672, 164111, 27168, 70811, 150963, 49623, 196129,
    80381, 61726, 268474, 28136, 112182, 255544, 378819, 170660, 117384, 112065, 304019, 229369,
    44225, 299516, 322613, 72383, 407623, 175923, 98023, 351941, 17006, 198380, 164322, 144127,
    171207, 4907, 137617, 194325, 29233, 285000, 353912, 182285, 383655, 352478, 41552, 414365,
    76616, 421385, 59610, 203409, 51736, 405192, 421497, 368111, 291447, 315490, 258095]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [26586, 38771, 100677, 100695, 27052, 377, 61576, 103034, 95454, 68305, 39245, 10273, 208122,
    272309, 161228, 317031, 94574, 78892, 107841, 43738, 45855, 348594, 27064, 193341, 125483,
    160784, 35421, 35825, 268474, 299473, 160780, 158202, 53854, 261022, 42642, 123214, 61726,
    1694, 49956, 112182, 116113, 170660, 282504, 209162, 14923, 50581, 229369, 72276, 44225,
    131775, 244045, 105602, 17006, 369356, 164322, 161997, 66599, 4907, 376096, 31947, 168955,
    182285, 368420, 225294, 283889, 203409, 280605, 395414, 381135, 77672, 121861, 91884, 302894,
    324974]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [111272, 26586, 93918, 69662, 94085, 70216, 27325, 94981, 375419, 125483, 64036, 103034, 285661,
    27035, 27064, 100677, 27168, 136308, 10547, 94324, 30690, 63067, 35421, 97323, 35985, 125774,
    49623, 116113, 378819, 304019, 229369, 167428, 212216, 15065, 97763, 190204, 385433, 197901,
    397463, 421497, 315490]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,7,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,5,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,7,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,5,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,3,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,3,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,1,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,3,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,1,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,1,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,7,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,5,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,7,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,5,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,3,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,3,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,1,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,3,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,1,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,1,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (2,1,4) (2,1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-1,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-3,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-1,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-3,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,-1,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-5,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-7,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-5,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-7,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,-3,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-1,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-3,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-1,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-3,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,-1,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-5,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-7,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-5,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-7,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,-3,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,1,4) (2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,7,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,5,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,7,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,5,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,3,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,3,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,1,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,3,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,1,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,1,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,7,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,5,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,7,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,5,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,3,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,3,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,1,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,3,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,1,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,1,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,1,4) (2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-1,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-3,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-1,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-3,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,-1,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-5,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-7,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-5,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-7,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,-3,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-1,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-3,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-1,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-3,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,-1,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-5,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-7,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-5,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (2,1,4) (8,-7,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (2,1,4) (4,-3,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (2,1,4) (2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo8.R04.PosX
