/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R02Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R02.NegX
/-- Packed bitset 0 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask0 : Nat := sunMask% [
  "f04481f00081ff0281g13/2afaff00f81ff1fd1f00181fccfcdf0448bg13/5f285fff3b3f2a3bff00391f0",
  "ff81f00f83ffff811f0fc15444c5g12/0808c1a8e8c9000fc1bf3fe38899c9988fcf0225cb0810ffbbafeb",
  "06ffcfaffffb22aff7d0f1d10200d1ffffff0f1ff1beaeabb232f3f22af3ffffff323ba322afa3222fa3af",
  "ffeb7777f7ffffff2236ab3a22fbbaaeab26f2e7ffffff22b3b7b223b72a2fa33333b32f3fa3908493b362",
  "b3900083ffffff8058a380a28fffffff9f1fd3800f83fccfcf80449b8800f3dfeccf95f3ffffffb3a2a3f7",
  "90ff93a10083a222f38f1f83f885f91882f11888f1ffffff99f9ff08a0f1199ff1cf8ff9a88df9888ff90f",
  "84fb0fa0f5999df99cf2fdffffff2ba3f79f81f10ca0ff0880fb4f9ff1131593311193g12/11199391f193",
  "f15f939f9fdf1111d3bb9f9bf1f5bb1911f399bddb1df397bffbbb37b3f79f119f1f1193f555d71f3ff356",
  "4fc7120581132091ffffff222af306a881464fc58f8fc1f211a1fb8f89820f8b1b00f19a8c8946f295affa",
  "ab22a3b79201b1ab9889ffffff0f1f81g120/5d4ff51f0fa15a0fa1ffffff4a0fa1ffffff080ff18f0fe10",
  "80fa9cccfed4c4fefffffffdccfed0cffaf2fffa32baff7f90fb1080fa1ffffff0fffa13404851400fff40",
  "083ffffff0408c954e4cf3effe38f0fc10f0181ffffff2626af0d41f19ccc8904f2852ff2a3ffffff9f019",
  "10400810f028b1f1fa1180495981c951084f5ffffff454cdf00a495100f958f0fd5ffffff888f9d2226bf0",
  "904f7f88cbf04f6952ff6ffffffff98f595f0049f000497ff1fb5ff94913faaf31ff091ffffffbffbf35ff",
  "4d55fcfd5dfcfd59f8999bfafbb1f849b1ff0f19ffcf91ff2d73ff2b33fa3bfbfc1911f80911f80933fbfb",
  "3decfdd9a8f999aafb9ffffff8b8f998faf998aff99ffaffb8acff98a8f99cfcfdf8a8ffffb9f998eff9fa",
  "fffbbfaefbf9a8fd9g12/9f9f99g120/988cad3204a5g12/111df500f4a5ffffff8f8fe5f045b5888ffd00",
  "04af88fcfdf98cad15f7b52ffea762fff79005b5ffffff0104af1f1fa5f355913223a3320ff1ffffff1209",
  "91ffffff060f81af6fe31311b18a8f898f058f0a01f1decdcd46ffc5affbbb22abb7920191g12/4f3f8511",
  "f59755d5d71084f7ffffff0088f700a28f62ffa78f8fc7008187888f8f8fcc8f08f0ff988c8f15f3972ff2",
  "af22a7bf9181972080870180870f9ff71f9f811f0f81g12/3f1f910faf810f0fc18f0fc10f0f818f8f890f",
  "ffab0f0ff9ff8f891fff856ffff7ffbfb79f1fb10fff83ffffffff1f91ffffffdff4c556ffc5g12/46fcf5",
  "46ffc5ffffff46f5c5dfffdd46f4dfcef4f5dffccf46f6cfffffff66f7ffd6f7d546ffc546ffc76fffc511",
  "15917f45c5131191ffffff09098901afa1898f89ff0fc10301ff898fa901058b0901ff998dc945f7f5ffff",
  "ff23e3b7915b910105910f05830f1f8154c5d59181851084a1ffffff0088a300e081088f81ffffff888989",
  "eeefef66e6efbbf3f3ffffff4ff285ffffff6fe7f7908191ffffff00808b0f9ff17444cf5555d555c4cfff",
  "ffff444ec544f4cd444fc5df4fe54645c5ccdfed4444ef4c54ffddeccdd5f7d5effeef6ef7f7d445d54544",
  "c54744c76f7ff7f88c8fb88889baafabffffffa88cf9a8e889b99f99afcfcfa88989a88f8daaaeabb888f9",
  "b88c89acfeddeffeefafafffb88999ffffffb9999baf9fcbf11ca9f115b9f014a9fffffff01efbf0b4a9f0",
  "1fa9ff1fe9f015fbf89faff01fabf814ffffbca9fcfeedfff6abf2b7bff0f5b9f014aff014afffffed77ff",
  "d5ddfddd55f7f5ffffff55fdd5f7f7f7f5ffd5dffffd55fdd5g15/7f7ddfffd5df7d57ffff777fff7d5f7d",
  "55ff5d555f5d75ffff53326af9320a91000cbffffff800889e4e4cdffffffaf0fdb00f98988ff8900ff9b1",
  "9f1f9dccccd04f28f2ff2eb22a3ff901199c8988ff0208b0f1f8b1144af1500a51f04a7fffffff109a1fff",
  "ffff92fa18f0fe1f131b1fdefed1105ab1900f19b8ee945f6af2ff2a323a3b7d301b90300af0100a30f1fa",
  "1g121/82f81fcf4e5f82f81fffffff828c1f9f191ffffffff6fc5faf3a3f8af8df8f4bbf82ff3f8ac89fcf",
  "f85fffeebfff7fff8219ffd75dff92083ff3f85322ea3322aa33a2aa3ffffff326af32aaaa32a6fa3af2fe",
  "f222ffbbbbfbb222eab2a2ef3baafebeefaaf3ffbb3ffffffb2abb32a2aa3262aa32fffa3"]

/-- Packed bitset 1 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask1 : Nat := sunMask% [
  "f00481f00081ff0081g13/2afaff00f81ff1fd1f00181fccfcdf0048bg13/4f285fff3b3f2a3b7f00191f0",
  "ff81f00f83ffff811f0fc15444c5g12/0008c188a8c9000fc1af2fe38889c9888fcf0004cb0800ffbaaeeb",
  "04ffcfafffeb22aff790f1d10000c1ffffff0f1ff1baaeab3222f3f222f3ffffff222aa322afa3222fa3af",
  "ffeb7777f7ffffff2226ab2a22f3baaeab26f2a7ffffff22a3b7b223b3222fa33333b32f3fa3900483b222",
  "a3900083ffffff80088380a08fffffff9f1fd3800f83fccfcf80048b8800f3dfcccf95f3f7ffffa3a2a3b7",
  "90ff93800083a222f38f1f83f884f11880f11880f1ffffff99f9ff08a0f1199ff18f8ff18889f9888ff90f",
  "84fb0f80f1999df90cf2f5ffffff2aa3f79f81f10880ff0880f30f9ff1111593111193g12/11199311b193",
  "f11f939f1fdf111193999f9bf1f59b1911f3999d9b15f397bffbbb33b3b79f119f1f1193f555d71f1ff356",
  "4fc5120081120081ffffff222af302a081464fc58f0fc1f20181fa8f89020f8b0a00f19a8c8906f285affa",
  "ab22a3b79201918a8889ffffff0f1f81g120/5c4fe51f0fa1180fa1ffffff080fa1ffffff080ff18f0fe10",
  "80fa1cccfed4c4fefffffffdccfed0cffaf2fffa32aafb7980fb1080fa1ffffff0fffa11404811400fff40",
  "081ffffff04088144e4cf26ffa38f0fc10f0181ffffff2626ab0c00f19c8c8904f2852ff2a3ffffff9f019",
  "10400810f00830f1f811004951004951004f5ffffff444cdf00a495000f958f0fd5ffffff888f9d2226bf0",
  "804f5f88c9d04f6952ff6b7ffffff90f595f0049f000497ff1f95ff84913fa2b31ff091ffffff3ffab35fe",
  "4d55fcfd5dfcfd59f8999bfafbb1f849b1ff0f19ffcf91ff2953ff2b33fa3b79f81911f80911f80933fbfb",
  "3decfdd9a8f999a8f99ffffff8a8f998faf998aff99afaffb8a8ff98a8f99cecfdf8a8ffffb9f998eff9da",
  "fffbbfaafbf9a8f99g12/8f9f99g120/988cad1004a5g12/111db500f4a5ffffff8f0fe5f005a5888ffd00",
  "04af88fcfdf88cad15f7b52ff6a722f7b79005b5ffffff0004a70f1fa5f315913223a3120ff1ffffff0209",
  "81ffffff020f81af2fe31311918a8f890f058b0a01f1decdcd46f7c5affbab22a3b7920191g12/0f1f8111",
  "f59755d5d71080f7ffffff0088f700a08722ffa78f8fc7008187888f8f8f8c8f08f0f7988c8f15f3972ff2",
  "a722a3b79081970080870080870f9ff71f0f811f0f81g12/1f1f910faf810f0f818f0fc10f0f818f8f890f",
  "ff8b0f0ff1ff8f890fff856fffe7ffafb79f0f910fff81ffffffff1f91ffffff5ff4c556ffc5g12/46f4f5",
  "46ffc5ffffff46f5c5dfffdd46f4cf4ef4f5defccd46f6cfffffff66f7f7d6f5d546ffc546ffc74fffc511",
  "15915f45c5111191ffffff01098101af81898f89ff0fc10101ff898f8901058b0901ff998d8945f7f5ffff",
  "ff23a3b79101910101810f01830f1f8154c4c5108081108081ffffff00888100a081008f81ffffff888989",
  "eeefef66e6ef3bb3f3ffffff0ff285ffffff6fe7f7908191ffffff0080830f9ff15444cf5555d55444cfff",
  "ffff444cc544e4c5444fc5cf4fc54445c5cccfcd4444cf4c44ffdccccd55f7d5effeef66e7f7d445d54444",
  "c54444c76f7fe7b88c8fb88889baafabffffffa888f9a8a889b99f99af8fcfa88989a88f89aaaeaba888f9",
  "b88c89acfa8deffeefafabbfb88999ffffffb9999baf9f89f014a9f115b9f014a9fffffff01cf9f0b4a9f0",
  "1fa9ff1fe9f015f9f89faff01fabf814ffff9ca9fcfeadfff6abf2b7bff0f5b9f014aff014abffffed55ff",
  "d5ddfddd55f5d5ffffff55fdd577f7f7f5ffd5dfffdd55f5d5g12/7ff7f7ddfddd55f7d57ff7f777f7f7d5",
  "f5d55ff5d555f5d75fffd53226ab100089100089ffffff00088944e4cdffffff8f0fc900f18988ff8900ff",
  "8b19f1f9dccccd04f28d2ff2ab22a3bf90019988888ff0008b0f1f891104af1100a11f00a1fffffff108a1",
  "fffffff10fa18f0fe1f111b1fdcfed0104ab0900f1998ca905f2af2ff2a323a3b79101b10100af0100a30f",
  "1fa1g121/82f81fcf4c5f82f81fffffff82881f9b191ffffffff6fc5faf3a3f8af89f8f48bf82ff1f8ac89",
  "fcff85fffaabfff7fff8219ffd75dff82083ff3f81322ea3322aa3322aa3ffffff222af322aaa3222fa3af",
  "2fef222bf3bbbfbb222eab2a2af3baaeabaefaaf3ffbb3ffffffb22bb3222aa3222aa32f3fa3"]

/-- Packed bitset 2 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask2 : Nat := sunMask% [
  "g37/b7fbfff5ff5fffffffddffdfbg17/dfff5fffff7fffffffbg11/bffbfffffffff7ff7g38/7g34/7g15",
  "/7ffffffff7g28/77ff7fffffff77ffbfffffff37fbffffffbff7ff7g11/bg10/bff7fff7g10/bg53/bg32",
  "/bfffbg40/bbfbg23/dfff7fffffffdfffffffffdg29/bg13/dfffdg11/7g13/bg15/7g19/5fff7fffffff",
  "7g23/dg33/7g11/bg254/7g11/dg11/7g11/5fffff5ff5ff5ffdfffffdffdg11/dfffffffbg12/7fffffbf",
  "f5fbdg14/7ff7ffffffff5g10/7g18/7ff3ff7ff5g20/dffff7fff5g20/5ffdg14/7ff7fffffff5fff7fff",
  "ffff5g18/dg10/ddffdg14/dffffdfffdg20/5ffff7g39/bfffffdg17/dffffbbg34/bg12/dffffbg35/bd",
  "fffffdfbffbg14/bdfbdffdg13/bfffffbg11/bg192/7g35/7fffff7fffff7g52/b1g17/3fffff7g29/5g4",
  "1/7g19/dg11/7ffbfffdfffffdfffffffbfffdg16/5fff7g10/bg11/bfffffbg33/7fbffffff5ff5fffffd",
  "fffffdfffffdfb9g14/dfbfffffb5fffff7fffff7fffffbffffbg48/df7g15/dg25/7g27/df7g24/5g14/d",
  "fffffdffdfffff5ffdffffffffdffdffdg11/dg194/dfffffffdg15/dfffffdfdg17/5g15/7g13/7g143/d",
  "g11/d7g20/bff7ffff9ffbffbfffbg13/dfffdg10/bg14/bffbg12/7fffffff5g21/7g11/dg31/dfffdg23",
  "/df7g158/bfffffffff7fffffdfffff7g11/dg19/bg11/bfffffffff5g137/7g11/7g14/bg14/7g10/bg48",
  "/7ffffbg35/7g75/bfffffff7g10/"]

/-- Packed bitset 3 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask3 : Nat := sunMask% [
  "g37/bffffffdg11/dffdg23/dg25/bg167/bg38/bg17/bg86/bg44/bffbg23/dg11/dfffffffffdg29/bg1",
  "3/dfffdg25/bg71/dg45/bg290/dfffffdffffffffdfffffdg14/dg31/bg27/dg38/dg29/dg191/dg22/bb",
  "g34/bg17/bg42/dfbg17/bdfbdg16/bg17/bg348/dg80/dg13/bfffdg31/bg11/bg48/dffdfffffdg11/dg",
  "17/dfbfffffbg72/dg98/dg20/dffdfffffdg11/dfffffdg214/dg15/dfffffdg193/dg11/dg21/bffffff",
  "f9fffffbfffbg13/dfffdg25/bg89/dfffdg200/dg17/dg19/bg11/bg200/bg53/bg111/bg18/"]

/-- Packed bitset 4 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask4 : Nat := sunMask% [
  "g37/b7fbg14/dg23/dg17/bg14/bg140/7g11/7g11/37fbfffffffff7ff7g22/bg17/bg158/dfff7ffffff",
  "fdg39/bg13/dfffdg11/7g49/5fff7fffffff7g57/7g11/bg266/dg23/5g11/7ffdfffffdffdg11/dfffff",
  "ffbg12/7ffffffff7fbg38/7g27/5g20/dffffffffdg49/5g11/5g29/dg23/dg29/7g45/dg23/bg34/bg54",
  "/dfffffdfbffbg14/bg20/bg17/bg234/7g59/7g17/bfffff7g29/dg61/dg11/7ffbfffdg17/dg16/dg14/",
  "bg63/5fffffdg29/dfbfffffbdg11/7fffffbg53/df7g15/dg95/dfffffdg233/dfffffffdg15/dfffffdg",
  "35/7g13/7g180/7g14/bg17/dg28/bg20/7g21/7g47/dg25/7g168/7g11/7g11/dg19/bg11/bfffffffff7",
  "g280/7g75/bfffffff7g10/"]

/-- Packed bitset 5 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask5 : Nat := sunMask% [
  "g37/b7fffff5g11/dg52/bg143/7g11/7g11/37g11/7ff7g22/bff7fff7g10/bg53/bg32/bg44/bffbg23/",
  "dg11/dfffffffffdg29/bg13/dfffdg25/bg35/7g11/7g23/dg45/bg290/5fffff5fffff5ffdfffffdg14/",
  "dfffffffbg23/bg27/dg29/7fffff7ff5g25/7fff5g191/dg17/dffffbbg34/bg60/dfbg17/bdfbdg16/bf",
  "ffffbg11/bg293/bg24/7g29/5g61/dg11/7ffffffdfffffdfffffffbfffdg31/bg53/bffffff5ff5fffff",
  "dfffffdfffffdfbg15/dfbfffffbffffff7g65/df7g359/dg15/dfffffdg49/7g155/dg21/bfffffff9ffb",
  "ffffffbg13/dfffdg10/bg14/bffbg20/7g21/7g43/dfffdg25/7g158/bfffffffff7g11/7g31/bg11/bg2",
  "54/bg111/bfffffff7g10/"]

/-- Packed bitset 6 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask6 : Nat := sunMask% [
  "g37/bffbg20/bg35/bg14/bg164/bfffffffffbg17/bg10/bg104/bfffbg119/bg161/bg358/bg312/bg97",
  "/bffbg14/bg20/bg330/bg112/bg65/bfffffbg83/bfffffbg702/bg46/bg329/bg212/bg165/bg18/"]

/-- Packed bitset 7 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask7 : Nat := sunMask% [
  "ffffffff9fbfff3fbbg13/bbg16/b7ffbfdfffdff7g16/dfffdfffffffbbg10/9fff9ff3fbbffffbbg124/",
  "bbffbff3f33ff3fffffffb3fb7ffffffff3fbbffffff777ff7ffffff733ffb7b3ffbfffffff7g11/3fff7f",
  "fbfbfffffffffbfbb7f3fb7g12/dff5f7ffffffff7fffdff7g14/dg11/df57ffdf5ff7g17/7fff7f7dffff",
  "ffff5f7ff7fffdf5ff7f9fdf95f9ff95f9ff1fffffffbg30/9ff95f95fb5ffff5fffffffdfffdffffff7bb",
  "7f7dfddff7fb7ff7fbffbffdff5fbffbb7fffb3g19/1ffb7fffff3ffffff51fffffbffbbf5fffbf9fffffb",
  "fffbfdffb7ffffff7ffff7ffffff5ffff3fffff75ffff3ffffff7f9ff3g12/7f3ff777bff1ff7ff5ffffff",
  "f35ff3fb9ff9ffffff7b1ff1fb9ffffffff5fffffffbg11/b9ff9ffffffffbffbg121/dffff5f9fb15b1fb",
  "1ffffff7b3fbfffffffdf1ff1ffffff591ff9dddffd5d5fffffffffdddffdfdg10/7bbff7ff9fbf5f1ffff",
  "fffff5fffb1fffdbdfffffff7f9b3ffffffff7fffd7f5fffffffbffffffdf19f1fffffff7ffffdf5ff1dff",
  "ff9fffbbdfff7ffffffffdf9fffd715f5ff3fbbff5ff1d9fdfdffbfbf51fdf5ffffff777fff51b5b5g18/d",
  "99fbf7337ff591ff7ff9fbff5f7f5g12/dff5bfffffff777ff7fffffdfffffd7fbff35ffff1g12/5ffff5f",
  "fdff5ffffffff9fffffbfbb5fffff5ffff1g17/77fbfbfffffff5f9ff17ffff77fbfb3dffffddffffddfbf",
  "b9fffffffbg14/b9fffffffbfffbffffffdg16/dffffbg13/dg17/dfbfb9g120/dbffff7fdg15/73bfff57",
  "f5g15/3d5fffbffffdb9dffdbfffffb9ffff7f7ffffffff73ffffdf97ffffffff7fffff5g126/bffbfffdf",
  "f7f39g10/3fff7f3ffbfffffb7fffffff3dffffb9fbffffffffbffffff9fbff7ffb7g14/dfffffdff7ffbf",
  "bfffbff7dffffb5f9ff3g12/7f7ff75fbff7df1ff3ffffff5f1fffdf9fff5ffffbdfdffbff9ffbfffff7ff",
  "ffffffbfffffbfff5ffff3ffffffff3fffffffffdffffdfffffdg12/dffdfdg12/dffdfddffffd57f5ffff",
  "ffffdffffff7g11/7f7ffdff7fff7fffdg12/dffff9ffffff5f3ff1ffffffffbfff5fbff1dffff9g12/dfb",
  "fff5f3fff5f3fffdffff9fffff5ffffff7ffff7dfffff5f3ff17f3fff5ffff3ffffffffbfb77bb7b3fffff",
  "f7fbbb77bffb3ffbfbffffffffbbbfbffffff7ffffffbfff3fffffffff7b7g26/bfbfffbff3fdfffffffff",
  "5f7f7fffffffff77ff7fdfffffffffdfffffff777f5fdfffdf577fffd7ffffdfffdf5f7g11/7f7fffffff5",
  "77f5f77ff7ff7ff7f9fdbfffffb9fbbfbbg13/bf9b9g13/99bf9f9bfbdfbbffbf99ffffbffbbfdg18/bfbg",
  "15/9ffbfffdb9ffdfb9g20/b7bbff5ffdffffffff1dfbffffbfff1ffbff1ffffffffdfffffdfff7fffff7f",
  "ffff7bfff9fffff3ffffffffdfffffddfffff77f7f7g13/7f7f7fffff5ffffff55fdf5g17/7g11/dffffff",
  "7ffff7fff7ff5ff5f5f7fff75ffff5fbffffffbfbb511ffbfffffff33bbff5f5fdg13/1f9f9g12/59fffbf",
  "ddffdfdfbbffff7ff73bfffdf91bff999ffffffff5f9ffbdfffffff9fffdf1fbg10/bbg11/bfffffffff33",
  "g10/5fffdf1fffdf9ffffff7bfffffffffbfbfdf93bg13/df1fbg125/bbffffffffbfbbffffffffbg24/bf",
  "bffbfbffffffbffbffbffbfbbffffbg15/bbbfffffffffbfbbffbfbfffffff7g17/77fbf77ffff3g13/7ff",
  "fbfffffbffffff7g10/bfffbfffffff7fffffffffbfffffbf377fff3fffff3"]

/-- Packed bitset 8 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask8 : Nat := sunMask% [
  "g55/dg23/dg32/bg140/7fff7ffffffff7g11/7fbfffffffff7ff7fffffffbfffbg13/7g177/5g44/ddfbg",
  "13/dfffdg11/7ffddg55/7g37/bfffbfdffbg12/7g11/bg266/dffdffffffff7g11/5g11/7ffdfffffdffd",
  "g11/dffdg17/7ffdfffff7g28/7fdg17/5g17/9f5g23/9ffffbdg28/bg20/5fdf5fffffff77g28/dg18/df",
  "fffdfff5g15/5fffffffff7g45/dg23/bg34/bg42/dg22/bg36/dffffbg182/7g25/7fffbfffffbg218/bg",
  "38/7fff7g28/bg33/7g11/5g11/7g23/dffbfffff7g23/bg45/dg17/dg27/7g57/dg17/dg41/9g26/7ffbg",
  "182/7ffdfdfffdg17/dg15/7f7g13/7g43/dfdg15/bfdfffffdg13/bffbbfdg105/bg17/dfff7g11/7g33/",
  "7f7f7g15/7f7g15/dg31/dg15/7fffffffff7g24/dg18/dfdg17/dg19/ddffdfdg18/dg49/bg11/bg41/bg",
  "11/bg290/7fff7fffff7g69/bfbf7g10/"]

/-- Packed bitset 9 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask9 : Nat := sunMask% [
  "ffffffffdg22/bg17/bg53/bg140/bbfffffbff7g11/7g11/7fbbffffff7g11/737ffbfb7ffbfffffff7g1",
  "1/3ffffffffbg11/bb7f7fbg13/dffff7g12/dff7g14/dg14/7g29/7f7g23/7fdfff9ffdff9dfdff7g38/d",
  "ff9dfdffbdffff5fffffffdfffdg11/7g20/dff5g144/7f7ffff7fff5ff7ff5fffffff3dff3fbdff9fffff",
  "fff5ff5fbfffffffff5fffffffbg11/bfffbg11/bg131/9dg23/dffffdffffffdffffddffffddg11/dffff",
  "dg36/dfffb9ffffbdfffffff7fdg15/7f5fffffffbffffffffd9f1fffffff7g15/9ffffbdg36/dg11/dfff",
  "f7ffffffff7fffffffb7g18/dfffffff7fffdf5ff7ffdfbffffff5g16/bfffffffff7ff7fffffdfffffdff",
  "fffb7g25/dffdffffffffdffffffffb5fffffdffff9g18/7g17/7fffff7fffffdffffdg34/b9g11/bg23/d",
  "ffffbg158/bg22/77g25/7fffbfffffbg28/77g16/7fffff7g126/bg11/7dg10/7fffffbfffffffff7ffff",
  "fffbdffffbdg10/bffffffdffff7fff7g35/7dfffffffdff3g12/7f7fff5fffffdf5ff3ffffff7fdfffdfd",
  "fff7ffffbdfdffbffdffbg29/bffffffff7g33/dffdg20/dfffff57g10/dffffff7g11/7g40/dg17/dffff",
  "9dffff9g12/dfffffdfffffdg16/dg23/bg24/7ff7f7ffffff7ffbbffbffbbffffbffffffffbfbfbffffff",
  "7ffffffbfffbg10/b7g28/bffffff3g11/df7f7fffffffff77g14/dfffffff7fffdfffffdfffffffdfffff",
  "dfffdg15/7g15/77fffff7ffff9ffbffffffbg19/bf9bbg13/9dbfbfffffffbfffbf9fffffbffbbfdg20/b",
  "g15/dffbffffb9fffff9g22/bbff7ffdg20/7ffbff7ffffffffdfffffdg26/7ffffffffdg12/77f7g17/7g",
  "14/d5fdg38/7g18/7ffff5ffffffbfffffffffb777g12/bbff7f7g15/3fbfbg13/bg14/bffff7fff3fffff",
  "fffbffbg15/bdfffffffdfffffdg12/bg12/bg10/bg14/dfdfffdfffffffffbg35/bg125/bbg45/bfbg22/",
  "bbg22/bg11/bbffffbg26/7fffffffff3g17/bfffffbg17/bg29/bf7fffbfffff3"]

/-- Packed bitset 10 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask10 : Nat := sunMask% [
  "g79/dg32/bg140/7g11/b3fbfffffffff3g14/7ffffffffbg16/7g15/7g149/bg11/7fffffffbg36/9dfbg",
  "13/dfffdfffffffff7f7g17/bfffffffbg32/b7fffffbg31/bfffbfdfff7g11/7g11/bfffff7g263/7ffff",
  "ffff3g11/3ff9ffffffffbffdg50/3g28/7fdf7g15/5fffffffbffffffff99f5g23/9fffbbdfff7g16/3g2",
  "8/5fff7fffffff77ffffffff5g20/dg17/dffffffff5g25/7fff7g41/dfffffdg16/bbg100/b9g35/dffff",
  "bg182/7g25/7g189/bg11/7dg10/3ffffffffbg15/dffffb9fbg15/9ffff7ffb7g28/bg12/bg20/7fffffb",
  "ff7ff1ffbffffffff9fffff9g17/9ffbfffff7ffffffffbfffffbffffffffbg45/dfdg17/dfffffffffdg1",
  "5/7g23/7g269/7f7fffffffff7g15/dg11/dg23/dg15/7g15/7g11/bg31/9b9g14/9bfdfbbg16/bffbbfdg",
  "18/bfbg53/bbg22/bfffbffbg17/dg20/bg28/7f7f7g15/7f7fffffdfffffffffdg31/dg15/7fffffffff7",
  "g11/bg12/dg10/bbbbffffdfdg15/bfdg19/ddffdfdfbbfffffffffbfffffbfbffbbg43/bg11/bffffffff",
  "fb7g10/dg19/bfffffffffbfffffb7bg144/bg20/bg24/bffffbfbffffffbg10/bg68/7fffffffff3g23/b",
  "g17/bfffbg25/bf7fffbffffff"]

/-- Packed bitset 11 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask11 : Nat := sunMask% [
  "g10/bfff7fbbg37/dfffdff7g49/bg131/bbfffff3fbfffbffffffff7g11/7fbfffffff7ffff7fffffffbf",
  "ffb7b7g10/7g11/3fff7g39/5f7ffffffff7fffdff7g14/dg13/77g31/7fffffffffdg504/b9ffdg13/bff",
  "fffffffdfffffffffddfffdddfffdfddfffffffffdddffdfdg22/dfdg19/bffffffff7f9bg13/dff5g14/d",
  "ffdf5fffffff7g10/dffff9ffffbdg14/dfffdfdfffffffbg20/5fdf7fffffff7g28/ddfffff7g12/dffff",
  "dfff7g15/dfffffffff7g27/3g20/dg20/b7fffff7g27/bg13/7g27/bbg22/bg36/dg163/bg23/7g29/bff",
  "fffbg189/7g67/7fff7g47/3g12/7f7ff77fffffff5g21/7g13/dffbg29/bg42/dffdg20/dfffff77f7fff",
  "fffffdffffff7g11/7f7g31/bffffffff7ff3g12/5ffff5g18/dfffff7f7fffffffffdffff9fffff5g11/7",
  "ffffffdffffb7g142/5g14/7ff7g23/5fffffdf5f7g13/df5g13/7f7g13/7g20/bbfbffbg16/dg15/dg11/",
  "bfffbfbfffffbffbbfdg44/bbffffb9g26/5g12/dg10/5ffbff7g14/dg20/dg28/7f7g17/7g15/dfdg53/d",
  "fff7g23/d5g10/77ffffff5fdg13/dfffdg19/ddffdfdg11/7g12/ddg28/dfbg10/bbg11/bg33/dfffffff",
  "bg11/bg150/bg71/bg67/7fff7fffff7g71/bf7g10/"]

/-- Packed bitset 12 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask12 : Nat := sunMask% [
  "g31/bffbffb3g16/ddg22/5g17/9ffbff7fffffbffbg140/7g11/3ffbffffffff33g11/7ff7ffffffffbg1",
  "0/bbffff7fff7g17/7g45/bbffffbbg58/bg11/bfbg27/df7fffffff9fdfffdf5f5g14/9g11/9dfbg13/df",
  "7fdg11/7g49/7f9ffffffb3f57ffbfffffffff9fffffffffdg11/bbffbfdffb7g11/7ffffbfff7ffbf7g28",
  "8/1ff9ffffffff1ffdffdffdffdg11/dffdg14/bff7fffff5ff3g28/7d5f7fffffffffdfffff5fffffffbf",
  "fffffff51f5g23/9fffffdfff7g16/3bfbg25/5d5f7fffffff5fdfffffdfdg19/ddg17/dffffdf7f5g13/d",
  "fffdf77ffff7g45/dfffffdg11/dffffbbg17/9g16/bfffffb9g52/b9fffff9g11/dfbbfbdg13/bbfb9fff",
  "fbg11/bg290/bf9bg21/bbf7g20/dffdfffff5g11/7g37/7d5fffffffffbf9fffbfbbff3g12/95f7fb9fbf",
  "ffdg11/9ffff7fff7ffffffffbfbffbffb7fbfbffffffbg35/bfffffb1ff1ff9ffffffff1ff5ffdfbg15/9",
  "fb9ffffbfffffffffbff7fffff1g51/dfdf7g13/5fdg25/7g23/7g281/5fffffdf7fffdfffdffffffff77f",
  "dfdfffdg17/dfffffdfffffffff7f7fffffff77ffff7g41/bf9b9f99ff9ffffffff99fdf9bffdg13/bffbb",
  "fdg17/9ffb9fffffffbffbg32/9fffff9f5b9g19/9ffbffbbffbg13/dfffdfff7fffff7fffbffbff33ffff",
  "bffbg20/7f7f7fffffff5fdfffffff7fffffdfffffffffdg27/dfffdfffff7fffffffdfffdfffffff7g24/",
  "dg16/dfdfdg15/bfdfffffffbfffbfffffffddffdfdfbbfffffffffbg10/bbbg29/5f7fffffffffdbfffff",
  "ffffbff9ffffffff37f5fffffdffdffbg16/bffffff7ffbfbfffffbbff7g162/dfffff9b9g15/bffffbfbf",
  "fffdfbg10/bfffffbdg16/bg11/bg32/7fffffffbf3g23/bg17/bfffbg19/3fffbfbf7g10/"]

/-- Packed bitset 13 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask13 : Nat := sunMask% [
  "g37/b7g17/dg52/bg143/7g11/3ffbffffffff37g11/7g23/bg73/bg116/9g131/57g22/dg12/bg34/7g28",
  "8/7g11/1g23/dg59/dg35/5g53/bg28/7g11/5g29/dg18/dg22/dg11/7g68/bg35/bg59/bg21/bfbg15/bf",
  "bfffffbg11/bg293/bg125/bff7g12/9fffffdfffffdg29/bfbg53/bfffffbfff7g11/1fffffdfbg15/9fb",
  "fffffbfffffffffbg424/dg17/dg53/7g44/bffdg12/9ffff9bg19/bg68/9ffffffffbg20/9ffbfffbg46/",
  "bffbg104/dg11/7g158/bg21/3g31/bfffffffffbfbg201/bg88/7g83/7g10/"]

/-- Packed bitset 14 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask14 : Nat := sunMask% [
  "g34/bfff7g64/7fffffbg143/7g11/bffbffffffff33g11/7ff7ffffffffbg20/7g17/7g153/df7fffffff",
  "9fdg35/dfbg17/dg11/7g58/b7f77ffbg19/dg11/bbffbfffff7g11/7ffffffff7ffbf7g288/3ff9ffffff",
  "ff7g50/5g31/7fdf7fffffffffdfffff5fffffffbffffffff5ff7g23/9fffffdfff7g16/3g30/7f7ffffff",
  "f5fdfffffdfdg38/dffffff7fdg13/dfffdfffffff7g68/bbg34/bg59/b9fffff9g35/dffffbg330/7g23/",
  "dfffff5g11/7g37/7dg10/bffffffffbff3g12/dffffb9g17/9g17/bfbffffff7g53/7ff3ffbffffffff1f",
  "ffffdg17/9ffbg14/bffffffff7g53/dg349/5g24/7g42/7f7g57/9b9g14/9ffffbbg16/bffbbg75/db9g2",
  "2/bfffbffbg17/dg20/bg30/7f7g17/7fffffdg41/dfffff7g44/dg18/dfdg37/ddffffffbbfffffffffbg",
  "10/bbbg41/dbfffffffffbg11/3g11/dg19/bfffffffffbfbfffffffff7g191/bfbffffffbg10/bfffffbg",
  "62/7fffffffbf3g23/bg17/bfffbg23/bfbf7g10/"]

/-- Packed bitset 15 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask15 : Nat := sunMask% [
  "g38/7g70/bg143/7g11/3ffbffffffff37g11/7g23/bg190/9g24/9g103/bff77g22/dg12/bg34/7g288/7",
  "g11/7g83/dg35/5g53/bg40/5g29/dg18/dg22/dg11/7g164/bg47/bg302/bffbg104/7dg10/bfffffbffb",
  "ff3g12/dffffb9g35/bfbg53/bfffffffff7g11/1fffffdg17/9fbfffffbfffffffffbg412/dfffffdg23/",
  "dg95/bffbg15/9ffff9bg19/bg32/bffbg32/9fffff9ffbg20/dfffffbbg41/bffffbg278/bg21/bg41/bf",
  "bg290/7g83/7g10/"]

/-- Packed bitset 16 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask16 : Nat := sunMask% [
  "g37/b3g16/dg23/dg173/7g11/3ffbffffffff33g11/7ff7ffffffffbg11/bffff7fff7g173/7fffffff9f",
  "dg34/9dfbg13/dfffdg11/7g49/7fbffffffb7f5fffbg19/dg17/dffbg12/7g11/bf7g288/1ff9ffffffff",
  "1ffdfffffdffdg11/dg17/bff7fffff7ff3g28/7fdg11/dfffff5fffffffbffffffff5ff5g29/dfff7g16/",
  "7g28/5f5f7fffffff5fdg27/dg18/dffffdf7f5g20/7ffff7g45/dfffffdg11/dffffbbg34/bg59/b9ffff",
  "f9g40/bg304/9bg24/7g29/5g63/bfffffbbff7g12/dfffffdfbfffdg16/7fff7ffffffffbfbg53/bfffff",
  "b5ff1ff9ffffffff1fffffdfbg15/9fbfffffbfffffffffbff7fffffbg51/dfdf7g15/dg25/7g317/dfffd",
  "g11/dfdfffdg33/7f7g13/7g43/db9fddffdffffffff9ffdf9bffdg16/bffdg21/bg51/7bbg22/bfffbffb",
  "g17/dfff7fffff7g10/bfffffffbg20/7f7f7g17/7fffffdg41/dg25/7g158/bg21/3g11/dg19/bfffffff",
  "ffbfbfffffffff7g168/bfbg20/bg88/7fffffffff3g45/bg19/3fffbfbf7g10/"]

/-- Packed bitset 17 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask17 : Nat := sunMask% [
  "g10/bbff77fbg19/95fbffffff1fffffffdfffdfb77g15/dfffdfff7fffffffffb5g13/bg12/bg18/3f7ff",
  "3g12/bffff3ffffffbfffffff7g14/bg24/bffffbg12/bfffbbbffffffbfffbffffff777ffbfffff7f77fb",
  "fbffffb7f7ff7fffffffbfffb7b7fffbbffbbg12/3fffb7f37g21/bff7b3fffffff5f5bfffffffbf7fb3g1",
  "8/ddg11/377fbdd5g10/dg15/7ffffffbfffffb7g11/bfffbfffffbfdfffbffffffbdffffdffdfffbg16/b",
  "ffffbffddfbdff9ff9fdff9fdfffdffffffbfffffffddffbg18/bfffbbffffbg12/35fff3fff7fff3ffff9",
  "fffffddfdffbbfffbfffffffdg13/bffffffff7ff7f7fffdff9ffffbg254/7fffbfffb9fb5fb3ffffff7f7",
  "fb3fffffffb5fffdffff55d7ffdfdfffdfd5fffffffffdddffdfdffbfffffff3ffff7fbffff9fdfbg13/3f",
  "f7b7bffffff7f9bfffffff77ddff5ff7g13/35ff5f5fffffff7ffffffdfff9fdff9fffbbdg18/dfdfff3ff",
  "fbfffffff7ff7f7fffffff5f5f7ffffff75fdfffffffff5dg16/dfffff7ffff5dd5fffddffffdg19/5ffff",
  "fdg19/7g10/b3ffffffbffff3dffff5ffdfffdffff5ffffffbffffbfffffb5fffff9ffff9g11/73fffbfff",
  "ffffdfdg31/bfffffffbfffbdfffffdfbffbg14/bg10/dbfffffbffbdg16/bfffdg141/bfffbfbfffbg13/",
  "3f7ff77ff7f7g14/77ffbg34/7ffffffff77ffffffff7g15/bbg11/3ffffffbffbb3g10/bfbffff3fff7f7",
  "g40/b7g24/7ff7bg19/bdd9ff5ff7ffffffbfbffff7ddfdfffdffffffddff5df9ffffffbffdffbffff7ff3",
  "fffbff7f7ffbfdfbf3fffbfffffffbfffbfbfffb9g12/3f5fb57g11/bg10/dbg10/bffdfffffdfb9ffffbd",
  "g10/b7ff5fffbfffbbg42/dffdfdf7g10/5ff5fdfffffff7f7ffdff5ffdg20/7g26/3ff7f3ffffffff73f3",
  "ffffffbff9f97ffff5g11/9ffffffbfffffff77ffdff9ff9ffff9fffffdffffff3ff3f7ff7fffdffdfb3g1",
  "1/7ff7f7ffffbfffffbg13/5ffff7ffffbfffffffdg14/7fffff3g11/bbg25/7fffbg10/7fffffffdg14/7",
  "ff7fffffdfdg12/7df5fffffdf5f5fffff7fffffffdfdg13/7f7fff5g144/bbffffb9g14/dg23/75g10/5f",
  "fbff55g13/dfff7g11/7ffffddbfffffbfffffff7g12/7f7g17/7g15/dfdg17/7g20/7ffffff7f7fffffdf",
  "ff7g13/7fffffffffd5dfffffffff55ffffff5fdg12/5dfffdg12/5df5ffdddffdfdfffffff7ff7ff7fff7",
  "55ffffddg14/bfffbfbfffbg14/dfbbg11/bf9ffffffdfffffdfffffbfffff9dffffbdfffffffbfffffffb",
  "ffbbg13/bg132/bfffbfffffffbfffbg37/bg11/bfffffffffbg42/7ffffbfffffbg12/77g11/bg23/7g11",
  "/bg23/3fffffffffb7g11/"]

/-- Packed bitset 18 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask18 : Nat := sunMask% [
  "g61/bg35/bg14/bg167/bffffffbg17/bg10/bg104/bfffbg119/bg161/bg289/bg44/bg14/bffffffffbg",
  "60/bg34/bg29/bg186/bg97/bg38/bg443/bg65/bfffffbg83/bfffffbg23/bbg179/bg497/bg46/bg329/",
  "bg384/bg12/"]

/-- Packed bitset 19 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask19 : Nat := sunMask% [
  "g10/bffffffbg20/dg16/dfffdfbg17/dfffdg28/bg61/bfffffff7g14/bg24/bffffbg18/bffffffbfffb",
  "fffffff77ffbffffffff7fbfffffff7ffff7fffffffbfffb7f7g25/bg38/dfdg32/ddg29/dg51/bfdg11/d",
  "g39/bg13/dfffdg402/bfffb9fbdfbbg10/bbffffffffdfffffffffddfffdfdfffdfddfffffffffddfffff",
  "dg22/dfdg39/77ddff5ff7g14/dffdfdfffffff7g10/9ffffbffffbdg18/dfdfff3fffbg20/5fdffffffff",
  "75fdg27/dfffff7ffff7ff7fffffffffdg19/dfffffdg31/3g20/dg20/bg29/7ffffbfffffffffdg31/bg1",
  "1/bg26/bg11/bfffffbffbg21/dg147/bfffbg13/bf7ff7g24/bg34/7g174/bdd9ff5ff7g14/ddfffffdg1",
  "0/7g12/dfffffff7g20/3g22/bg14/5ff7g47/bg17/7ffdffffffffbg42/dffdg27/7f7ffffffffdg20/7g",
  "40/77f3fffffffffbf97ffff5g26/77ffffffff9ffffbfffffdfffffffff3f7g11/b3g142/dg14/7ff7fff",
  "ffdg17/5fffffdf5f5fffff7fffffffffdg13/7g156/bbg39/5g10/5ffbff77g13/dfff7g17/dffffffbg2",
  "0/7f7g17/7g15/dfdg17/7g35/dfff7g23/d5g10/55ffffffdfdg12/5dfffdg15/7fffdfffffdg24/ddg20",
  "/bfffbg14/dfbbg11/bffffffffdg23/bffffffffbg11/bg13/bg208/bg66/77g47/bg33/bg12/"]

/-- Packed bitset 20 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask20 : Nat := sunMask% [
  "g37/b7fbg14/dfffdg19/dfffdg13/bdg13/bg152/77g10/77fbfffffffff7ff7g11/bfb7g66/dg51/dg65",
  "/dg11/dg36/ddfbfffdfffffffffdfffdg14/dg58/7g29/dg27/7g11/bg266/dg11/7g11/5g11/7ffdffff",
  "fdffdg11/dffdffffbg12/7ffffffffdfbg26/7fdfffffffff7fdfffff7g17/5f5g20/dff9ffffbdg20/df",
  "ffffffbg20/5f5fffffffff5fdg27/dg11/dg11/dg25/dg52/dg20/bg17/9g26/dg44/dfffffdffffbg14/",
  "bg20/bdg20/dg170/7fff7f7g15/7g37/7g175/dfdfffff7ffffffbg10/dg15/dg11/dg32/bg33/7g41/df",
  "ffffdff9fffffdg11/7ffdffffffffbg45/dfff7g13/dg17/5g64/7g14/dfffff5g41/9g15/3f7g11/bg16",
  "9/dg15/dfffffdfdg15/dfdg13/7f7g194/7g14/bff55g13/dfff7g16/dfbfffffbg20/7f7g17/7g17/dg1",
  "7/7g35/dfff7g24/5g10/57ffffffffdg17/dg13/dfffffddffdfdg18/dfffffdg55/bg27/dg13/bg302/7",
  "g81/bg12/"]

/-- Packed bitset 21 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask21 : Nat := sunMask% [
  "g10/bbfffffbg43/bg35/bg14/bg61/bg22/bg48/bg33/bg24/bg31/bg38/bg44/bfffbg42/bg22/bg47/b",
  "g17/bg408/bfffbbfbffbbg79/bffffffffbg19/bg65/bffffbg34/bg143/bbg41/bfffffbg11/bg58/bg5",
  "0/bffffffffbg511/bg22/bg53/bg11/bg29/bg209/bg15/bg14/bg381/bbg53/bg46/bg253/bfffbg29/b",
  "g67/bg348/bfffffffffbg12/"]

/-- Packed bitset 22 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask22 : Nat := sunMask% [
  "g120/2fff22efff2a2fff2affffff2fffff6fff222fffb36fff66ffff33bfffbb2fff232fff6abffff23ff",
  "f733fff3b2ffff2bfffbffffff3fffff22fff222f1028ff04284f446cffffff6f6fff4fe46c3f113bcfcfe",
  "f4f89282faf2a0f00280f8028ffb1f90f00682f322b4f44fcg12/2ffff80f8cf8ff446ccf646ccff46cfff",
  "fff6f7fff4fe4ffcfccfd5f5f75cfcdef6f6f764ff4644fd464ffd5f56f666effffffffddfcdfddfdff4d6",
  "46f4ffc6f6e678f8fafdf5fff0f0f2fffffffaf2fff4fff6f0fff3f4f4f6fcfff3f2f6f2f4f0faf4f8fafb",
  "fafff0f0f6f2fff2fffffff9fdfbfff0f6f6fffffff0f2fffa226aff22bff22aag12/6fe6662f22336f6f6",
  "6efababafafafef6666ffa222bfa2f22f22f22f3f3aaf22f3bfbbbbff226f2f7ff22fae226f22afffffff0",
  "f00a8ffffff2f22ffffa02f5f1131ffffff4f8120bfbfaa2f6f220f802f9f80f00f20602fff2bg14/88e97",
  "f4ff42f2e23ff9ff58f8f2cff9f2cffffff2fefff6ffff68f8f755fcf655f9f356faf260faf340f8f249f8",
  "ff40f8ff43fbf3f0f8ff49f9fbdffcf74afcffc2f8ff4af8fa88fa8a8g12/afaaffcfaca88f88b9cfeffcf",
  "fa9a8afafaaff9bb98f8aa89f88f8ef9ae8afbaaaefcffcbffbbbff99f9afcff88f8ca8fff03fff22ffff0",
  "03fffffffffaaffffaf3fff00ffff6f7fff897fffafbffff03fffd57ffff0ffff8affff323fff00g10/447",
  "fff4fffffffff8f892fcfcdec8f8128ffffffefe3ffcfe5e48f8131dfcf64ffffffafaf228f91218fc1209",
  "f81f0afa36aafb32a8f81f0ffffffff8f60afcff08f8d208f80218f8028ff8128ffffffafa2ffcfa020af8",
  "0b5dfdf75cf812fafaf229ff0208ff0609ff1f9cff060afbabe8f80f4fffffffff6f6afcff08f8c24cfcef",
  "c8f98b8g12/afaaffcfafb88f8cb9cfeffccf89f8afaffa8f88b8ffffffdfcdfc8f88f8afbabaffcffc9f9",
  "bb9ff8af8afdff8ffccb88fc022ff412e8f402bffffffef62ffcff8ea8f4033cf4f66ffffffaf6f228f402",
  "a8fc0229fc0f28f40ffaffaaa8f4g11/4063af4ff29f4c22ffffffff666e2f222affffff2f22fffff7777f",
  "66777fefef6fb322ffffff2f2222ffffffbfa2fa2ff262af326a2f22f2bffbbbffffff7f7ff72f2e221f11",
  "319f55393f3139ffffffff7fff7fbfbf1f51b35f5ff55ff1317fff331f11339f9331bfb1f11f1171bf333b",
  "1f11f99f99b9ff91733f5ff1ffffff0f0060ffffff8f0428ffffff2f22ff6fe0a02f26f36fff664f81202f",
  "2f260f08222fc0229f90f00f0062g26/4ff0cf0ca04f3f609f3f791f3f68ffffff2f2fff4faff10f2ff16f",
  "6f646fbf602f2f6f1f2f628fafe89faff09fbff92f3f6b8f2ff49fbfffff2f60ffffff0f2f600f0078af00",
  "680f006affffffafafff4fb0680f00794f4f6cffffff2f2f6a1ff068ffffff9f82f82f226a3f337b7f66ff",
  "dfdfffff0068af4ff82f2f6b0f80208f002f0f0138ffffffafaaff4fa0300f40315f5f75cf81282f2f220f",
  "00204fcf64ffffff2fa2f2af322a0f10f09f99bdff0f703f5ff14f4c66g12/af26abffffff2fa2ffefaaaa",
  "7f22336f7f666ff3222f2f222f2a222fa222ffeef66f6e662f322a6f2ag10/227a2f6ff2afae2f0f0af48f",
  "06280f022fffffff6f66ffffffff4f42314fff644f8f202f2f2f4f46640f822f9f82f00f0660ffffff8f8f",
  "f09f9bb9ff13712f4ff00f0e24af88aaff88aa8f88afffffffefeeffcfa8aa8f89fbefcfeecf89aaafafab",
  "ffffffbffbbbdf88fbcff8faffffee8f88fa9ff9bbff8aeaaffffacf8eaa0f20208f24282f223affffffaf",
  "f2ff4ff02f0f2131ffffff4fa1206f2f2a0f20204fe67f9fe0f00f20642fff2e5f71f19fb9b9ff306f2f6f",
  "f00f2ea0ffffff8f0b2a4f01aaffffff2f33ff4fa1220f01334f4f665f917fffffff0f0f220f85229f81f2",
  "4f45662ff3aa5f55f7ffffffffa9ea3f7ff38f8daag120/0f002faf22faff0028ffffff2ff2ff4fb020aff",
  "8b9ffffffff91312f2fa24f20244fc4649fa0f0ffffffff322a0ff2f1g12/2fcfff2f2e2a0ff0f08ff0fc2",
  "ff0f8ffffff6ff2ffeff8f88ff0f1ffffff4ffff0affffb0ff8f42ff0f0bff2f20ff0f02ff2fa0ff4f1bff",
  "9f9fff4ff6ffff00ffef0ffa9a8ff002g15/afffffb02fff44f5ff4f64ffcf64ffff22ff4020fff228ffd1",
  "f9ff0061ff366afff0f0fff9b9ff0070ff4ffffffc20ff0421ff0028ff002fffffffff22ffffa422ff40f1",
  "ff4f64ff8130ffff22ff4464ff8430ff80f0ff88e8ff322afff0f8ffdffdff2f60ff4fffffffff"]

/-- Packed bitset 23 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask23 : Nat := sunMask% [
  "g120/2fff22afff2a2fff2affffff2fffff6fff222fff336fff667fff33bfffbb2fff232fff22bffff23ff",
  "f733fff3b2ffff2bfffbbfffff3fffff22fff220f0028ff00284f446cffffff6f6fff4fe46c1f1139cfcfe",
  "f4f81282f2f2a0f00280f8028ff91f90f00682f322b4f44fcg12/2ffff80f0cf8ff4464cf446c4ff46cfff",
  "fff6f6fff4fe4ffcfccfd5f5f75cfcdef6f6f664ff4644fc464dfd5f56f6666ffffffffccfcdfddfdff446",
  "46f4ff46f6e678f8fafdf5fff0f0f2fffffff2f2fff4fff2f0fff3f4f4f6f4fff2f2f2f2f0f0f2f0f8f2fb",
  "fafff0f0f6f2fff2fffffff9f9fbfff0f6f6fffffff0f2fff2222aff22bff222ag12/6fe6662f22336f6f6",
  "6efababafafaf6f6666ffa222bfa2f22f22f22f3f2a2f22f3bfbbbbff226f2f6ff22f2e222f222fffffff0",
  "f0028ffffff2f22ffffa02f1f1131ffffff4f8120afafaa2f2f220f802f9f80f00f00602fff2bg14/88e96",
  "f4ff42f2e23ff9ff58f8f2cff8f2cffffff2fafff6ffff60f8f354fcf655f9f352faf260f8f240f8f249f8",
  "ff40f8ff43fbf3f0f8ff49f9fbdff8f64afcffc0f8ff48f8fa88f88a8g12/afaaffcfa8a88f88b9cfcffcf",
  "f89a8afafaaff99b98f88a89f88f88f88e8afbaaacfcffcbfbbbbff99f9afcff88f8ca8fff03fff22ffff0",
  "03fffffffffaaffffaf3fff00ffff6f7fff813fffafbffff03fffd57ffff0ffff88ffff323fff00g10/447",
  "fff4fffffffff8f812fcfcdec8f8128ffffffafa3ffcfe5648f8131cfcf64ffffffafaf228f81218f81209",
  "f81f0afa362afb32a8f81f0ffffffff8f60afcff08f8d208f80218f8028ff8028ffffffafa2ffcfa0208f8",
  "031dfdf75cf812fafaf228ff0208ff0209ff1f18ff060afbaaa8f80f0ffffffffe6f6afcff08f8c20cfccf",
  "c8f88b8g12/afaaffcfafb88f88b9cfcffccf89b8afaffa8f88b8ffffffdfccfc8f88f8afbabaffcffc9f9",
  "9b9ff88f8afcff8ff8cb88f4022ff402a8f402bffffffaf62ffcff8aa8f4033cf4f66ffffffaf6f228f402",
  "28fc0229fc0f28f40ffaffaaa8f4g11/4063af4ff28f4c22ffffffff666e2f222affffff2f22fffff7776f",
  "66776f6f6f6fa322ffffff2f2222ffffffbfa2f22ff2622f322a2f22f2bffbbbffffff7f7ff72f2e221f11",
  "319f11391f1139ffffff7f77ff5fbf3f1f11315f5ff55ff1313fff331f11311f91319f91f11f11713f333b",
  "1f11f19f99b9ff11713f5ff1ffffff0f0020ffffff0f0028ffffff2f22ff4fa0202f22f36fff664f81202f",
  "2f220f00200f80209f80f00f0060g26/4ff00f0c200f2f609f3f790f2f68ffffff2f2fff4faff10f2f714f",
  "6f644faf602f2f6f0f2f608fafe89faff09fbff92f3f6b0f2ff09fbfffff2f60ffffff0f2f600f00688f00",
  "680f0068ffffffafafff4fa0680f00794f4f6cffffff2f2f6a0ff068ffffff9f80f82f226a3f337b6f66ff",
  "dfddffff00682f4ff82f2e6b0f00208f002f0f0028ffffffafaaff4fa0200f00315f5f754f81202f2f220f",
  "00204fcf64ffffff2f22f22f322a0f00f09f99b9ff0f603f5ff14f4c64g12/2f222bffffff2f22ffefaaaa",
  "2f22336f6f666ff3222f2f222f22222fa222ffe6f66f66662f322a2f22g10/22622f6ff22f2e2f0f02f08f",
  "02280f022fffffff6f66ffffffff0f02314fff644f8f202f2f2f4f46640f822f9f82f00f0260ffffff0f0f",
  "f09f9bb9ff13712f4ff00f0e208f88aaff88aa8f88afffffffefeeffcfa8aa8f88fbcfcfeecf89aaafafab",
  "ffffffbffbbb9f88fb8ff8faffffee8f88fa9ff9bbff88eaaffffa8f8caa0f20208f20282f222affffff2f",
  "f2ff4fa02f0f2031ffffff4fa1202f2f220f20204fe46f9fa0f00f20602fff2a1f31f19fb9b9ff206f2f6f",
  "f00f2c20ffffff8f012a0f012affffff2f23ff4fa1220f01334f4f665f913fffffff0f0f220f81229f81f2",
  "4f45662ff32a5f55f7ffffffff89ea3f5ff38f8daag120/0f002faf22faff0028ffffff2ff2ff4fa0208ff",
  "8b9ffffffff91312f2f220f00204fc4649f80f0ffffffff322a0ff0f1g12/2f4fff2f2e220ff0f08ff0f80",
  "ff0f8ffffff2ff2ffcff8f80ff0f1ffffff4ffff0affffb0ff0f00ff0f0bff2f20ff0f02ff2fa0ff0f19ff",
  "9f9fff4ff2ffff00ffcf0ff88a8ff002g15/afffffa02fff4475ff4f64ffcf64ffff22ff0020fff020ff91",
  "f1ff0061ff322afff0f0fff9b9ff0070ff4ffffffc20ff0021ff0028ff002fffffffff22ffffa020ff00f1",
  "ff4f64ff8120ffff22ff4464ff8020ff80f0ff88e8ff322afff0f0ffdffdff0f60ff4fffffffff"]

/-- Packed bitset 24 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask24 : Nat := sunMask% [
  "g137/ag17/bfffff7g11/bfffffbfffff7fffffbfffffag17/ag11/3fffff3fffff2fffaecff47e8g21/7f",
  "fff57fbffffffffcbf8ffeffaff46fbfffffbffffffff4feffffaebffdefcg17/bffdffdfffeeeffefefff",
  "f4feffffffff7ffffff7g29/6f6ffffffffdffdg14/ddfcfffdfffffdf4ff4fffff6ee7ffffafff5fffff0",
  "fafffffffffag29/6fbfff0fffffefefffffffff8fefffffeg11/bg15/0fag124/bag21/33ffffbfbfff15",
  "f1ffffffff91f2ffbfbbff7ff2ffbfefffffffffbfe8ffffebg14/9df9ffffffff3fa3ffffffffcffdffdf",
  "eeg17/7ffcg11/dfffffeff6ffeff6ffefe6ffcffcffcff4ffffffffeffcffffffffdff4ffcffeffcff4ff",
  "ffffffaff8g14/afffffbfbbffafbdffffffffaff8ffafbaffbffbffaffaffeffeffffecffffeeg14/bfff",
  "fffffaffafffffffbg10/bbfffffffffbbffffbfbfff55g10/d9ffffbfbg21/dfffffbfffff9g11/55ffff",
  "5g17/dfefffffabg17/7g20/bfbffffff3ffffe2ffbff8g14/dffcg14/dff2ffdfa8fffffdff8bf8ffc3fa",
  "ffffffffa3g10/86b5ffffffff8bffffffbafff6f2fffff2g11/8fffafeff8ag11/6f6ffcff6ffdff6fffe",
  "fcfffdf9g27/db9g21/cg13/cfffff8fffeg19/9fffffafffcbfffffffffc5eeffffefffffffff67g10/44",
  "f7g14/6ff6ffffffffefe6ffcfffff7fffffffeeffcg11/54ffff5fffff5ff7ffffffff67eg15/23g10/67",
  "g11/3g10/ag11/afffffffefffbbffffeffffffbg10/7fffffffeffffbb9ffd5fdfff3bbg16/bfffd5b3ff",
  "fffffff1f1ffffbbffffffffbff3ffbff9ffdff5ffbbfbfff9f9ffb9bffffff3ffdff3g10/e9ffffffff5f",
  "aag16/b3ff3ff3ffffffffdfffff3fb6g10/eaff9ffdffbg29/7ff2ff1fe0fffffaff3ffbff3ffbfffffff",
  "f7fffffbff3ffaffbffffffffbfffff2fffffaff2ffafeaffbffbffbfffffbfffffbffeffbffffffff2fff",
  "fffffbffbffffffff95e8ff94eaffffffffbffffffdffffb6fbg14/bffbfff4faffffffffdffdffbfeaffb",
  "ffbfffeg10/d5f8ffdffaffbffbfffaaaffffffffbdbaffffffffbbffffbfbbffedb9g20/acffffefeefff",
  "fffffaffaffbaeefffafaffb9bfffbff8fffffbffeeeeg14/26abffffffffb3ffffffbbff26b7fffffffff",
  "3f2ff6fbfff2ef2ffefeaffeffeff6fe6ffbfeag14/37fbffefffffag11/67ecff67efffffffff67g10/67",
  "fdffffffffeffcg14/efefffeffcff6fecg11/effffffff77fdff7fffff6fecfffaaefff9eaffa9affffff",
  "fffefffffb9bbfffdg10/8bfaffafbbg17/bfffffag16/bfff9ffbffffffff8faafffbb9ff7df9g15/bfff",
  "ff9bfff3db9fffffffffdfdff3fbbff3ffbg11/dff3ffdfffffffffdfdffffffffbdffff7ffbff7ffdffff",
  "ffffabfaff23fag14/b3bbff27b3ffffffffb3g10/6ff2ffeff6ffaffbffeffefffbfeg14/bffbff7ff3ff",
  "afbag123/effffebfbffcbaafffffffffbfffffbbbfffeb9g14/effaffeffeffefeefffff8fffffffffbfb",
  "fffaf9g14/cfffffeebag124/bag20/ag23/effffffffag10/effffffbff7fefffbeeffffafefffbbffff6",
  "faff6fffffffbbfffebfff23eg16/3ffffb5b3ff4ff1ffffffff9ff1ffffb2ff44f6ffaffaff8fffff8fe8",
  "fffeeeg14/7ff1ff4fffffffff"]

/-- Packed bitset 25 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask25 : Nat := sunMask% [
  "g137/bg17/bfffff7g11/bg11/7fffffbfffffag29/bg11/affffeeff7feag26/7ffbffffffffeffefffff",
  "fffeffbg16/eg12/eg17/bfffffffffeeg28/7g29/6f6g11/dg15/dfdfffdfffffffeg11/7ffffafff5fff",
  "ff4fefffffffffag35/8fffffefefffffffffefefffffeg11/bg15/2fbg147/7g11/5ff5ffffffffdg32/d",
  "g32/7ff7g128/aff8g14/efffffbfbbffafbfffffffffaff8ffffffffbffbffffffffeffffffffeg20/bg1",
  "9/bg10/bbfffffffffbbg22/ddg28/dg11/9g17/7g17/dfffffffag18/7g29/7ffffe6ffbffeg35/6ffdff",
  "efffffdff8ff8ffcffaffffffffag11/cff5ffffffff8g14/6fffff2g11/cfffffeff8g14/effeff6fffff",
  "6fffefcg34/b9g21/cg13/dg29/bfffffaffffbg129/6feg15/33g10/6g43/efffffffffeg17/7g134/9ff",
  "ffffff5feag23/3ffffffffdg19/eaff9ffdffbg29/7ff2ff1ff0fffffaff3ffbg14/7fffffbfffffaffbf",
  "fffffffbg14/2ffafeaffbffbffbg11/bffeffbffffffffaffffffffbg18/dg17/dg220/a6abfffffffffb",
  "ffffffbbffafb7g20/aef2ffefeaffffffffefe6ffffeeg20/efffffag11/6fecfff7efffffffff67g10/6",
  "ffdffffffffeffcg16/efffeffcff7g14/eg14/7fffff6ffcfffeaeffffeaffafag15/b9bbg14/8bfag23/",
  "bfffffag16/bg15/9fbbffffb9ff7ffbg21/dbfff3fb9g20/bffbg14/bffdfffffffffdfdffffffffbffff",
  "f7ffbff7g11/afffff27g16/bfbfff2fbfffffffffb7g16/efffffafffffeg37/bg124/eg10/cbaeffffff",
  "fffbfffffbbbffffb9g20/effeffefeffffff8g17/9g14/efffffefbag124/bag20/ag43/effffffbffffe",
  "fffffeg11/bffffeffffeg12/ebfffffeg16/bffffffb3fffff3g11/bfffffffffef7fffffbg10/ebg23/b",
  "g12/"]

/-- Packed bitset 26 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask26 : Nat := sunMask% [
  "g248/67feg21/7ffff77g10/cbf8g26/cg32/bg23/eg77/dg23/7ffffffff5fffff3g47/9g17/bg35/3g14",
  "9/7g11/75g10/d5g31/dg20/ddfdffffffff7ff7g50/dg11/efffffeg11/cffcg11/cg11/5ffcffeffcff6",
  "g11/8g23/bg17/8g29/eg68/bfffff7g41/dg23/5fffff5g17/dffffffffbg53/6ffbg35/dff2fffffefff",
  "fffff8bf8fffbfbffffffffag11/bg11/8bg19/eg11/8fffffffffeg11/efeffcffeffdffefffffefffffb",
  "g71/eg29/ag14/c5feg14/67g10/75g52/dg11/5dffff5fffff5ff7ffffffff6g17/7g11/7g71/7g18/5fd",
  "fffbg23/5g43/dfffffffffbf9ffbbfffffff7fffff3g11/bg11/ag17/bff7g11/dg20/bffdg35/7ff2ff7",
  "ff2g134/dg59/dfffffbg29/dfffffbg137/befbg17/bffbg35/efffffeffefffffeg14/b7fbffeg18/7fc",
  "g26/77g10/effdg20/efffffeffeg11/effffffff77fdff7fffff6ffefffffefff9fafffdg16/bbfbg14/8",
  "bfag50/9ffbg21/df9g21/bffff3dg11/dfdg41/dffffffffbfffff7ffbff7g11/efffff3g17/bfffff3g1",
  "1/bg17/efffffafffffeg35/ag131/ebfbffdbfafffffffffbfffffbfbg26/efffffeffeg21/ag16/cffff",
  "feffag125/ag20/ag23/eg36/efffffefefffffffffeg22/abg17/3ffffb7f3ff7g11/9ff1ffffffffcfff",
  "fffffbg32/7fffff5fffffffff"]

/-- Packed bitset 27 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask27 : Nat := sunMask% [
  "g245/efffffag26/7g11/effafffffaffeffbg47/bg11/eg11/eg47/6g11/dg17/dg11/4g11/7ffffffff5",
  "fffff1g11/eg35/cfffffeg11/cg35/2g182/bg23/8g35/3ffffffffcffffffffeg20/eg11/dfffffeffef",
  "feffeffeg11/cffeg11/cffffffffdffcffeffeffcffcffffffffeff8g14/effffffffbffeg11/effaffff",
  "fbffffffffefffffeffffffffeg62/bfffffbg17/dg29/dg11/9g11/7fffff5g17/dffffffffbg47/3ffff",
  "f3ffbff9g32/dff6ffdffafffffdffcffcffdffeffffffffag23/8ffffffffafffffeg17/cffffffffdg14",
  "/effcffffffffefffffdfffff9g51/eg13/dfffffefffeg19/9fffffag14/c5feg14/e7g10/65g16/7ff7f",
  "fffffffefffffcg14/effcg11/74ffff5fffff5ff7ffffffff67g16/6g11/6g12/7g22/ag17/eg17/7g12/",
  "bfbffd5fdfff3g23/5g19/bg17/9ffdff5fffffffff9f9ffbffffffff3ffdff3g11/bg44/dfffff7g14/bf",
  "fdg35/7ff2fffffafffffaffffffffbg17/bffbffbg11/bfffffeffffffffaffag11/bg11/bffeg20/bg11",
  "/ddf8ff9cg17/dfffffeg19/bfffcfeffffffffdffdffbffag20/ddfdffdffaffbffbg134/b6fbffffffff",
  "b3fffffffbffag23/aef2ffeffbffefffffeff6fffffeg14/b7fbffefffffag11/67fcg26/67g10/eg17/e",
  "fffffeffdff7ffdg11/effffffff77fdffffffff7ffcfffffefff9faffbg18/9fbg14/8bfaffeffbg17/bf",
  "ffffag20/9ffbg17/dfffdf9g21/9ffff3dg19/bfffffbg14/3ffdfffffffffdfdffffffffbfffff7ffbff",
  "7g11/effbff3ffeg14/bffbff2g11/bg17/eff7ffaffbffeffeg26/7fffffaffag128/ebfbffdbfeffffff",
  "fffbfffffbfbfffeg16/effbffeffeffeg26/9g14/cfffffeffag125/ag20/ag23/effffffffbg17/bffff",
  "fffffefffffbg11/effffeg17/ebg17/3ffffb5f3ff6g11/9ffbfffff3ffcff7fffffbffffffffaffbg20/",
  "7g15/"]

/-- Packed bitset 28 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask28 : Nat := sunMask% [
  "g137/eg47/7g62/6ffcg26/5g11/effcg26/4g47/eg56/6g29/cg14/6fffff7g11/7fffff7g47/dg53/5g1",
  "49/7g11/5g12/5g13/6g38/ddg10/7g11/effdffdg23/dg26/6ffeff6ffdfffffcffcffffffffeffcfffff",
  "fffdff5ffeffeffdg14/cg41/cg29/cg74/dg12/dg28/dg23/d5g49/7g29/7fffff6g41/6ffdg11/effcff",
  "cffeffffffffeg11/dffdg23/6fffff6g11/cfffffeffeg14/6ffeff6ffdg131/effeg14/67g76/5dffff7",
  "fffff5g11/6g17/7g11/7g71/7g143/5ffeg56/dg38/6ff5g68/effeffeg23/eg11/eg26/ddg17/dg71/7g",
  "17/eg37/dg38/effefffefefffffefffdfffffffcfffffffffeg16/66g22/7g12/7f6g11/6ffeffeffffff",
  "ff6ff6fffffeg20/eg17/6ffcff67g22/7g11/effcg26/7g14/effffffff77fdff7fffff7g156/dffff7ff",
  "dfffffffffdfdg29/dg11/dfffffffffdffff7fffff7g17/7g23/7g209/efffffcffeg23/dg23/effeffeg",
  "38/effffffeg148/eg23/eg36/efffffffefffffffffefeg39/7fffff5f7fffffdg11/5g11/eg17/cfffff",
  "eg17/5g12/"]

/-- Packed bitset 29 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask29 : Nat := sunMask% [
  "g240/eg11/efdffeg21/7ffffffffefdff8ffeffag20/cffffffffbg23/8ffdff9fffffeffeffffffffcg2",
  "9/dffcg20/effdfffffeg32/cfffff7g134/bg27/efffffffbfffffeg11/aeffffaeffefeeffffbfffefee",
  "ffffbfffffffff6fffffffag17/dffcg20/ddg10/dffffffffeg21/cg22/dcfdffdffcg20/bg32/dfffff7",
  "ffeff6ffafffffag11/8ffeffbffffffffeff9ffffffff5ffcffcff8ff4g35/bg11/dfffff9g26/dg29/df",
  "ffffdff9ffffffffefffffbg17/bfffff9g41/cg23/dfffffcg17/dffffffffag29/6g11/ag11/effbg11/",
  "bffbg14/bffaffdff3ffffffeffffbg11/9g20/9dfffffffdef8dfffffffbffffffeffcffffffffeffcfbf",
  "fbfffeg14/effefcffdffcffdg11/eg23/bffbfffeffffeg11/ag20/bffag14/bfffffbfffeg10/affffff",
  "ffc5feg14/e7g11/5g16/eg11/ecfeffd5g28/ddf7ffdfffffcff6g48/efb7ffffffffeg14/7ffefffffff",
  "beffffbg36/5ff7ffffdg14/bffffff5fffffff7fffdfdfffff3ffbfffffbffffff7fffffdfbffbffbffff",
  "fbffffffffbffffffff1ffffffeffffag29/bffffffeffffeefcdffffffffefcffffffffbffddffefdcg28",
  "/cff8fffff9g248/ddff7fbg11/bfff7fffffffddg11/7g10/dg17/bfffffbg11/9dffff9fff7fffffffdg",
  "15/efbffbffffffffaffffffffbffbfffeffff6efffffffeg17/eeffefeeffffbefag14/b7fbefeffag18/",
  "ef9g23/dfffffffffef8ff8ffeg11/afffff8fffef8fffffffffefaffaff9fffffdffdefcff8ffaffcffff",
  "fffffdfeg14/efffffbg17/adfafffffbg15/dg13/eefaefag17/bffffff6ffffefffdfeg18/7ffffffffd",
  "ffffffffeffdfcfffffaefffffeffeg25/bfffffffffdff7ffff3fffff6ffffffffefff7fbffeffffffffb",
  "fffffbffbg11/77fbg11/afffffaffbffafffffeffeg20/bfff7g131/6fffffffe7feffdffefffffffff7f",
  "f7ffffffffdg16/efffffefffffeffefff4g17/eg14/6fcfffffeffefffffffffdfefffffbfffffffff7ff",
  "fffffbfff7ffffffffeffff9fffffbefffffeffffag11/b7ffffeeffffbfffffffff7ffeffff8fffff8fff",
  "ffffff7g29/7g35/7fffffefbfffefffffefafffffffffefeg11/effffffffeffeg14/bfffffbff3g14/b7",
  "f3fffff3ffeffffffefafffeg10/bffefffefaffffffffbg15/"]

/-- Packed bitset 30 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask30 : Nat := sunMask% [
  "g254/dffeg21/7g10/dff8g26/dg32/affdg11/effffffffcg29/dg26/dfffffeg32/efffff7g279/dg10/",
  "dg53/ddfdg59/dfffff7ffffffffefffffeg11/effeg11/eg11/5ffeffeffcff6g35/bg11/dfffff9g98/b",
  "g47/cg23/dfffffcg26/ag29/eg23/effbg35/dg26/dg20/bffffffffdff9g32/bg21/effffcfffffcg14/",
  "eg35/eg35/eg35/affffffffe5feg14/e7g11/5g65/dffffdfffffdff7g50/bg78/5g22/bffffff5g11/df",
  "dffffffffbg32/bffffffffbffffffff3g11/ag29/bg11/effcg11/cffffffffbffdfffffdg29/effaffff",
  "fbg249/dffffbg11/bg12/dg11/7g10/dg17/bg17/bdffff9g29/bffbg17/bffbffffffffeg26/efffffef",
  "fffffefeg14/bffbffeffag56/effdg20/efffffeg11/effeg11/dffffffffeffeg125/efffdfeg39/dfcg",
  "41/bfffffffffdfffffffbfffffeffffffffefffffbg17/bg17/bg11/efffffafffffbfffffeg167/effef",
  "fdffeg21/dg22/efffffeffeg21/eg16/cfffffeg132/7g29/7g53/efbfffffffffeg22/effeg20/bff3g1",
  "4/bffbffffffffeffffffffag17/efffefeffffffffbg15/"]

/-- Packed bitset 31 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask31 : Nat := sunMask% [
  "g240/eg11/effffeg30/eg64/afffffdg17/cg29/dg23/eg41/efffff7g257/cg41/eg45/eg67/7fffff6g",
  "35/eg11/5fffffefffff5g35/bg11/dg71/9g137/ag29/6g11/ag11/eg35/ag51/dg11/dg17/dg35/eg56/",
  "eg16/bg48/eg20/5g17/7g11/5g65/df7g11/7g48/eg11/eg17/eg50/5fffffffdg21/5fffffff7g11/3g1",
  "5/7g19/bg17/3ffffffeffffag29/bffffffefffffeffdffffffffeg10/bfffdffeg34/ag258/7g17/7fff",
  "fffffdg11/7g47/dffffffff7g23/effffbg17/bffffffeffff6g27/eg11/eg19/bfffffag18/eg35/eg29",
  "/eg11/eg17/effffafffffdg51/dfbfffffbg53/bffffff6ffffefffdg20/7g17/effdfefffffaefffffef",
  "feg35/dff7ffffbfffff7g12/7g95/7g140/7fffffffefffffffff7g47/5g17/eg35/dfffffffbg17/bg12",
  "/effff9fffffbefffffeffffag36/effffafffff9fffffffff7g29/7g35/7g17/efbfffffffffeg49/3g15",
  "/7g17/efffffeg17/efeg24/"]

/-- Packed bitset 32 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask32 : Nat := sunMask% [
  "g254/dffeg21/7g73/affdffdfffffeg11/cg29/dg26/dfffffeg32/efffff7g188/bfffffbg23/bg17/bg",
  "42/dg19/eg50/dffeg20/bg32/dfffff7ffeffeffefffffag11/affeg11/eg11/5ffeffeff8ff4g35/bg11",
  "/dfffffdg26/dg29/dfffffdff9g32/bg47/dg23/dfffffdg26/ag29/eg11/ag11/effbg32/bffdg47/bdg",
  "11/dg17/dg40/efffffeg14/eg35/eg11/ag23/eg35/afffffffff5g17/7g11/5g29/dffffd7g29/dffffd",
  "fffffdff7g75/7g16/bg36/5g22/bffffff5g19/3ffbfffffbffffff7fffffffbg11/bg17/3g11/eg56/cg",
  "11/dfffffdg29/effeg380/bffbffffffffaffffffffbffbffffffffeg32/effffffffeg15/7fbffeffag7",
  "4/efffff8fffff8g11/afffffbfffffdffdffeffeffaffcg11/eg14/eg24/dfafffffbg32/ag20/bg11/ef",
  "ffdg41/dfcfffffag53/3fffff6g14/bffeg14/bffbg26/afffffaffbffag174/7ffffdffefffffffff7g2",
  "8/efffffefffffeffefff5g34/cfffffeg12/dfffffffbfffffffff7fffffffbfff7g13/9fffffbg11/ag1",
  "1/bg21/7fffffffafffff8fffffffff7g29/7g35/7fffffffbg11/ag11/eg11/eg11/eg20/bff3g15/7fbf",
  "ffff3ffeg32/eg24/"]

/-- Packed bitset 33 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask33 : Nat := sunMask% [
  "g257/eg35/eg59/cg23/cg29/dg65/cfffff7g345/dfdg65/7g41/eg11/5fffffcfffff7g47/dg209/eg29",
  "/6g23/eg35/efffff7g23/dg21/dfffffffdg57/efffffffdg135/5g17/7g11/5g65/dg13/7g60/eg68/5f",
  "f7ffffdg21/5fffffff7g65/5ffffffeffffeg36/effffeeg11/eg52/cg258/7g17/7ffffffffdg11/7g47",
  "/dffffffff7g23/eg29/effff6g39/eg20/eg23/eg35/effffeg36/effffeg144/6ffffefffdg20/7g17/e",
  "ffffeffffffefffffeg38/dff7g10/7g257/eg53/eg21/eg155/7g29/7g115/7g35/eg21/efeg24/"]

/-- Packed bitset 34 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask34 : Nat := sunMask% [
  "g243/df9ffffffff5ffeg20/37g10/9df9fffffaff9g17/0g32/aff9ffdfffffeg11/cg14/eg14/dffcg20",
  "/6ffdff5g14/dffdffffffff6ff6fffffeff6ff7g14/1g11/6g35/8fffff8fffffafffff0g35/2g17/3g32",
  "/effbffbg14/bff2ffbffaff3ff2ff7fffffbff3ffffffff3ffffffffaffbff2g26/bfffffbffffffdg10/",
  "9dfffffffaffffffffdg11/bff8g26/dffeffbffbg14/bffeg29/dff9ff5ffeffeffefffff8ffffffff6ff",
  "aff6g11/cfffffdffdff5ffeffeff8ff4g11/cg14/afffffbffafffdfffffffdffaff8g14/afffffafffff",
  "fffeffffffffeffcg14/efffffaff8g26/bfffffbg47/dg23/5fffff5g20/cffbff8ffffffffeg11/bffff",
  "ffffcffffffffeffag11/0ff8ff0ffaffag26/cfffffaff2fffff9fffffdfffffdffffffffafffffbffbff",
  "bffffffffdff8ffffffffbg11/dfffff9fffff9ffffffffdffdg14/cfffffcffffffffdfffffcg35/cg29/",
  "cfffffcg17/9fffff9fffffafffff8fffffffff5feg14/e7g10/75g16/6ffeffffffffcffeffcg14/effcg",
  "11/6dffff4fffff4ff6fffffffff7g16/6g11/7g11/b7g22/ag11/7fffffeg17/7fffffbffffffdfbfff5f",
  "dg27/5fffffffdg11/3ffffffffbff9fffff1ffbff1g11/9ffbffbfffff3fffff3g11/ag11/bg14/effaff",
  "7g11/cfffff6fffffcfffffeffaffdff2ffcffag26/6ff2ff5ff2g123/dfdfffdfcg20/bffag11/cffffff",
  "ffeffafffdg10/cffdffaffag26/cffaffbffbg134/bffbffffffffa7fffffffaffbffffffffeffffffffe",
  "g14/bffefffffeff6fffffeg14/a7faffeffaffag12/7fdg27/7fffffffcff8fffff7g11/afffff8ff8ff0",
  "ff8ffffffff8ffeffbff9ff57fdff7fffff0ffcfffdfafffdfeg14/effffffffag11/eff8dfaffeffbg14/",
  "8ffbfffffaffffffff8dfaffffffff9ffafffffbfffffffffdfcfff5g28/7dg10/edfcfffffag23/4fffff",
  "efff5f5ffffffffbfffff7ff3ff2ff0g14/3ffeg14/bffbff3g11/bg17/aff2ffaff2ffeffeg11/7g14/7f",
  "ffffaffag123/dfffff7ffffdffefffffffff7fffffff6fffdg10/d5f7ffefffffe7ffffcff6g21/7f7g14",
  "/cfffffeffefffffffff5fdfffffdfffffffff7fffffffefff7g13/4fffffffffdfffffff6fffff6fffff7",
  "fffffefff5f5fffdfdfff7fffffffefffffcfffff8fff5g16/ag20/cffeffdfffffeg17/9ff6ffdff7ffff",
  "ff5fbfffdf9ffeg14/8fffdfffffdfeg15/7ffffaff2ff75g10/9df2fffff3ffcffffffffafffff2ff8ffa",
  "g20/2fffff5fffffffff"]

/-- Packed bitset 35 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask35 : Nat := sunMask% [
  "g245/bg11/eg20/3g14/bfffffaffbg17/2g32/bffbffffffffeg11/eg59/5g17/dg23/7g14/9g11/6g35/",
  "cfffffefffffafffffcg35/2g56/bg14/bffbffbffbff3ff2ffffffffbff3ffffffff3g11/bff2g39/dg11",
  "/dfffffffbg23/8g29/efffffbg56/effeffefffffag11/affeg11/cffffffffdff7ffeffeff8ff4g11/cg",
  "14/afffffbffeg17/ag14/afffffeffffffffeg35/8g26/bfffffbg47/dg23/7fffff5g26/bffffffffeg1",
  "1/bg17/eg14/bff8ff9ffag29/cfffffaffag26/afffffbg59/dg17/cfffffeffffffffdfffffcg65/dfff",
  "ffeg23/bfffffeg15/5g16/e7g10/75g16/6ffeffffffffefffffcg14/effcg11/6dffff4fffff4ff6ffff",
  "fffff7g16/6g11/7g12/7g22/bg17/eg17/7fffffbffffffdfbfff5fdg27/5g19/3ffffffffbffbfffff1f",
  "fbff1g11/9ffbffffffff3fffff3g11/bg26/effeff7g17/6g14/bfffff7ffeffag26/6ff2fffffag131/e",
  "g20/bffeg23/bg14/efffffaffag26/effaffbffbg134/bg11/b7fffffffeffbg32/bffeg14/eg14/b7fbf",
  "feffaffag12/7fdg27/7g28/efffffeffdff6ffcg11/effffffff77g10/7ffffffdfefffffeg14/effffff",
  "ffeg23/bg17/bfffffaffffffffadfaffffffff9ffbfffffbfffffffffdfdfffdg28/7dg11/dfffffffbg2",
  "3/dfffffffffdfdffffffffbfffff7ffbff3ff9g14/bffeg20/3g29/affbffaff3ffeffeg26/7fffffaffa",
  "g123/dfffff7ffffdffefffffffff7g11/dg13/7ffefffffefffffeg41/cfffffeffefffffffff5g17/7g1",
  "1/7g53/dg31/ag20/ag32/eg17/bff6g38/bg27/7ffffaff6ff7dg13/3fffff3ffcffffffffbfffff3ffaf",
  "fag20/6g15/"]

/-- Packed bitset 36 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask36 : Nat := sunMask% [
  "g254/5ffeg20/77g40/7g32/affdffdfffffeg11/cg29/dg26/dg17/dffdg17/eff6ff7g188/bfffffbg17",
  "/bg11/7g11/bg42/dg11/dfffffffeg23/cg26/dffeg20/bffeg29/dfffff7ffeffeffefffffag11/aff6g",
  "11/cffffffffdff7ffeffeff8ff4g11/eg35/dfffffcg29/eg35/8g32/bg47/dg23/5fffffdg26/affffff",
  "ffeg20/cffffffffeffag14/afffffag29/cg35/ag11/bg71/efffffcg14/eg35/cg35/eg23/bg11/8ffff",
  "fffff5feg14/e7g10/75g16/6g11/efffffcg14/effcg11/7dffffdfffffcff6fffffffff7g28/7g47/7g2",
  "3/7g18/5g29/5g19/3ffffffffbffbffffffffbff1g11/9ffbg14/3g11/ag50/efffffcffffffffbffffff",
  "ffdg29/effafffffbg374/bffbffffffffa7g10/bffffffffeg26/efffffeff7fffffeg15/7fbffeffag53",
  "/dg20/afffff8fffff8ff8ffffffff8fffffbfffffdg11/8ffffffffefffffeg14/eg32/bg14/ag17/adfa",
  "g17/bg11/efffdg29/dg11/dfcfffffag33/df5g17/3fffff6g14/3ffeg20/3g29/affbffafffffeffeg11",
  "/7g14/7fffffaffag129/7ffffdffefffffffff7g28/efffffefffffeg24/7f7g14/cfffffeg12/dg17/7g",
  "11/7g13/dfffffffffdg19/7fffffffffdf5fffffffff7fffffffefffffcfffffefff7g37/eg47/bg23/ag",
  "11/eg20/bff7g17/3fffff3ffeg57/"]

/-- Packed bitset 37 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask37 : Nat := sunMask% [
  "g245/bffffffffdg23/bg23/9g17/2g32/aff9ffdfffffeg11/eg59/7g17/dg23/7g26/eg35/efffffafff",
  "ffafffffeg35/2g56/bg14/bffbffbffbff3ff2ff7fffffbff7ffffffff3g11/bffag39/dg11/dfffffffa",
  "g23/8g29/efffffbg53/7ffeffeffefffffag11/affeg11/cfffffdffdff7ffeffeff8ff4g11/eg14/efff",
  "fffffeg17/eg20/effffffffeg26/efffffaff8g32/bg47/dg23/7fffff5g20/effbffaffffffffeg29/ef",
  "fbg11/9ffaffbffag29/cfffffaff2g26/afffffbg59/dg17/cfffffeg14/eg71/eg17/dfffffbg21/5g16",
  "/e7g11/5g16/6ffeffffffffcfffffcg14/effcg11/6dffff4fffff4ff6g74/bg11/7g23/7fffffbg12/5g",
  "29/5g19/3ffffffffbff9fffff3ffbff1g11/9ffbg14/3g11/bg26/effeg20/6g11/effbfffff3ffcffag2",
  "6/6ff2fffffag131/eg20/bffeg20/effag14/efffffaffag26/effaffbffbg134/bg11/a7fffffffeffbg",
  "35/eg14/eg14/a7faffeffaffag71/afffffcfffff8ff8ffffffff9fffffbfffffdg11/9ffffffffafffff",
  "eg14/effffffffeg38/8ffbfffffaffffffffadfaffffffff9ffffffffbg15/dg29/dg11/dfffffffbg23/",
  "5fffffffffdf5ffffffffbfffff7ff3ff3ff1g14/bffeg20/bg29/affbffaffbffeffeg32/affag129/7ff",
  "ffdffefffffffff7g25/7ffefffffefffffcg26/7g14/cfffffeffefffffffffdg17/7g11/7g53/dg11/7g",
  "19/efff5g16/ag32/eg20/6fffff7ffffffffbfffdfdffeg14/8g32/bff7g17/3fffff3g11/bfffffbg42/"]

/-- Packed bitset 38 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask38 : Nat := sunMask% [
  "g254/5ffeg20/77g10/dff9fffffag20/dg32/bffdffffffffeg11/eg29/dg47/dg11/6fffffefffff7g14",
  "/3g47/9g11/bfffff9g35/3g162/dg10/ddg85/eg29/dffdfffffeffeffefffffeg11/effeg11/cfffffff",
  "fdff5ffeffeffcff6g11/eg23/bg11/dfffff8g29/eg68/bg47/dg23/5fffff5g26/ag29/cg11/ag11/eff",
  "bg35/dffffffff6g26/ag11/bffffffffdff8ffffffffbg23/bg11/dg14/cfffffcg14/eg35/cg35/eg23/",
  "9g21/5feg14/e7g11/5g16/6ffeffffffffeffeffcg17/dg11/7dffffdfffff5ff7fffffffff7g28/7g11/",
  "bg23/bg35/7g18/5g29/5g19/3ffffffffbffbg11/bg11/9ffbg14/3g11/bg11/bg17/bff7g11/cfffff7g",
  "14/bffdfffffeg29/6ff2ff7ff3g179/bg20/bffbg32/bffbg134/bffbffffffffbffffffffbffbfffffff",
  "feffffffffeg17/efffffeffffffffeg14/b7fbffeffag53/cffeg17/efffffefffffeffeffffffffeg14/",
  "dffffffffeffefffffefffdfeg14/eg20/eff8ffafffffbg32/8dfaffffffff9ffbfffffbg15/dg28/7dg1",
  "1/dfdfffffbg33/dfdffffffffbfffff7ffbff3g17/3ffeg14/bffbff3g11/bg17/affaffafffffeffeg26",
  "/7fffffaffag129/7ffffdffefffffffff7g11/dg16/efffffefffffeffeg38/cfffffeffefffffffffdg1",
  "7/7g11/7g13/dg17/eg17/efffdfdg17/efffffefffffag20/ag20/effeg68/ag11/eg15/7ffffbff3ff7g",
  "11/9ff3fffff3ffcffffffffag32/3g15/"]

/-- Packed bitset 39 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask39 : Nat := sunMask% [
  "g132/7ffffeg47/7g47/6fffff7ffffffff6ffcg14/7g11/5g11/effeg11/dg20/7g26/cfffffeffffffff",
  "eefffffcfeg15/5fffffdg25/4g29/cffddg10/cffdff6ff7ffffffff7fffff7g47/dg35/dfffff7g11/5g",
  "123/6g23/ef7ffffff5ffff5dg25/6g38/ddfdffffffff7ff7ffffffffeffdffdfffffffffeg13/dffffff",
  "fff7ffff7g11/5efeffeffcfffffffff7fffffffeffcffdffffffff5efcffcffcffeefffffeffffcg12/eg",
  "28/effffffffdffdeffffeg36/efdffcffdg17/eeg10/eg11/d5g47/eg16/dcffffcfffffffffefffffeff",
  "dffeffffeffffffeff7fffff5f7g26/dff7effff6g35/effdff6g14/ecfcffcdg10/eg11/d5g25/4fffff6",
  "g21/eg11/ef6ffcff4ffdcf6g120/efffffffe5feg12/ef67g10/75g22/dffeg38/5dffff5ff7ff5ff7fff",
  "fffff6ffeef6ffeg17/7ff7g26/7g20/7g23/7ff7fffff6ffffffff75fd7g17/7fffffff55g22/dff7g20/",
  "7ffffffffdffffffffdff7ff5ff5g18/effffeffffffefe7fffffdffff77ffffffffeffffeg11/efffff7f",
  "fdg35/eff4ff6df6g134/dg18/dffffddg58/dg11/dfffffffff7g11/7f7g15/7fffffffddg22/dg23/7g1",
  "1/ddffffdfff7fffffff7g15/ef6effffffffeg13/7fffffffff7ffff7g11/66feffeffeg11/7eg16/7fff",
  "efeg15/ef67ff6f6g23/77ffffffffefeffeg12/7g23/efeffcffffffff7ffdffffffff6ffeg120/6g23/e",
  "fffff7ffdffff7fffffffffefeffeg11/c6feg15/7g10/dfffdfffffcff6f6ffeff6efeffffffefefffef7",
  "g23/7g27/efeg47/eg131/eeffffcefeg47/cffeffeg21/eg16/cfffffeefeg129/6g16/eg11/77g10/eff",
  "eg17/eg15/efffffefefffffffffefefffffffffeg10/e7feg14/67fffff5f7ff5g11/eff7ffffffffdffe",
  "fffff7ffcg11/7ffffffffdffdfffff7ffcffdfffffffff"]

/-- Packed bitset 40 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask40 : Nat := sunMask% [
  "g137/eg95/7g17/cg41/eg11/dg69/dg49/4g29/cfffdg293/5g31/6g39/dg79/7g29/dg11/7fffffeg17/",
  "cg41/eg11/dg159/dg31/eg17/7g29/7fffff6g35/efffff6g17/eg53/4fffff6g35/6fffff6g137/eg15/",
  "7g77/dg271/eg35/eg59/6g159/dg221/eg49/6g107/eg41/eg177/dg31/dg29/dfffffffffdg269/efeg4",
  "7/cfffffeg21/eg23/eg251/7feg15/7fffff5g31/efffff7g23/dg11/eg12/"]

/-- Packed bitset 41 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask41 : Nat := sunMask% [
  "g293/eg11/dg47/cg23/eg95/dg311/eg39/dg67/7g30/7g22/5effffcg231/cg31/eg53/6g35/efffff7g",
  "71/cg41/efffffcfffdg131/5feg15/7g11/5g65/dg143/5g29/5g67/7fffff5g18/effffeg30/effffeg1",
  "1/eg47/cg165/dg92/7g17/7ffffffffdg59/dffffffff7g23/eg95/eg23/eg35/effffeg36/effffeg144",
  "/7g29/7g22/eg11/eg33/dfffffdff7ffffffffeg335/eg155/7g29/7g89/7feg15/7fffffff7g29/effff",
  "f7g35/eg12/"]

/-- Packed bitset 42 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask42 : Nat := sunMask% [
  "g248/effeg38/effeg74/effffffffeg47/eg53/7g62/dg53/dg161/ddg64/ddg82/eg26/eg11/5ffcffef",
  "fcffeg11/eg41/eg104/dg65/dfffffdg26/eg53/6g38/dff7g14/eg17/eg11/dg54/eg11/effffcfffffd",
  "g131/e5feg14/e7g11/5g64/ddffffdfffffdff7ffffffffeg120/5g29/5g67/7fffff7g23/eg56/dg38/e",
  "fffffeg134/dg95/dg48/dg59/dg94/eg35/eg59/effeg38/effeg11/dffffffffeffeg219/dfffffdg22/",
  "eg59/eg179/efffffdffeg47/effeffeg21/eg16/cfffffeefeg146/eg12/7g10/eg36/efffffeg11/eg22",
  "/e7feg15/7fffffff7ffdg23/dffeg44/dfffffffff"]

/-- Packed bitset 43 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask43 : Nat := sunMask% [
  "g251/dg41/eg11/dg47/cg101/efffdg13/dg246/6g23/eg40/6g39/dg38/eg23/7g16/5g41/7effffcg17",
  "/dg53/dg159/eg31/efffffffff7fffffff7g29/7fffff6g35/eg77/4fffff7g35/6fffff4g126/eg23/ef",
  "f7g77/dfffffff7g71/7g186/effffeg30/effffeg59/cg378/eg52/6g42/eg23/eg35/effffeg36/effff",
  "eg144/7g29/7g35/7g32/dfffffdg371/eg251/7g17/7g37/efffff7g35/eg12/"]

/-- Packed bitset 44 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask44 : Nat := sunMask% [
  "f8fffff8cfeff98f8ff99f9ff88f8ff8af8ffbaf8ffffffff8cf8ff8af9fffcfcffeefefff8ffff88f8ffe",
  "ffefffcffffcefcff88ffffe8ffffccfdg122/afafaf262e2f323aaf33ffbfa2fa2fffffff222aafffffff",
  "f6ee6f22aa2ff26aafaafaafa2ff3f223a2feeeefff66f6faaaaefb3ff3f622f2fb2ab6fffafafff0f0fff",
  "fcaffffd9fff0cffff0c0fff8f8fffffffff0cffff5d7fff6d2ffffeafffff1g15/1d1fff8ccfff0f0fff0",
  "fffffaf2f8f8f8f544c4fff08afffffff9f8a8f020a0g13/88f89f0f082f10482feafaefd1ff1f8cb88fff",
  "fffff62b2f8ef8ffffffff600f2f00098f8fffbf25fd2f99ffff55f93ff5ff6ff3f86f23f82fffffff01fc",
  "af01f82f55fc6f99f8afa3ff3f81ff2f67fe6ff1fd3fcffcef01ff2f61ff2f01ff2fafff8f0ffcff1ff9ff",
  "1ff91f2ffa2f0ff80f7fff5fffffff1ffa0f1ffa2f3ffcff8ff89f9ffffffff80f6ffe7ffff90f8ff8ffff",
  "ffffefffaf0ff90fffffff8c8c8f9999bf99f99ff988affa8a8fae88ffffffffb9999ff888afbeeaafaffa",
  "af88ffdf88b8afeeeeefff898f8afccfac8f8fe88faf888f8f9fff9fce4c4f1319bf3ffb3f82084f13191f",
  "f2180fffffff02080f02082f12682f8af8af82ffff023f2g13/8e88cf131f1ff64fef02090f9fffdf373f3",
  "f1f1fbf55fd5ff3191f3319ff33199fffffff1119ff11197f3f7b3f99fd9f93ff1f9db99f777f7ff1791ff",
  "ffffff37f7ff55f7f9b999f8f8f8f8c9f8f900abf99f9ff00090f22180g13/08280f88083f10482f89f88f",
  "f0ff1f303a0g25/600f6f08090f8fff8f04ff8f14ffaf91f99f10f9cf42f9cf66fdcfffffff48f98f22fba",
  "f90f9ef8ff98fffffff00f98f6fffeff0f98f8ef9cf21ff8f60ffaf66ffef8f8f8fdd9d9ffdddffdffbbff",
  "fffff8a888ffb999fffffff88888fffffff98c8efffffffddffdf88b88feeeeffffffffaa89cf888f8fea8",
  "faf8889ffffffdf4c4e5fdffeef55ff5f444c4fc64ccf665c5fffffff4c4c4f64cc6f544cffdcfcffc4ff5",
  "fffffff666e6ffc4d6feecccf464f4fe44fef444d4fafafaf263e2f32feaf33ffbf33bf3fffffff222e6ff",
  "fffff222e2fffffff326f2faaffafa2ff7ff23e3f66ee6ff2af2faaaeeff3ff3f737f3f222f2fbf8f9f2c0",
  "c1f3a2bff39f91f28083f2e081ffb481fffffff2a081f28083fffffffa8f89fa8ff1f68381ffffffffc091",
  "faaaaff2fff1f680f3f2f0f1fbfcfbf244c2f315bbf71f93f2f682f22482f337b3fffffff24486f20483ff",
  "fffffa8f8afa0ff3f20782ffffffff0f92faac8ef204f2f604f2faac9afaf8fafa50e2f3008af75fd7f240",
  "82ff2482f22082fffffff6008ff2009ff3f482fa8f8afa0ff3f21382ffffffff99fffabaeef210f2f664ff",
  "f3009ff8fcfcf0c4c0f1848af19f91fffffff1a4a0f2ae80fffffff08f80f08582f5f4d6fffffffccffdf2",
  "a7a2ffffffffa6baf8acaff5d5f5f684f2f19591g121/bfbfbf2e6f2f3a2aafbbfb3faa2a2f2f2a2ffa2a2",
  "g13/eeeeff3a6a2faefaafaaffff3aba2f6e6efffaab2ffbfbff2a2f2f7e2f2f3a2fffaf8fff044c8f1f08",
  "ffffffff00088f8a8c8f22188fffffff00088f1f9dbf1048af9af88f80ff9f00ba8f666eefff09cf8bf8ff",
  "544fdf600fbf01098f8f8fafdc8c8fbaaaaf99f9dfffffffae9a8g13/88a88f8888af98c8ff88f88f88ff9",
  "fafb8affffffffa8d8f8a88cf9faf8ff9bfbf99b99f9f9f9f148c1fffffff11f9ff01af0f0f880f22980ff",
  "fffff11991f0f882f10f82f8ff88f80ff1f01b80f66ee6ff4cd4fffffff20ff2f608f2f00990fafffaf060",
  "d0f1209ef13f91f020d0f0a090fa2090fffffff4209g14/8af98fa2ff1f8ef98f7fff7ff2090fcecdcfdf9",
  "f9f628f2f8a898fafafaf040c1f100caf55fd5f00082f024c0f2f080fffffff00080f11f93f32482f88f88",
  "fc4ff5f19391f676e6ff0fd0faa88cf000f4fffffff888fafff8f8ff40f1ff818aff1f91ff4180fff080ff",
  "2080ffffffff1191ff01c2ff04c2ff8f8ffffff1ffffffff7ff7ff0f98ffa88cff20ffff00f2ff22b2f9f8",
  "fff240fffb22fffffffff000fff820fff230fffffffff012fff800fff10ffffaeffff90ffff00bfffe66ff",
  "fff1fff8a8fff041fffe88fff000fffffffaff51f1fff08eff1f91ff26aafffffffff080ffffffff0081ff",
  "288fff1f93ff8f8ffffff1ff038fff66efff00d0ffa99cff00ffff64f7ff4090f8f8fffa62eff1008effff",
  "fff0f080ff2080faa8f8fffffff11088f11193ff44c6f88fa8f8fff3f8ab88g14/a88cf048fff600faffff",
  "ff"]

/-- Packed bitset 45 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask45 : Nat := sunMask% [
  "f8fffff8cfcff98f8ff99f9ff88f8ff8af8ffaaf8ffffffff88f8ff88f8ffdcfcffeefefff8ffff88f8ffe",
  "efefffcffffcefcff88ffffe8ffffccfdg122/afafaf262e2f322aaf33ff3f22fa2fffffff222a2fffffff",
  "f66e6f222a2ff26a2faafaafa2ff3f223a2feeeefff66f6faaaaef33ff3f622f2f222b2fffafafff0f0fff",
  "fcaffffd9fff0cffff0c0fff8f8fffffffff0cffff5d7fff4d2ffffeafffff1g15/1d1fff8ccfff0f0fff0",
  "fffff2f2f8f8f8f444c4fff08afffffff8f888f02080g13/88f89f0f082f10482faafaaf91ff1f88b88fff",
  "fffff22b2f8af8ffffffff600f2f00090f8fffbf05fc2f99ffff11f93ff5ff6ff3f82f23f82fffffff01f8",
  "2f01f82f55fc6f89f8afa3ff3f01ff2f67fe6ff1f93fcffcef01ff2f61ff2f01ff2f8fff8f0ffcff1ff8ff",
  "1ff91f2ffa2f0ff80f7fff5fffffff0ff80f0ff82f1ff8ff8ff89f9ffffffff80f6ffe7ffff90f8ff8ffff",
  "ffffefffaf0ff90fffffff8c8c8f9999bf99f99ff8888ffa888faa88ffffffff99999ff888afbaeaafaffa",
  "af88ff9f88b88feeeeefff898f8af8cf888f8fe88faf888f8f9fff9f464c4f1319bf3ffb3f02080f13191f",
  "f2080fffffff02080f02082f12482f8af88f82ffff023f0g13/8a88cf131f1ff64f6f02090f9fff9f373f3",
  "f1f1fbf55fd5ff1191f1319ff33191fffffff1119ff11193f3f7b3f99f99f91ff1f99b99f777f7ff1191ff",
  "ffffff33f3f755f7f99999f8f8f8f8c8f8f1008bf99f9ff00080f02080g13/00080f00083f10482f88f88f",
  "f0ff1f00380g25/600f2f00090f8fff8f04fd8f10ffaf11f99f00f98f02f98f66fdcfffffff00f98f22fba",
  "f10f9af8ff98fffffff00f98f6fffeff0f98f8af9cf00ff8f60ffaf66ffef8f8f8f9d9d9ffdddff9ff99ff",
  "fffff8a888ffb999fffffff88888fffffff98c8afffffffddffdf88b88feeeeffffffff8a89cf888f8fe88",
  "faf8889ffdfdfdf444c5f5ffcef55ff5f444c4f464c4f664c5fffffff444c4f444c6f544cffccfcffc4ff5",
  "fffffff666e6ff44d4fcecccf444f4f644f6f444d4fafafaf262e2f32feaf33ff3f333f3fffffff222e2ff",
  "fffff222e2fffffff326f2faaffafa2ff3ff23e3f666e6ff22f2faaaeeff3ff3f733f3f222f2faf8f9f2c0",
  "c1f3a2aff39f91f28081f2a081ffa081fffffff28081f28083fffffffa8f89fa8ff1f28381ffffffff8091",
  "faaaaff2fff1f680f3f2f0f1fafcfbf244c2f3159bf31f93f2f482f22482f337b3fffffff20482f20483ff",
  "fffffa8f8afa0ff3f20782ffffffff0f92faac8ef204f2f604f2fa8c9afaf8faf240c2f3008af75fd7f200",
  "82ff2082f22082fffffff2008ff2008ff3f482fa8f8afa0ff3f20382ffffffff99fbfaaaaef200f2f644ff",
  "f2009ff8fcf8f0c4c0f1848af19f91fffffff0a480f2a480fffffff08f80f08482f5f4d6fffffffccff5f2",
  "a7a2ffffffffa6b2f8ac8ff5d5f5f684f2f19591g121/bfbfbf2e2f2f3a2aaf3bfb3f2a2a2f2f2a2ffa2a2",
  "g13/eeeeff3a6a2faafaafaaffff2a3a2f6e6efffa2b2ffbfbff2a2f2f6a2f2f2a2fff8f8fff040c8f1f08",
  "bfffffff00088f8a888f22088fffffff00088f1f19bf1048af88f88f80ff9f00388f666eefff098f8af8ff",
  "444fdf600fbf00098f8f8f8f8c8c8fbaaaaf99f99fffffff8a888g13/88888f8888af98c8ff88f88f88ff9",
  "f8fb88ffffffff8898f8a88cf8f8f8ff99fbf99999f9f9f9f048c1fffffff11f9ff008f0f0f880f22880ff",
  "fffff11991f0f882f10f82f8ff88f80ff1f00b80f66ee6ff4cd4fffffff00ff0f608f2f00890fafffaf060",
  "d0f1209af13f91f02090f02090f22090fffffff0209g14/8af98f82ff1f8ab98f7f7f7ff2090fcecdcf9f9",
  "f9f620f2f8a898fafafaf040c1f1008af55fd5f00080f02080f2f080fffffff00080f11f93f10482f88f88",
  "fc4ff5f11391f666e6ff0f90f8a88cf000f0fffffff888f8fff8f8ff40f1ff008aff1f91ff0080fff080ff",
  "2080ffffffff1191ff0082ff0482ff8f8ffffff1ffffffff7ff7ff0f90ffa88cff00ffff00f2ff22b2f8f8",
  "fff040fff322fffffffff000fff020fff220fffffffff000fff000fff10ffffaaffff80ffff003fff666ff",
  "fff1fff8a8fff000fffe88fff000fffffffaff51d1fff08aff1f91ff22a2fffffffff080ffffffff0081ff",
  "008fff1f93ff8f8ffffff1ff038fff66efff0090ffa89cff00ffff44f7ff0090f8f8fff262eff1008affff",
  "fff0f080ff2080faa8f8fffffff00080f11193ff44c6f88f88f8fff1f88b88g14/a88cf000fff600f2ffff",
  "ff"]

/-- Packed bitset 46 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask46 : Nat := sunMask% [
  "g31/dbg17/dg23/9fffffdg160/bg23/bg11/b3g11/7ff7fbbfffffbg10/b3ff7fffff7g41/bfff5f7g21/",
  "bfbg41/3g15/3f7fffbg21/bfffdfff7f5fff5fffffffff9g24/9g29/dffdffffffff77f7g25/bffffffff",
  "f7g23/7ff7ffbffffffff5ffffbbffbfddg10/b3ff3ffbff3fffff7ff5ffffdffffff3ffbfffff3g41/dff",
  "fffdg11/7g29/5fffff7fffffdg149/dfffff5g26/3ff9ffffffff7g11/bffbffffffff3fffffbg20/dg27",
  "/7fffff5g16/b3fffffbfbffffffff1g23/7ff3ffdff9fff7f7g14/3g16/bfdfbfffdfdfff7g15/bbg17/b",
  "fffffdffffbbg11/1ffbff97f9g29/7g137/dffdg16/bbff9ffbff9ffffffffdg23/dffdff9g20/dg27/5f",
  "5fdg17/dffffff75fdffffffffdff7g20/5ff5g14/dff7fffffdff7g136/bfdf9fff5fdg13/bg12/b5fbff",
  "ffffffbff7g20/dff5ffdff5fffffffff7f5g25/bfdg10/d5fffffffffbfffffbbffffbf7g10/dff7fb9g1",
  "7/9ff7g14/bg32/bfff5f7g21/7f3ff33fbffffffff1fffff9g17/1ff3ff93f7ffffffff9bg11/bg25/dg1",
  "9/bfffdfbfffbg13/bfffbg23/bg277/bfffffffffdfdf7fffffffff9g24/3ffff9fffbfbbffbfffffff9b",
  "ff9ffbbf9fff7fffff3fffdffffff7g16/bfffffffffdg19/bfbf9g14/9ffff9bffbfddg10/bfffbg17/df",
  "ffbfdg11/bg15/dfdg19/9fff9fbfdf9g13/dfffffbbffbg14/bff9ffffffff7ffdfffffffb3ffbg21/7f7",
  "fff7g19/7g41/7g11/7g39/7f7fdg11/dfffffdfffdg17/7g19/dfffffffffdfff7f7fffff7fffffdg21/d",
  "f9fffff5ffd5g22/bdfbffffffffbff7ffdfffffdffbg11/7g11/7ff3ffdfffffdff7ffffffff3g131/bff",
  "fdfdg27/9g16/bfffffbffbg15/bg10/bbfffffbffffbbg46/bbf3fffbfbffffffff3fffffbffbg17/3ffb",
  "bfbg21/bg14/"]

/-- Packed bitset 47 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask47 : Nat := sunMask% [
  "g278/7g11/7g162/bg27/bg23/9g24/9g42/7g27/bg48/5g10/dg11/b3g17/dg305/7g11/7g11/bg11/3g1",
  "19/7g12/7g16/bg46/bbg28/bbg11/3g215/dg310/bfdg21/bg48/dg18/7g29/dg10/dg17/bg17/dfffff9",
  "g35/bg77/1fffffdg17/1g17/9g400/dg11/dg29/dg31/7fffff7g57/bg18/9g22/bg77/bg29/bbg40/bbg",
  "258/dg35/dg10/bfffffdg35/bg348/bg38/"]

/-- Packed bitset 48 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask48 : Nat := sunMask% [
  "g278/bg23/bg68/7g65/7g17/7g33/7f7g81/7f7g83/bg14/bff3ffbff3ffffffff5g11/bg68/7g29/7g19",
  "4/bffbg20/bffbg86/bffffffffbffffffffbg29/dg71/bg41/bfffffbg32/7g167/bg87/5g29/5g34/dg1",
  "7/dg150/dfbfff5g28/b5fbg35/7ffdff7fffffffff7f7g56/bg23/9g17/dff7g47/bfffff7g29/bg35/3f",
  "ffff7fffffffffbg11/bg55/bg17/bg387/7fffff7g103/bg35/bg68/bffbg14/bffbffffffff7g11/bffb",
  "g47/7g41/7g51/7g77/7g35/dfffffff7ffdg23/bdfbffffffffbff7g23/7g167/bfffdg55/bg27/bfffff",
  "bfffffbg46/bff7fffffbffffffffbfffffbffbg17/3ffbbfbg21/bg14/"]

/-- Packed bitset 49 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask49 : Nat := sunMask% [
  "g453/3g76/bg42/7g88/dg10/b3g17/5ffffdg312/7g11/bg11/3g77/bg41/7g76/bbg17/bg10/bbg11/3g",
  "294/5g29/5g34/5g17/dg150/dfffff5g28/b5g53/7g58/bg23/9g17/dg17/bg77/3g23/3ffffff7g10/bg",
  "400/dg11/dg24/bg11/bg10/dfffffffbfffff7fffff7g57/bg41/bg77/bg29/bbg40/bbg24/7g119/7fff",
  "dg17/dg41/dg13/7g35/dg10/dg23/bdg10/bfffffdg35/bg156/dg29/dg185/bg14/"]

/-- Packed bitset 50 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask50 : Nat := sunMask% [
  "g32/bg41/dg203/3g11/7g11/bg150/7g41/5g34/9g42/7g76/dg23/bg17/dg11/7g293/3g11/7g11/bg90",
  "/7g16/1g36/7g16/3g47/bg29/bg11/9g528/dg34/bg54/7g40/dg17/bg17/dfffff9g17/9g17/bg65/bg1",
  "1/1fffff9g17/9g17/9g402/7g34/7g42/7g10/7g48/bg16/9g131/bg41/bg30/7g227/dg11/5g22/bdg10",
  "/bfffffdg35/bg11/7g287/bbg16/3fffffbg24/bg23/bg14/"]

/-- Packed bitset 51 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask51 : Nat := sunMask% [
  "g245/afff7ffffaffeff7g17/3g20/aff2ffag11/bff2ffag20/3ffbfffffaffbffffffffeg11/eg59/5g1",
  "7/5g23/7fffffefff7fffffffeg41/7fff7f6ffafffffbff7ffeffeg32/2ffeg20/7g11/bffeg17/bfffff",
  "2ff5ff6ffbffbffbffbff1ff2ff7fffff5ff7ffffffff3fffff9fffff9ffafffff9g29/4g17/2fffff2g23",
  "/8g29/afffff0g20/bg14/cg20/8ffeffeffeffffffffafffff8ffeg11/cfffffdffcffeffaffeff8ffcff",
  "fffffffdfcg14/67ffffbff5g17/6ffffffff67f6ffafffffafffff7ff6g35/0g17/bff7fffffbfffff3g2",
  "3/9ffffffff3ffffffffbfffffdff9ffffffff9ff9ffffffff7ff7ff5ff7g17/dffaffbffffffffafffffe",
  "g20/3ffaffbfffff3fffff9ff8ff9ff8ff5g26/8ff7ffaff3g125/9fffffdg27/dg23/dfeg11/dfffffeg1",
  "7/dfffffbfffffag15/5g10/7fffffe7g10/75g16/6ffeffffffffcfffffcg11/effeffcg11/6fffff4fff",
  "ff4ffeg20/3fffff7g11/3g35/afffff2fffff6fffff6g17/3fffff3ffffffdfbfff5fdg26/b5g16/bff3f",
  "fffffffbff9fffff1ff9ff1fffffffff7f9ffbffffffff3fffff3g11/bfffffeffffffff3g11/2ffeff3g1",
  "7/0g11/affbfffff3ff8ffag26/0ff2ffaffafffffafffffeffeffeff7fffff6fffff7fffff7g17/7fffff",
  "fff2ffeffffffff3fffff3g20/7ff7ff6fffff6g14/cffeffeg14/bffcg20/8ffafffffeg11/dffaffag20",
  "/dfffff8ffaffbffbg125/bffffffffafffffbfffffa7g10/b7g22/a7f2ffeffbffeg17/aff6ffffffffa7",
  "f2ffeff2ffag12/7fdg14/37g11/5g22/37fbffafffffcffdff0ff8g11/effbfffff55g10/1ffffffdfaff",
  "fffeffafffffbg11/effeg20/eg14/bffaffbfffffaffffffffadfaffbg14/bff9ffbfffffffffdg10/3g1",
  "7/7dg19/afffff2fffffdfffffdff3ff0ff6ffeff7df5ffffffffbff2ff2ff2ff2ff0g14/affeff3fffff7",
  "7g10/37g11/7g16/affbffaff3ffeffeg26/7ff3ffaffag123/dfffff5fdff8ffafffffffff7g10/b7g13/",
  "3ffafffff87f6ffcffffffff5g17/8g14/8fffffaff2fffdfffffdffffbg17/7fffff75g11/7ffff9fffff",
  "1g11/bfffff3fffff77fffffdffffbfffff55ffff9fffffdffffffffag14/3fffff2g12/5g22/7ffbffbg1",
  "1/2fffff67fffffffbfffffdffe5ffff6fffff7ff9fffdfffff7ffff9g12/7ffffbff7fffdg11/dfbff9ff",
  "3ffd5f7fffffbfffff3ffbffbg20/ddg14/"]

/-- Packed bitset 52 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask52 : Nat := sunMask% [
  "g254/efffff7g17/bg23/2g53/bg20/eg59/5g17/5g23/7fffffffff7g53/7f7g74/7g11/bg20/bfffffbf",
  "ffff7ffbffbffbffbff9ff3ffffffff5ff7ffffffff3g11/bffbg35/cg17/6g29/cg29/efffff6g129/dfd",
  "g20/bff5g26/6ff7ffafffffeffffffff7g35/7g20/7fffffbfffffbg41/bfffffdg11/9g11/7g26/dffeg",
  "11/efffffeg23/effffffff3fffffdff8ff9ffcffdg29/7fffffbg131/dg27/dg25/eg11/dg35/eg15/5g2",
  "9/5g16/effeffffffffcfffffcg14/eg14/6g11/eg23/3g17/bg53/6g23/bffffffdfbfff5g28/b5g16/bf",
  "fbffffffffbff9fffff7ffdff5fffffffff7fdg11/7fffff3g26/3g11/ag23/bg11/affffffff7ff9g32/e",
  "g11/afffffeffffffff7g44/2ffeffffffff3fffff3g20/7g11/eg14/cffeffeg14/bffcg20/affafffffe",
  "g11/dffaffag29/affbffbg125/bg14/bfffffbg11/b7g22/aff2ffefffffeg17/eff6ffffffffa7f2g21/",
  "7fdg27/7g22/77ffffefffffeffdfffffcg11/effffffff77g19/efffffeffefffffbg11/effeg35/bffaf",
  "fbg14/edfeffbg14/bfffffbg20/3g38/bfffffbg14/bffbffffffff7g14/bfffffbffbffbg68/eg11/eff",
  "eg32/effeg123/dfffffffdffcffeg20/bg14/3ffafffffcff6ffcg26/cg27/dfffffdg29/7g16/bfffff7",
  "g11/bfffffbg17/bfffff77g19/ag14/bfffffag38/bg14/ag42/dfffff7g22/bff7fffdg13/bffbffbg11",
  "/bfffff3ffbffbg36/"]

/-- Packed bitset 53 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask53 : Nat := sunMask% [
  "g245/bffffffffbg23/bg23/bg14/bff2ffag29/bffbg20/eg59/5g17/dg23/7fffffffff7g53/7ffffaff",
  "fffbfffffeg35/2g56/bfffffaffdfffffbffbffbffbff1ff2ff7fffffdff7ffffffff3g11/bffafffffbg",
  "47/bfffffag23/8g29/afffffbg56/effeffeg17/affeg11/cfffffdffdffeffeffeff8ffcg11/eg14/eff",
  "ffffff7g17/6g20/afffff7ff6g35/8g26/bfffffbg47/dg23/7fffffdg23/bffbffffffffeg29/effbg11",
  "/9ff8ff9ffag29/cfffffaff3g197/dfffffeg17/dg11/eg15/5g29/5g16/6ffeffffffffcfffffcg14/eg",
  "14/6fffffcfffff4ffeg38/bg47/7fffffeg23/bffffffdfbfff5g29/5g19/3ffffffffbff9fffff1ff9ff",
  "1fffffffff7f9ffbffffffff3fffff3g11/bg26/affeffbg17/6g11/effbfffff3ff8ffag26/effafffffa",
  "fffffag11/eg59/3fffffbg23/7g23/eg20/bffeg20/effag20/affag26/effaffbffbg125/bffffffffbg",
  "11/ag11/bg35/eg20/6ffffffffa7faffeff2ffag12/7g29/7g23/7ffffefffffcffdff4ffcg11/effffff",
  "ff57g10/5ffffffdfafffffeffbg20/eg38/affbfffffaffffffffadfaffbg14/bg65/ag23/6fffffeffff",
  "f7g11/6fffff3ff2ff2g14/bffeg20/bg29/affbffaffbffeffeg29/bffaffag134/dffeg38/efffffcfff",
  "ffcg41/eg12/dfffffdg29/7g53/dg11/7g19/ag20/bg12/5g28/bg11/2fffff77fffffffbfffffdffeg14",
  "/9fffdg28/bff7fffdg13/bfffff3ffdffffffffbfffff3ffbffbg20/dg15/"]

/-- Packed bitset 54 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask54 : Nat := sunMask% [
  "g260/7g17/bg23/3g17/2g35/bg20/eg59/7g17/5g23/7fffffffff7g53/7ffffbfffffbff7g38/3g23/7g",
  "11/bffeg17/bfffffaffdfffffbffbffbffbff1ff2ffffffffdff7ffffffff3g11/9ffag179/eg23/eg11/",
  "dg11/efffffeg15/dfdg20/bff5g38/afffff7ff7g35/dg20/7fffffbfffff3g41/bfffffdff9g20/7ff7f",
  "ffff7g32/ag26/3ffeg14/bffaffbffeg38/7g131/dg27/dg37/dg23/dg27/5g29/5g16/effeffffffffcf",
  "ffffcg14/eg14/6g11/4ffeg20/3g17/bg41/2g11/eg23/bffffffdfbfff5fdg26/b5g19/bg11/9fffff7f",
  "f9ff3fffffffff7fdffbffffffff3fffff3g11/bg14/3g11/ag35/affbfffff3g35/afffffafffffafffff",
  "eg65/bfffff3g47/cg20/bffcg20/effag17/dffaffag20/dffffffffaffbffbg125/bg20/bg11/bg29/ef",
  "ffffeg29/a7fafffffag15/7g16/bg12/7g22/37ffffafffffcfffff9g23/57g17/dfafffffeffffffffbg",
  "11/effeg38/affbg14/edffffbg14/bffdffbg20/7g38/ag23/2fffffefffff7g11/2fffff2ff2ff2g254/",
  "dffeg20/bg14/bffffffffcfffffcg54/dfffffdg29/7g11/7g10/7g11/bfffff3g12/dg10/57g10/dg23/",
  "bfffffbg12/dg40/ag23/eg18/dg28/bff7fffdg13/bfffffbg11/bfffff3fffffbg20/ddg14/"]

/-- Packed bitset 55 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask55 : Nat := sunMask% [
  "g245/affffffffbffeg20/3g20/affag17/2g32/bffbffffffffeg11/eg59/5g17/dg23/7fffffffff7g53",
  "/7ffffefffffbfffffeg35/2g56/bfffffaffffffffbffbffbffbff1ff2ffffffffdff7ffffffff3g11/bf",
  "fafffff9g29/6g17/3fffffbg23/8g29/afffff3g56/effeffeg17/8ffeg11/cffffffffcffeffeffeff8f",
  "fcg11/cg14/efffffbg20/effffffffefffffafffffeffffffffeg35/8g26/bfffffbg47/dg23/7fffff5g",
  "20/dffbffbffffffffeg29/eg14/9ff8ff9ffag29/dfffffaffbg125/9fffffdg27/dg23/dg13/dfffffeg",
  "23/bfffffeg15/5g16/e7g10/75g16/effeffffffffcfffffcg14/effcg11/6fffff4fffff4ffeg26/7g11",
  "/3g35/bg17/eg17/7fffffbffffffdfbfff5fdg27/5g19/bffffffffbff9fffff1ff9ff1fffffffff7f9ff",
  "bffffffff3fffff3g11/bfffffeg20/eg23/eg14/bfffff3ffaffag26/6ff2fffffafffffag11/eg59/3ff",
  "fffbg23/7g23/cg20/bffeg20/effag17/dffaffag26/cffaffbffbg125/bffffffffbg11/b7g10/bg29/e",
  "fffffeg17/eff6ffffffffa7faffefffffag12/7fdg14/77g11/7g23/7ffffefffffeffdff6ffcg11/efff",
  "fffff77g10/7ffffffdfefffffeffbg20/eg20/eg17/affbfffffaffffffffedfeffbg14/bg15/dg28/7dg",
  "19/bg23/dfffffffffdfdffffffffbfffff7ffbff3ff9g14/bffeg20/bg29/efffffaffbffeffeg29/bffa",
  "ffag123/dfffff7fdff9ffag35/3ffefffffcfffffcg26/9g14/cfffffaffafffdfffffdg29/5g65/7g19/",
  "ag20/ag41/bg11/eg29/effffffff9fffdfffff7g17/7ffffbff7fffdg13/bfffffbffdffffffffbfffff3",
  "ffbffbg36/"]

/-- Packed bitset 56 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask56 : Nat := sunMask% [
  "g254/efffff7g41/6g14/7ff6ff7g35/7g11/6fffffeg17/efffffbg35/3g17/7g23/3fffffffff7f7g20/",
  "3ff7g29/7ffbfffff3ff7g14/73f7g21/3g22/7g14/eg17/afffffaffdfffff9ffbff3ff3ff1ff2fffff6f",
  "f5ffffffffeffbg11/bff2g139/bg15/eg21/bfafffffefffffbf9fffffffffafffffeg11/efbfbfbfffbf",
  "afbfbfbfffffffffdg15/bfffffbbff7g25/b2ff7ffaffbff2fffff6ff7g14/eg20/3g20/7fffffbfffff3",
  "ffffffffbg14/bffffffff3ffffffff3fffffdg32/7fffffbg14/effffbbffffbag22/bfff3ffeffffbf7f",
  "3ffffffff2ff3ff6g30/7f7fbf3f7g169/bg11/bfdfeg33/bfefffffefffdfffbg13/5fffffffeffdg10/d",
  "7ffffff5g13/efffffeff77ffffcfffff4g20/effeffeffeffffffdffffe7g13/effeffffbbg17/bg29/af",
  "fffbffffffaffffffffefffffeg20/affefffdfbfff5g28/b5f3g14/b3fbg11/bfffff7ff9ff3ffffffffd",
  "7f7g15/5f7g26/9g11/affffffff7g14/bg11/afffffcff7g14/affeffeffeg11/eg15/7f6ffffffff7fff",
  "fbefffff6g22/bf3fffbf7f2ffeffffb7ff3ff7ff3fffffffffbfffffffefbg11/be3fffffffeffffffffe",
  "ffeffdg10/dbffefffffbg11/affeffafdfffefffffffdg21/eg17/affbffbg125/bg11/eg20/b7g22/a7f",
  "affefffffeg23/bffffbabfafff7g17/7fffdg11/9bg11/b7fffffffffbfffffbfbfffb37ffffaffffdcff",
  "fff9g12/7g10/eg20/afffffeffeffffb9g10/beffeg25/bfffffffffbfbaffbg14/edfeffabfeffffffff",
  "fbfbfbfbfbg11/7g19/bfff6g23/afb2ff2fffffbfb2ff3ff3ffafffff6ff7ff7fffffffbaffafffff2fbf",
  "ff2g125/efff7f7fdg17/dfffefff7f7g11/7fffffffffdfffffffffdfffffffff7fff7f6fffff6fffffeg",
  "17/efffffeffffffffcffeg20/bffbg11/bffabffffcdfeffcg26/effbffeffabfffffbg11/dfffffdffff",
  "eg17/efffffb7fffffffffbfffffbaffffb6fffffeffffb2fffff2g12/dfffdbffffbeg11/eg12/dg29/dg",
  "40/bg11/bbfffffbffffabfffffdffffebfffffdfffff7fffdg11/9ffffffbff7ffbdfbg11/bffbffbg11/",
  "bf9fff3ffbffbg21/bfffff1ffffffff"]

/-- Packed bitset 57 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask57 : Nat := sunMask% [
  "g260/7g311/77g88/dg11/3fffffdg11/5g11/bg287/bg29/bg11/3g65/7g11/3g41/3fffffdg58/bbffff",
  "bbg22/bg11/bg12/3g214/bg79/5g10/dg10/d7ffffff5g34/5g168/dfffff5g29/5g40/dg12/7g46/9g11",
  "/bg23/bg17/dg17/bg36/7g10/7g11/7g41/7g18/bg399/dg11/9bg12/7fffffffffbfffffbfffffbbg10/",
  "dffffffdg12/7g45/b9g10/bg41/bg25/bg51/bg29/bbg40/bbg144/7fffdg17/dg31/dfffffffffdg13/7",
  "g46/dg41/bg47/bbg143/dg29/dg112/bg23/bg48/bg14/"]

/-- Packed bitset 58 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask58 : Nat := sunMask% [
  "g254/efffff7g41/7g14/7ff6ff7g35/7g17/eg59/7g17/7g23/7fffffffff7g58/bfffffbff7g62/7g14/",
  "eg17/bfffffaffdfffffbffbffbffbff1ff2ffffffff5g11/bg11/bffag179/eg23/efffffeg23/eg15/dg",
  "22/bff7g38/afffff7ff7g56/7fffffbfffff3g41/bfffffdg32/7fffffbg26/bg26/3g20/bffbg35/7fff",
  "ff7g227/efffdg17/5fffffffeg21/5g13/efffffeffffffffcfffffcg29/effffffdffffeg23/bg17/bg2",
  "9/ag11/ag35/bffffffdfffff5g29/5g17/7g19/7ffdff7fffffffff7g17/df7g26/bg11/ag23/bg11/aff",
  "ffffff7g14/eg20/eg15/7feg45/7fffff7g13/bfffffbg50/effeg14/bffeg17/affeffag53/ag131/bg3",
  "2/bg23/a7ffffefffffeg32/ag38/bg12/7g22/37ffffafffffcfffff9g44/afffffeffefffffbg11/effe",
  "g38/affbg14/edffffbg20/bg59/bg14/bffbff3ffafffffeff7ff7g11/afffff2fffff2g254/cffeg20/b",
  "g14/bffffffffedffffcg35/bg18/dfffffdffffeg17/effffff7g16/afffff6fffffefffffafffff2g12/",
  "dg22/eg12/dg29/dg40/bg11/bg11/affffffdffffeffffffdg28/bff7fffdg13/bffbffbg11/bfffff3ff",
  "fffbg27/5ffffffff"]

/-- Packed bitset 59 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask59 : Nat := sunMask% [
  "g254/efffff7g59/6g191/3g35/bg24/bg88/dfffff9fffffbfffff5g11/5g11/bg280/bfffffbbg28/bg1",
  "2/afffff7g59/7g11/3g23/bg17/bfffffdg53/effffbfffffbag22/bffffffeffffbf7g10/ag36/7fffbg",
  "173/bg11/bg53/bg13/5g10/dg11/7ffffff5g28/cfffffcg29/effffffdg27/bg48/effffbg49/dfffff5",
  "g29/5g40/dg11/d7g46/9g11/ag23/bg11/ag23/ag36/7g47/7fffff7g29/bg57/dg41/dg228/e7ffffeff",
  "fffeg58/dg11/9bg12/7fffffffffbfffffbfbfffbb7ffffaffffdefffffdg12/7g40/effffb9g10/beg41",
  "/ag17/effffffbg11/bg39/bg29/bg11/bafffff7g22/bg11/bg133/7fffdg17/dg31/dfffffffffdg13/7",
  "g46/cg42/bfffffdg40/bbfffffbg22/eg17/effffff7fffffffffbfffffbaffffb6fffffeffffbafffff6",
  "g48/dg29/dg53/bg10/ebfffffdg11/dg28/bffffffdg65/bfffff5ffffffff"]

/-- Packed bitset 60 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask60 : Nat := sunMask% [
  "g254/efffff7g41/6g74/eg59/3g17/7g23/3fffffffff7g55/7g26/77f7g44/7g32/bfffffbffdg11/bff",
  "bff9ff3ffffffff5g11/bg11/bffbg249/dg22/bff7g26/2ff7ffffffffaffffffff7g35/7g20/7g11/3ff",
  "ffffffbg32/bfffffdg32/7fffffbg14/efffffbfffffag26/3ffeffffffff3ffffffffaffbffeg32/7fff",
  "ff7g185/eg63/5fffffffeg21/5g13/effffffff77g10/cg20/effffffffeg35/bg17/bg41/ag35/bfffff",
  "fdfbfff5g28/b5fbg35/7ffdff7fffffffff7g46/bg11/ag23/bg20/7g35/eg17/effffffff7g11/7g32/6",
  "g11/3fffff3fffffffffbg22/eg20/eg17/efffffbg11/bfffffafffffeg47/efffffbg266/bg11/b7g22/",
  "37g10/efffffbg12/7g10/eg26/effefffffbg11/effeg38/affbg14/effeffbbg13/bfffffbg62/7ffbg1",
  "4/bffbffffffff7g11/bffbfffffbfffffbg125/efff7g25/efff7g13/7fffffffffdg23/7fefffff6g23/",
  "eg14/cffeg20/bffbg11/bffafffffeffeg29/effbfffffbbg143/dg29/dg53/bg10/ebg23/7g22/bff7ff",
  "bffbg11/bffbffbg17/3fffffbg21/bg14/"]

/-- Packed bitset 61 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask61 : Nat := sunMask% [
  "ffffffffdfffffeg17/ag17/dfffffefffffefffffefffffcfffff8g11/cg11/afffffag134/aff7feaffe",
  "feeg20/2ffaffffffffeffeffaffaff2ffaffafeaffaffffffffag11/effbfbfffffffffbffbff3fbffffe",
  "fefff5f5ffffeeg10/effffeeg28/6f7ffffeefffff5g15/5f5fffffefffff6g11/7fffcfcff45f4ffffee",
  "fffffffffeag21/8ffdffffbeff84f6ffefeeffffffffcfacffffffff67f6ffefbg15/2fbeg11/3ffdg17/",
  "bfb7ff7ff3ffffffff9ffbff9fbbfffff7ff9ffbffbff3ff1ff3ffffffff1ff7ffffffff3ffbff3ff3ff1f",
  "f3fffffag22/afffffa0fffff5g11/0ffffbbg10/e9g10/a0ffffeg11/bg17/b2g128/edf5fffdg10/3abf",
  "ffffffff2db1ffffffffe9f1ffefffff2ef3ffaffbffefffff7ff7g14/eabfff3bf7g10/b1fffffdffffff",
  "fffdg10/bbbfffb1ffffffbbffffffff99g25/1ffdbb9fff7ffff17g10/37f7ff7ff7g14/cffcffcfeffff",
  "fffff6fbfffafa5g20/afbffffff7ff9fecff8ffdff0fb4g26/7ff6fffffefffffdffeffaffcffefffffff",
  "fafffffeffcffeffcffffffff8ffaffafbafffffefffff8ffffffffeffefffffeff8ffffffffeffbffeffe",
  "ffefffffefffcf8fffdf9g27/db9g11/afffffffffcg13/dffffbffffeg11/efefffffbfffffaffffbffff",
  "fffffc5e7ffffefffffffff6eefffecefff75f7g14/cffeff44ffffefefffcff7fffffffff6eeffcfffffe",
  "efeff66ffff6ffeff5ff7ffffffff67eg15/3bg10/67g11/3g22/affffff3efffffffff6ffffffbg10/3ff",
  "fff2ffffffdf9ffd1f1g22/bfffb5b3g14/9fbbffffffff9ff9fffff5ffdff5fffffffff1f5ffbfbffffff",
  "3fffff3fffffdg14/dg17/efafffffb7ffffffffcfffff8fbg11/eeff8ff7ff2fa7g20/3ff7ff2ffefffff",
  "ffffcfaff59e2g14/7fffffacf3ff2ef2ffffffff89ffff8ffffffef2ffafefff9ff3ff9ff7ffffffff99f",
  "fffbafffffaf2ffffffff2g11/cde8ffeceeg14/acf8ffaefaffffffff8ff9ff9ffbfffcfeffffffffcffd",
  "ffafeaffffffffeffeffbeg10/effaffbffbg125/bfff7ffffe6eeffffffffbaaffff6aaffa6bg21/aef2f",
  "fefeaffffffffafa2ffffefffeff6g14/efffffaffffffeffff67ecfff6efffffffff6eefffffffff67fdf",
  "fffffffeffcffffffff77ffffefecffeffdff7ffdfffffffff7feffffffff77ffff7fffff7ffcfffcfeffd",
  "9e8ffefeg15/e9a8g14/8bf8ffafbbff8cffffffe9fffffbfffffaffffffffedfcffafbeffffffffbffbff",
  "9fb9fffdf9ff7df9g21/db9ff3db9g16/bbff3ffbg11/dff3fb9ffffffff7dfdffffffffbfffff3ffbff3f",
  "b9fffffeffe9fefff7g16/a1b6ff25b6ffffffffa1g16/effeffaff7ffeffeffffffff25f7ffeffefffbff",
  "ff7ff7ffafbefffefeff67ebffefeeffffffffaaafffa7eeg15/3faffbfbbg14/efffffbbbbfff6eeff2ff",
  "effbabeffaag10/affafffcffff4ff1ffc5eefffffffffbeg10/cb8ffffffff91f1ffaffaff4ff6ff8feff",
  "ffff1g14/4ffdffbbbg12/2ff2fb2g125/ag20/afeg29/bffffffbffaffffffff9ffefeffffeefffa9ffff",
  "fbbeffbaffffefffffffbdfffeffff6befffeeeg10/bffffaea3ffeefbffffffffbffbffbfbbffffffffaf",
  "fbfffff3ffabebg14/eeffff6affff2fffffffff"]

/-- Packed bitset 62 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask62 : Nat := sunMask% [
  "g32/bg17/dg227/3g23/3g53/3g14/7g51/7g29/5f7g23/7fffffdfffff5g38/9g12/5g19/dfffffffff7f",
  "7g35/7g23/7ff7ffbffffffff9fffff9ffbg14/bffbfffff7ffffffff5ff7ffffffff3ffbfffff7ff3ff3g",
  "35/dfffffdg11/7g29/5g167/5g26/3ff9g20/3ffbg53/1g41/bffffffff9g26/9fffffdg20/3g47/bff5g",
  "38/9ffffffff5g29/7g56/bfffffbffbg32/bg11/bg20/dfffffdg29/9g35/dg285/df9g32/bffbg35/dff",
  "fff5fffffffff7f5g38/dg35/dfffff9g17/9ffffffff7g41/bff7ff7g20/bff3ff3ffbffffffff9fffff9",
  "g17/9ffbfffff7ffffffff9fffffbffffffffbffffffff3g14/dg23/dg332/7ffdfff7g46/77g13/dfffff",
  "dfffffffff7g10/7g11/7g14/dg21/9f9g14/9fffffbffbff9dg13/bg20/bg17/9ff9g11/dg21/df9ff3ff",
  "9g20/3ffbg11/dfffffdffffffff7dfdffffffffbg14/dg15/7g17/7f7g57/dg34/7g18/bg53/bfffff7ff",
  "ff3fffffbbffffbg11/bffbfffdffff7fffffd5g34/bg11/5g29/5fffffbg17/3g128/bg59/bg26/bbffff",
  "fbffffbg23/7g23/bff3fffffbffffffffbfffffbffbg17/bfffbg38/"]

/-- Packed bitset 63 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask63 : Nat := sunMask% [
  "g245/bfffffbffeg23/2ffbg17/bffaffbffeg44/bffbffffffffeg11/eg47/7g11/5g17/dg11/6g11/7g6",
  "8/eg11/cg35/2g14/bg20/bffffffff3ffffffffbffbfffffbfffff7ffbffbffbffbff3ff3ffffffff3ff7",
  "ffffffff3g11/bff3fffffbg29/4fffff5g11/3fffffbg23/8g35/3g131/dg14/bg11/ag11/effbfffffff",
  "faffbffafffffeg71/bfffffbg17/9g29/dg11/1g11/7fffff7g35/eg29/effffffff7fffffdff8ffdffag",
  "32/7g17/effeffeffffffffaffffffffeg14/affffffffafffffefffffbg11/eg20/bffeg11/efffff9fff",
  "ff9g27/df9g21/dg13/dg29/bfffffag15/5g16/eefffffcffff75f7g26/efffffcff7g11/effcg11/66ff",
  "ff6fffff5ff7g26/7g11/6g12/bg22/ag17/6ffffffbg10/7fffffbffffffdfbfff5f9g26/b5f3g17/bfff",
  "fffffdffdfffff5ffdff5fffffffff1fdffbffffffff3fffff3g38/effffffff7ffffffffcfffffcg17/9f",
  "f7ffaff7g26/6ffeg11/ag20/7fffffbff7ff3ff3ffffffffbg14/2ffaffffffff3ffbg11/bg14/7ffffff",
  "ff3g14/8ffeffeg14/bffcffeffbg14/dffbfffffeg11/dffaffag26/effaffbffbg134/e6g10/bfffffff",
  "feffa6g22/aef2ffeffbg20/eff6g14/efffffag12/7fcfff6g10/7g11/67g10/eg17/efffffeffdfffffd",
  "g11/effffffff77g10/7ffcfffcfefffffaffeg17/e9feg14/8bfaffeffbg17/bfffffaffffffffedfeffb",
  "g14/bff9ffbfffffffffdf9g26/3df9g17/bfffffbg14/3ffdffffffff7dfdffffffffbfffff7ffbff7ffd",
  "fffffffffbfffff7g17/3f6ff27f7ffffffffb3g16/efffffaff7ffeffeffffffff77f7g14/7ff7ffaffeg",
  "123/cfffffff9ffc5feg21/efbffffffffdff3ffefffffeff6ffcg26/dg20/effag125/ag20/ag38/bffef",
  "fffffffbg15/bfffffbfffffeffffeg12/efffffbffffeeg16/bef7ffeefbffffffffbffbfffffbfffffff",
  "feffbfffff3ffaffbg20/6g15/"]

/-- Packed bitset 64 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask64 : Nat := sunMask% [
  "g254/eg23/2g23/2g53/bg14/dfffffeg59/5g17/5g23/7fffffdfff5fdg51/5f7g14/dffdffffffff77f7",
  "g20/7g56/bfffffbfffff7ffffffffbff3ff9ff3ffffffff5g11/3g11/3ff3g35/cfffff5g11/6g29/cg35",
  "/eg129/dfdfffdg22/bdf9g20/2ef3ffffffffeg44/3g32/bg47/dg23/7g26/dffeg11/efffffag23/efff",
  "fffff7ffffffff8ffdff8ffdg29/7g131/dfffffdg29/9g35/dg51/5g23/effff75g34/cg12/efeffdg11/",
  "6eg10/7g29/bg11/eg35/ag41/bffffffdf9fff5fdg26/b5f3g35/5ffdff5fffffffff7f5g11/7g44/efff",
  "fffff7g14/9g17/8ff7ffbg32/eg11/afffffeg20/eeffff2ef2g14/bffffffef2ffffffffbff3ffbff7ff",
  "ffffffbbg11/bg10/2g14/cfffffeg17/cfffffbg17/bfffffeg17/ag29/afffffbg134/eefeffffffffbf",
  "fffff7ffffa6g22/aef2g26/eff6g33/7fcfffeg22/67g22/77g10/effdfffffdg11/effffffff7g26/eff",
  "eg17/ebfeg41/bg14/edfeffbg14/bffbffbfffffffffdfdg26/3dg22/7ffbg11/dffbff9ffffffff7dfdf",
  "fffffffbffffffffbffbffbg35/7g41/7fffffeg29/7fffffeg123/cfffffffdffcdfeg21/efag11/3ffef",
  "ffff4ff6g11/5g17/dg149/ag20/ag38/bg27/bfffffbffffbbg17/eg10/eeg16/aef7ffeefbg11/bffbff",
  "bg17/3ffaffbg21/ag14/"]

/-- Packed bitset 65 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask65 : Nat := sunMask% [
  "ffffffffdfffffeg17/eg17/dfffffefffffeg17/ag11/eg17/ag134/bffffeaffefeeg20/2ffaffffffff",
  "effeffffffff2ffag29/eg17/bffbffffffefeg22/effffeeg28/7f7g11/dg29/6g11/7fffffdff5ff5g53",
  "/7g14/dffdg32/7g128/ag22/afffffb1fffff5g11/2ffffbbg22/e8ffffeg11/bg17/bbg128/effdg14/b",
  "fbfffffffffafbdffffffffeffbffffffffbffbffffffffeg29/bg13/bg16/dg11/bbg21/99g28/dffffff",
  "7ffffbg11/77ffff7g17/cg17/6fffffafb5g20/afbffffff7ffffffff8ffdff0ff4g26/7ff6fffffeffff",
  "fdffeffafffffeffffffffag11/effcffffffff8fffffafbafffffeg17/efffffeffag11/bffeffeffefff",
  "ffefffcfcfffff9g28/b9g35/dg29/bg10/bg129/6feg15/3bg23/3g22/afffffffefffffffffeg17/7g14",
  "3/dg19/affffff7ffffffffdfffff9fbg15/9fffffbff7g26/bffeg11/aff5ff3g14/7fffffaff3ff2ff2f",
  "fffffff9fffff8ffffffff2ffffffff9ffbff9g11/bfffffbffffffff2ffffffff3g13/e8ffffeeg15/df8",
  "fffffag17/bfffdfeg16/eg30/afffffbg134/e6eeffffffffbbafffffaaffafbg21/aef2g14/efe6ffffe",
  "g21/efffffag11/6fecfff7efffffffff6fefffffffffeffdffffffffeffeg20/effdfffffdg11/effffff",
  "ff77g10/7ffefffeffffdfeaffefeg15/e9aag14/8bfaffafbbg17/bfffffag14/bfbg15/9fbbfffdf9ff7",
  "ff9g21/dbfff3fb9g16/bfff3ffbg11/dff3ff9g20/bfffff3ffbfffffdg15/7g17/7g209/effffcfffffc",
  "feg10/beg11/bfffffffffdbffffefffffeg29/eg23/efbg126/ag20/afeg29/bg18/bg10/effffbffffff",
  "bfffffffffefffffffbffffeffff6fefffeeeg10/bffffbea3g14/bffbffffbbg17/bffafebg20/6fffff2",
  "fffffffff"]

/-- Packed bitset 66 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask66 : Nat := sunMask% [
  "204230004f302a623bfecfbcf44f30ffffff155131ffffff80e53820f0f422663626ff32fffffff04ff407",
  "447f804070faefff88dffaeeefba90ff3fffffff0f4f208fffaaff4f740f4121ff48200f4020ffffff0fe1",
  "21ffffff0f44203f7f330fcf20ff4f2f0f4c600f4f2fffccef8ffceaffffff5f582fa14fa0204ff0ffffff",
  "f24fb0755ff1a54fa0f44fa0ffffff31ffb1ffffff206fa0337fb3fffffff04faf6f4fe0204fa0f8cfafe8",
  "dffa377fb330ffaf106230bccfbf15f13bf24f301c51201fc02014f0f0ffffff98f9a87044f1f04420ffff",
  "fff0e820f44fa4f64460104020f8c8afffffff36632310582f88caf8915f3190422af24f3295df31c44068",
  "844520ffffff82ef20e440f08f44a4ef6f22fffffff04f248644e0ea6226faeaaf88dceaa6632291586g12",
  "1/66f6ff644ff62040faf36ff22f65f22442f22448f2fffffff0e1f2f050fa2a67f2226ff220e0f2f14ff6",
  "f644f230f0faffffffe8dcfa6667f63678ff44c6644fcf6546c46ff6ff76c4c564ffffff4cc464ffffff4f",
  "e5ef64c4f444c474eeef665fd575f4cffcf6f464f4c464feeeefdcdcfe66e77e74dc6f8cceac88cfa888cf",
  "aafaefbfbeebaa8fcaf88ec8fcffffff88e9acace8f8ddddfdffffffccccecf8cfac8edce8a8cfa8ffffff",
  "88dceeaeebaa98d8bf02c2a5ffffff02f82af6cf7406c16206c020cec8e9ffffff02e16122c0f002cf203f",
  "ff338ac8f8f2cf2406cf6f4ac020ffcfef8adcfaf7f33b56fcff00d2f289dfaf00f82af2df3244d56f04d1",
  "f255d577fffffff2f32320f0ff00d42222ff2240d022f0dff646d46208d022f8f8af88fdea26f32254dc6f",
  "fc4f64f04f30f04f2af24f30f44f26fffffff44f20fffffff0efaff06ff0f04f20f26f22ffffffff4f64f6",
  "4fe4f0cf2ff9dfffffdfeeff6f22f45f2f4457f4ffffff0051aff25fb22673a2ffffff8c51a0ffffff00f1",
  "a02273ff0f55e1227ff240f1a0f45fa40655e0fffffff8dbaf89dfff6f73a2545def844660904f20ffffff",
  "facfb9cf45658c4ff08ccca8fffffff2f520a044f0c444e4a26f22fffffff15f2c864460fffffffaeeef88",
  "deeab77733915f3fe26f62a26f6ff26f6affeffab77f73a66feaa66f62fffffff3ff73a2fff2a26ff3a26f",
  "62fffffff66f66a66f72fffffffaefefafffebef6f66b2ff6g121/51f371045f6000516af25f7024516004",
  "51f2265364ffffff88f9e860d1f0ffffff227f6200d160ff5fe426556f0ff160f8f9ffffffff2ff3e21059",
  "6ffecefff55f73f5517ff75f73ff4166f4406ffccafafffffff4e162f440fff66662feefeaf4c062fccfee",
  "fe4463f44062fcc8effcfceaf663fff4d87f55577f5f5f7fdfddfff77fffdd5f7f555dff77777g15/ddff5",
  "5577fffffff55d57ff55fff575d7ff5557ffddfffdddfff777fff755d7f026220ffffff1b713bfaef70ccf",
  "9a804e030c660a8ffffff00ef6f6464ff00662f226f2f0fe028f0ef2406646423f226f8e8bf88fcfa37733",
  "310f82f2a63f26e6f662a622bfaff332ff322aeefaa2e6222ffffffaaebaa2e62f22a66222a7f226ee666f",
  "aef362e6662fffffffbfbbffafffa2e63223a7b7f0febf40f6fa40f61aeff6fb44f63a40f61a44f65e4fff",
  "fff0fefa42ff1f40fe5f42fffa60ff1a4ff7fbf0f65ef0ff1a4ffe9af8ffdeeff63ae3f7bbf00c2a2204f2",
  "200402bffffff1555730441a2465422ffffff99f9bbeeccff226622bbffbb00e022f04ff6064462g13/9dd",
  "fbfffffff1582f115b31115f3111713ff75fb11df13155f133555575ffffff11f1b131f1f5915531337fb7",
  "d1d131f9dffd175571515131fbfbbfb9ddff77733b575d7fffffff915f3f9153g14/955f3ff7513fffffff",
  "91f17fb351ff91553ff77f7f91df3ff95f3f975d7f915f3fffffff99fdfff7f33f91f93f606620626f2240",
  "4faaff4f30444564c44464fd5531ffffff40e52060f4f0c0f4f0626fa2f0c520f04f24464e65404560ffff",
  "ffc8dceb666732515dff8ccaf9a8cfa9a8caaafaffb88ccba8accaa88ccaa8ffffff88eba8a8cbf888eff8",
  "eeefee98caa8f8cfaf8eceeaa8caa8fcceefffffffaeefbabbfaag121/2f4238ffffff6f446fff5f392f4f",
  "282f4f283f51bfffffff2fe1ef2fcff8afccaf2f7f2a6fc028ff5f2c2ff4687ff57dffebbffffdff2f632a",
  "3f5f2f4f46a06f4fa8fffffff24fb044f1a1f4d1a05450a0ffffff44e5a06440f04f44ec7f7fbb40c0a0f0",
  "4fa4c764e0c0f0a0f8c8afc8dceae66bb251f9af"]

/-- Packed bitset 67 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask67 : Nat := sunMask% [
  "4230004f3022623afacfb8f44f30ffffff155131ffffff00e13020f0f022663222ff32fffffff04ff40644",
  "7f004030faefbf88dffaaeebba10ff3fffffff0f4f208fffaaff4f740f4120ff40200f4020ffffff0fe120",
  "ffffff0f44203f7f330fcf20ff4f2f0f44600f4f2fffccef8fdceaffffff1f582f204fa0204ff0fffffff2",
  "4fb0355fb1244fa0f44fa0ffffff31ffb1ffffff204fa0337fb3fffffff04faf264fe0204fa0f8cfafa8df",
  "ea377fb330ffaf10422098cfaf11f13bf24f301441201f402014f0f0ffffff98e9a83040f0f04420ffffff",
  "f0c020f04f24f64460104020f8c8afffffff36632210582f88caf8915f3180402af24f30955f3184402084",
  "4020ffffff80ef20a040f08f4420af6f22fffffff04f24864460a26222faeaaf88dceaa6632290582g121/",
  "66f6ff644ff62040faf24ff22f41f22440f22440f2fffffff0e1f2f040f22266f2226ff220c0f2f04ff6f6",
  "44f220f0f2ffffffa8dcfa6667f63058ff44c6644fcf6444c46ef6ff7444c564ffffff44c464ffffff4fe5",
  "6f64c4f444c46466ef665fd575f4cff4f6f464f4c464feeeefccdcee66e76654dc6f88caa888cfa888cfaa",
  "faefbfaeebaa8fc8f88cc8f8ffffff88e9a8a8c8f8ddddfdffffffccccecf8cfac8ecce888cfa8ffffff88",
  "dceaaeebaa98d8af02c220ffffff02f02af6cf7406c12006c0208ec8a8ffffff02e12022c0f002cf203fff",
  "338ac8f8f2cf2406cf6f02c020ffcfaf8adceaf7f33356dcff00d2f288dfaf00d02af2df3244d56f04d0f2",
  "55d577fffffff2f32220d0ff00d42222ff2200d022f0dff606d46200d022f8d8af88dcea26f32254dc6ff4",
  "4f64f04f20f04f2af24f30f44f20fffffff44f20fffffff0ef2ff04ff0f04f20f26f22ffffffff4f64f64f",
  "60f04f2ff9dfbfffdfeaff6f22f05f2f4457e4ffffff0051aff25fb02673a2ffffff0451a0ffffff00f1a0",
  "2273ff0f55a0227ff200d1a0f05fa40655e0fffffff8d9af88ddef2f73a2545def804620804f20fffffffa",
  "cfb8cf4564844ff08ccca8fffffff0e520a044f0c44464a26f22fffffff04f24864460fffffffaeeaf88dc",
  "eab77733915d3fa26f62a26f6ff26f6afaeffab77f73a66f62a66f62ffffffb3ff73a2fff2a26ff2a26f62",
  "fffffff26f66a66f62fffffffaefefafffeaef6f66b27f6g121/11f371005f6000516af25f700451600451",
  "f0045160ffffff88f9e82051f0ffffff227f6200d160ff5f6406556f0ff160f8d9efffffff2f736210596f",
  "fccaeff55f73f5517bf75f73ff4162f4406ffcc8eafffffff4e162f440fff66662feefeaf4c062fccfeef6",
  "4462f44062fcc8effcdceaf663fff4586f55577f5f5f7fddddfff77f7f555f7f55557f77777g14/dddff55",
  "557fffffff55d57ff55f7f57557ff5557ffdddffddddff77777f555d7f006220ffffff11713bf26f308ce9",
  "a8046020046020ffffff00ef2f6464ff00642f226f2f0fe020f06f2406646022f222f8e8af88fcea377333",
  "10782f2a62f26e6f662a622afaff322ef322aeefaa2e6222ffffffaaebaa2a62f22a66222a6f226ee666fa",
  "6f262e6662fffffffbfbbffafeea2e63223a7a2f0f63f40f6fa40f61aeff6fb40f61a40f61a44f65e4ffff",
  "ff0fefa42ff1f40f65f42fffa60fe1a4ff7fbf0f65ef0ff1a4ffe9af8ffdeeff63a63f7baf004222004f22",
  "00402affffff155133044022044022ffffff99f9bbecccfe226622bbffbb00c022f04ff6064462g13/9ddf",
  "bfffffff0582f115331115f3111513ff35f3115f13115f131555575ffffff11f13131f1f1115531337f331",
  "1d131f9dfbd175571115131fbfbbf99ddfb377333555d7fffffff915f3f9151g14/955f3ff5513fffffff9",
  "1f13fb151ff91553ff77f7f91df3ff15f3f97557f915f3fffffff99ddffb7733f91f93f404620626f22404",
  "f2aff4f30444564444464f55531ffffff40e52060f4f040f4f0626f22f0c420f04f24464460404420fffff",
  "fc8dcea666722515dff88caf888cfa888caaafaffb88ccba88ccaa88ccaa8ffffff88eba8a8caf888cef8e",
  "eefee88caa8f8cfac8ecee888caa8fcceefffffffaeebaabafaag121/2f4228ffffff6f446eff5f392f4f2",
  "82f4f283f513fffffff2fe12f2f4ff8afccaf2f6f2a2fc028ff4f2c2ff4687ff57dffeaafffddff2f632a3",
  "f5f2f4f42a04f4fa0fffffff24fb044f1a0f440a04440a0ffffff40e1a06040f04f44e47f7fb340c0a0f04",
  "fa44644e040f0a0f8c8afc8dcea6663a250f8af"]

/-- Packed bitset 68 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask68 : Nat := sunMask% [
  "fccffdg13/ecfffffeg26/dg13/eg23/eeg17/eg15/6fffe5ffffffff4g11/edfdffefefffffffeffdfdg1",
  "2/7f7fffffffefffffffeffff5fffffffffdg14/7f7ffffdcfedeffff5fffffff75ffffffffdefcfe5fe6f",
  "efffffff7ffff5ffffff757ffd7f7g15/effffff6ffe7fffffffcdfff777ff77fffefddf7f7fffffff5fdf",
  "fffcffffcddefdff6effeg10/dg10/7f555fffffffffcffeg14/7fff7g13/66ff7ff7eeg241/7effffefff",
  "fff7f7ffffffffefefff7fefffffeg11/e7f7f7f6fffffffffeeg18/7f7feg11/efffff66ff77f7fff5ccf",
  "ffcffffffffdfff6ffffefeg10/eeg15/7fffff77f7ffeeeg18/7fff6eg10/dddg11/effddeffddfffedff",
  "dffffeeffffeefefefeffffeg10/efefffedfffdfddffdg18/cffffdg13/cdfefeeefeffffffffecfedg19",
  "/ecdef5ff5eg13/cfedfd77fff577g10/deg17/eg12/dfffffffff7fffff7ef6f7ffffeff5fdfffedffffd",
  "fdeg22/7f775f6ff77f7ff7ffffffcffefffffffdffdfffeffe7fffdfffcffefffffef7fffeffc5fe5ffff",
  "fffdfffffefffffeffeffffffffe6fefffffffffeffffffff7ff7ffffeg21/5feefefffffffffdfefff6fe",
  "7ff7feffcdffdfffffffdddfffffffffeffeffffffffeffeg22/dfdfefffffdg13/dfdffffffffdg22/ece",
  "efffffeffffffffecfffffefefffcg29/ddg40/dfeg14/e7fefefffefff7g19/eg19/e7g10/eg22/7g16/e",
  "fef7feg127/5df7ff5ffff7g13/dddff5fd5g14/dfffff75f5f7ffffff7g20/5fffff7g14/7ffff77fffff",
  "fecffffffff7f75ffff75fffffdfffffcfeg15/effff5g11/eeg22/7fff7ffdffffcffeff66g24/dffffff",
  "fffdffffdffdg23/dff7ff7ffffffffdg11/dffdfffff7fffffffffdg16/5ffff5ffffffff75g11/dff7ff",
  "7f5g18/75f5ff757g21/dff5f5fff7f7fffdfffdfdff777ff77g130/7g20/efefffffffff6fefffffffffe",
  "ff5fff5f5fff5fdg10/eg10/dfffff7e7fffdg16/7g13/eff5dg10/dddffffffefffffeg10/dfffffcfff7",
  "g11/dffeg40/eefffdffd7fffffff7g12/dg10/7fffffffff5ff5fffffdffff57fdff7g18/5g16/ddffff7",
  "fff7g11/dffffff777g32/dffdfff7f5fff575g41/dfff7g11/e66fffffffffd5fffff6ffffccdffffccfd",
  "g15/dfdf7f6fffffffffefffffcg15/df7e7fffffffffcdcfff66fffff7fffddffffeg18/deg11/effffff",
  "fffdg24/dg10/cfffffffeg15/eg155/efefffefeg21/eg11/eg43/efffffffff7ffeefffffeffffffff6f",
  "ffffeffeffffffffeffefffffffefffff6ffff77fffff7ffffffeg29/efeefeffff7ffffef"]

/-- Packed bitset 69 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask69 : Nat := sunMask% [
  "g67/eg42/eg41/efffffefefffffffeg27/efffffffeg65/efefeffeefeg43/efffffffffeg62/eg38/eg3",
  "2/eeg287/eg29/eg41/eg139/eg26/eg12/eg33/eg69/eg13/efeg22/eg119/eg84/eg11/eg41/eg17/eg2",
  "83/eg19/eg57/eg279/efeg15/eg17/eg41/eg407/efefffffffffeg25/eg476/eg31/effffeg93/efffff",
  "ffeg277/eg26/effeg32/eg46/"]

/-- Packed bitset 70 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask70 : Nat := sunMask% [
  "g126/efffedg54/7f7fffffffefffffffeffff7g24/7f7ffffffffdfffff5g23/7g17/7ffffffff7ffdff7",
  "g25/e7ffffffffdfffff7ff7ffffefdff7g11/dg14/dff7g28/55g12/eg18/7g14/6ff7ff7feg241/7g29/",
  "7g19/e7f7fff7g31/7g24/7f7fffffffffdg47/7g37/eg11/dg15/dffffddfffedg38/efffeffffdffdffd",
  "g87/7g20/7g65/7ff7ffffffeffffdg38/7ffffffff7g12/eg37/7g10/dg53/7g29/7ffeg11/dfffff6ff7",
  "ff7fffffdg11/ddg47/dg34/dg143/7fffffffefff7g51/eg22/7g20/7feg127/5ff7g26/5ff5g20/7g11/",
  "7g26/7g20/7g16/7g56/eg26/7g14/6g24/dg14/dffdg23/dfffff7ffffffffdg20/7g26/5ffffdfffffff",
  "f7g20/5g18/7fffffff7g26/7fffff7g12/7f7ff77g175/effffff5f5fffffdg10/eg17/e7fffdg16/7g12",
  "9/7g41/7g13/7fffff7g35/ddffff7fff7g11/dffffffff7g41/5fffff7g58/7g11/5g20/dg56/eg11/dcf",
  "fff6fffffffffdg91/eg277/eg48/7g58/ef"]

/-- Packed bitset 71 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask71 : Nat := sunMask% [
  "g53/dg13/eg23/eeg17/eg20/7g20/efffffffefffffffeg17/7f7fffffffeg37/7f7fffffefeffffff7g1",
  "8/efefe7fe6fefffffff7ffff7ffffff777fff7f7g22/7fff7g12/77ffff7fffffddf7f7fffffff5fdg32/",
  "dg12/777fffffffffcffeg14/7fff7g13/6efffff7feg241/7g29/7fffffffeg11/eg63/7f7g123/dfeffd",
  "ffffedg18/efeffffeg10/efeffffdfffdfddg43/eg43/7ff7g26/77g52/7fffff7ef6f7fffffff5fdg39/",
  "dffff77ffff7ffffffcg25/dg14/7fffffffdff5g32/eg50/7ffeg11/dfffffeg10/edffdg31/effeg26/e",
  "g30/dg145/eg29/eg19/eg11/eg22/7g18/efffeg127/5df7g26/5ff7g14/dffffffdfdffffffff7g20/7f",
  "ffff7g20/7g16/7g20/cg35/eg26/7ffdfffffffeg28/dg14/dffdg23/dff7ff7ffffffffdg20/7g26/5ff",
  "ff5ffffffff77g14/7ffff5g21/dff757g30/7f7g12/7fffff7g163/efefffffffffeff5fffdfdfff5g12/",
  "eg16/7fffffdg16/7g125/dffdffffffff7g23/7fffffffff5ff5fffffdffff5fffff7g36/dffffffff7g1",
  "8/7f7g32/dffdg53/dfff7g12/6efffffffffd5g17/cdfdg15/dfdg19/cg18/eg11/dcfff6efffff7fffdd",
  "g90/eg15/eg241/efffffffff7ffeefffffeg26/effeg19/7g12/eg32/efefffffffffef"]

/-- Packed bitset 72 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask72 : Nat := sunMask% [
  "g168/eg27/efffffffeg41/eg77/efffffffffeg23/eg21/eg55/eg41/eg291/eg161/eg37/efffffffffe",
  "g29/eg61/eg55/efeg79/eg65/eg17/eg117/efeg17/efffffeg247/eg105/eg315/eg461/eg25/eg423/e",
  "g191/eg385/ef"]

/-- Packed bitset 73 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask73 : Nat := sunMask% [
  "g126/effffcefffeg49/7ffff7efffefffffff6fffefdg23/5g13/6ff4g41/7ffffffff7ff4ff7ff7g14/5",
  "ffffffffcffffffffdffeff7ff7fffffffff7ffffeffffff5g14/dfd5f7g26/54f5g26/eefcfffdg10/6ff",
  "fff7g243/6ff7ffffffff7f55g16/d7g16/e7f6g11/6g38/dfffffffff7f7dffdff6ff5feffdffcfeg31/7",
  "g14/6ffffffffdg15/efffeffdffffffffdfffefeffe7fdfefcfffefcffffcg18/dg22/effffffffdffdg2",
  "0/dg21/effffedfdffffffeeg10/eeg75/eeg11/eg14/eff6ffcfffffeffeeg13/dff5f7g17/7ffffffffd",
  "5f6efffe6ffffefffffffefdfefeffeg12/eefffff6dfdfffffffefff6ff4ff4feg45/5ff4ffffe7g14/4g",
  "17/dffeff6fe6ffffeg121/eff6eg57/defeg38/dfffff7ff7ff5g11/6fffff6feg45/7fffef7feeg34/ef",
  "ef6feeffffeg121/5ff7g10/77g14/5fd5f7g30/7ffff7dg11/7f7fffdffffdg17/77f5dg10/7fffff7g47",
  "/7fffffefeg15/6feg17/efff6fffffffff5ff7ffff7fffffdg15/dfddg29/7ffffffffdg11/7f7g11/dg1",
  "5/7f7g15/7f77g19/7g12/efeg11/7eg26/effefeg11/e7f7ff77ffeefffffff6f6ff6ef66eg45/76f66f7",
  "ffeefffefffffff6f6feg19/efefef7fffff6g11/6f65eg31/efeffeg12/6fffefefffefffffffefffefcf",
  "fffcfffdfffffdffffffff7f7g123/5fffff7f7fff7ffdg46/7dfd7f7fffdg17/dffffdffffffffddffff7",
  "fffff7fffffffffdfffffff77g46/75g26/dg23/dg125/dg13/ceg52/efffdg13/cfffffeeg16/effffffe",
  "g125/7g10/66eg33/e7g11/effffffeeffffeg11/eg23/efff7feffff7efff6ffeg20/d5g16/eff7ffffff",
  "ff5dfcff7g17/efeffffffdffdfffffffeeg10/ef"]

/-- Packed bitset 74 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask74 : Nat := sunMask% [
  "g126/effffcg54/7g47/7g13/6ff4g41/7ffffffff7ff4ff7g17/dffffffffcffffffffdffefffff7fffff",
  "ffff7ffffeffffff5g14/dff7g28/5ff5g29/dfffdg16/7g243/6ff7g28/dg17/e7f6g50/dfffffffff7f7",
  "fffdffeff5fefffffdfeg31/7g23/dg19/eg11/dfffffffff7fffefcfffefcffffcg18/dg22/effffffffd",
  "ffdg47/edfdg126/effdffffffffeeg36/7g11/7ffffe7g34/eeffffffdfdfffffffefff6ff4ff5feg48/4",
  "ffffe7g14/eg17/dffeffffe6ffffeg124/6eg57/dg53/5g11/6fffff6feg101/eg121/5ff7g26/5fd5g32",
  "/7fffffdg22/dg17/77f5dg10/7fffff7g47/7fffffefeg35/eg21/7fffffdg15/dfddg38/dg43/7g129/7",
  "f7ff7ff67eg45/7ff66f7ffeg14/eg25/ef7g19/edeg33/effeg16/efffffeg18/efffdfffffdg10/7g129",
  "/7f7g53/7fff7f7fffdg31/ddg20/dfffffff77g46/7g51/dg125/dg13/cg57/dg13/cfffffeeg23/eg136",
  "/eeg55/eg52/eg48/7g11/cg29/dg10/eeg10/ef"]

/-- Packed bitset 75 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask75 : Nat := sunMask% [
  "g131/dg60/eg58/dg53/dg89/7g29/5g29/eg264/6g64/6g60/dffffdffffeg31/7g23/dg40/effffffcff",
  "fefcffffdg18/dg34/dg47/eg126/efffffcfffffefffeg13/dffff7g29/7effff6g34/eeg16/effffffdg",
  "53/4fffff7g35/effffe6ffffeg121/efffeg131/eg101/eg121/5g65/7fffffdg11/7g28/7g378/efffeg",
  "48/66ffffeefffeg35/efffffff6g11/6fffeg31/effffeg12/7fffffeg22/eg144/7g11/7g53/7g293/dg",
  "71/dg291/eg60/eg40/eeg12/"]

/-- Packed bitset 76 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask76 : Nat := sunMask% [
  "g131/dffffeg55/eg17/dg37/6ffcg53/dg20/5g36/7ffffeffffff5g14/dfd7g28/dff5g29/cfffdg10/6",
  "fffff7g243/6ff7g28/d7g16/e7g52/dg11/7fffffffffdfeffdffdfeg31/7g23/dg19/effdffffffffdff",
  "fefeffeffdfffefffefcffffcg18/dg22/effffffffdffdg20/dg29/dg123/efffffcfffffffffeg13/dff",
  "ff7g29/7effff6g14/dg19/eefffff6g14/effcffdg50/4fffff7g14/dg20/effeff6g188/dg41/dfffff7",
  "fffff5g11/6fffff6feg93/7fffffffeg121/5ff7g10/77g16/ddg38/dg11/7f7g26/7ff7dg70/efeg35/e",
  "g21/7fffffdg17/ddg64/dg17/7g17/77g19/7g54/effefeg11/e7ffff7fffeeg15/66eg48/6effffeg36/",
  "efefeg21/67eg33/effeg16/eg24/eg20/7g123/5g64/dg38/ddg28/7g225/dg13/ceg52/efffdg19/eeg1",
  "6/effffffeg172/eg19/eeg40/efffffeffff7effffffeg41/7g11/cg29/dg10/eeg10/ef"]

/-- Packed bitset 77 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask77 : Nat := sunMask% [
  "g126/effffdg59/7eg58/dg53/4g47/7g41/7g29/5g29/eg264/6g125/5ffffdg36/7g23/dg40/effffffc",
  "fffefcffffdg18/dg34/dg47/eg10/eg121/dfffffffffeg36/7g11/6fffff7g34/eeg16/effffffdffffe",
  "g48/4ffffe7g35/effffe6ffffeg125/eg131/eg53/eeg34/efffffeeffffeg121/5g29/dg35/7fffffdg1",
  "1/7g28/7g76/eg35/eg85/dg11/7g161/7fffffffffeg48/66ffffeg40/efffffff6g15/eg36/eg12/6fff",
  "efefffeg169/7g59/7fffffdg287/dg71/dg238/eg52/eg60/cg40/eeg10/ef"]

/-- Packed bitset 78 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask78 : Nat := sunMask% [
  "g132/effffeg14/efecffffe6g11/dffffffefeffd7f7fffffefecffefefffffff6f6fffffffffeffffeff",
  "ffff7f7fffedffecf74ff4g12/7fffffe54fe4f54fe6ffffff75fff5ffffff656ff4777ff7fffffff54fef",
  "ffffe6f5fff4ffffffeddffe777ff77g10/dffefffd7f5g10/77efdfc6eg13/dffffff74ff5f746f4fffff",
  "fffefecff4ff5f7fff6d755f4fffdfffffffff76fffff7eeffddffcff5ffddd4ffeg19/dcff6g12/ed4ff4",
  "cfcff5ef6ff6ffffffffeffeffffffef6ff6ffffffefffffeffff6ff5g123/eg23/6f67fff54ff6f56ff6f",
  "ffffff5e5f6f55g11/6ff6fdeffeff5ff7f7f7f7fdfdfeffffffedddfeffffff7f7g11/cfff4fdfeffffff",
  "fefefeffffffffdcfefffffff5fefff6fffff45ffffefefefffdffff5cg10/5cg10/ddfffefefff7fdfefe",
  "fdfecffefecg14/efefcfcffcffcffeffffffcdeffcedeffcdddffdffffffffefeefddfecffffeeg12/cfd",
  "fffffffffdg10/dfffffff7fdg15/7d5g15/7fdf5f7dff5f7g15/df7dff5f7ffffffd5ffffdfffffddg14/",
  "cfdfffffdfefcfffefffffffefffefcffff6ffdff7g12/efffffcffff7efffe6ffffeeffdffefffff7ffdf",
  "f7g16/e6dfdfeffddffdf7cff4f5dffefffffff7eg10/5cff6fffffff5effff7eff7f5fff4f7fff6g11/cf",
  "ffffef5cg14/effeff6ffdfffcdfffeffffffd5f5ffffffffe7g11/dfff7ffffffe7f7f6e7ffffcff5f7ef",
  "fffffdfffff5fffff7fdf6g12/cdffffeffff6dffdg122/efffffff6feg14/77ffff76feef77g10/7g10/e",
  "feg16/76feef7g24/7fffffffeg121/ddfffdffffff4555eeffffff6777ff4557ffffffeeffffffcdfdfc6",
  "5dff4ffffff67ffe6dddffdff7ffff7f5eg23/e65f5dg10/5ff7f55g11/7ffff54ffffdcffefffffff5fff",
  "ff54ffffffff6ffefeefddffffdcfeefffffff54ff6ffdffffdffeeg20/5fffdfddg10/7fffddddfff7g18",
  "/dfff5557ffffffffdfdffff55ffffffdfff555fffffffffddg11/7fffcffeecffffff5f75ffffffffefff",
  "ff45eff4ffefeeg12/65efff4f66g15/5eff6f7f4e66ff6f6fffdffcdfffe7f7ff77ffeeg13/ef66efffff",
  "ff6ff7efefefeeff6fefffffffefeffe6ffff66f6ef66f7feeffffffffeff6ffffeeg18/efefef7g13/7ff",
  "5ffedeeffffffff67efffffffff6fe7ffffffffeff4fffff4ffe7f4ffffeffffffcff7ffffffdeffffff6f",
  "ffdfffffdffff7fffff7ffffddeeeffffeeedcfeg13/edcdeeffdfeefffffffdffffefcfffefeefeg10/ee",
  "ffcffeg32/ddefdfdffdff7fff7g11/7fffffdffdffff5fffffffff5ffdfd7ffffddf5dfd7f7fffdfdffdf",
  "fdffdffffff5f5dfdffffffffddff7f7fff5ffdg15/777g16/7ffff77fffffffffd5f5fffffffff777fff7",
  "7g16/7fdffdf7fffffffffdffdfff7ffffdg10/ef76ffff54ffefffffff76ffff54ffcg13/5fffcf5fffcf",
  "ffffff7fffefdfffcf5cffff7fffff54ffcfffffffddffff76fffff5fffdddefffffffffdcg22/dg17/dff",
  "ffdfefffffefffddcfffffcffffffeffffceffffdg11/effffffeg127/eg20/efefffefeeg14/efffffeff",
  "effeeffffffeeffefeeffffeefffeeeg20/efeeffffeffffeefffffeg14/7fffff7ffe4fffff6g11/5f7ff",
  "f4fffcfcg13/7ffe4f7fce6g16/eef7fff6fffdef"]

/-- Packed bitset 79 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask79 : Nat := sunMask% [
  "g152/efedffffeg12/dg12/7f7fffffffeg47/effffff7g23/7ff6fefffffff7ffff7ffffff777fff777g2",
  "2/7fff7g12/777ff77g18/7f5g12/efdff6eg13/dg12/757g12/eg12/7f7fff7g13/76fffff7feg486/dff",
  "ffedg14/efefefefffffcfffffffffefefffedfffdfddg39/cfdfffffffffdg10/dfffffff7fdg16/d5g17",
  "/dfdfffffff7g31/7g10/dg53/dg75/dfdffffddffdfffff5fdg24/cg10/dg42/eg17/eff7ffffffdg23/e",
  "g23/eg17/eg183/eg21/efeg75/7g129/dg29/5fd7g14/dg17/77ffffdg14/7g25/77fdg14/7g20/cg16/d",
  "fffffdg12/effffdg32/eg28/dg14/dffdg26/7ff7ffffffffdg20/7g26/dffffdffffffff75g14/7ffff5",
  "g24/7f7g30/7f7ffffffdfffff7f7ff77g20/7g14/efffefffefefffffffefefffefffff7g47/efefef7g1",
  "6/5g14/efefffffffff6fefffffffffeff5fffffdfff7g31/7g20/7g125/dffdg32/5fffffffff5ffdg10/",
  "5fffff7fffdg31/ddffff7fff5g18/7f7g32/ddfdg15/7g34/dffdfff7ffffdg18/55g11/efffffcffdg13",
  "/dfffdg13/7fffffdg17/7eg11/dffff76fffff5fffdfdg11/dg57/dg19/eg173/eg83/eg12/eefffffeg2",
  "3/e7g70/effffff7ffffef"]

/-- Packed bitset 80 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask80 : Nat := sunMask% [
  "g196/eg37/7g10/cff6ffcg20/dg29/7ffeg29/cg32/effffff5g14/dfd7g28/56f6g29/cfffdg10/6ffff",
  "f7eeg241/eg25/efffffdg17/e7f6g20/eg29/ddffffffff7f7g11/efffffdfefffffffeg49/dg17/eg11/",
  "dfffefefff7fdfffefffecfffffcg18/dg22/effffffffdg41/dfffffffffdg125/cg15/efffffffefffff",
  "dffff7g29/7efffe6ffffeg36/6dfdfeffffffdffeff4ffdffeffffffffeg38/6fffff6g17/effeg14/eff",
  "eff6ffdfffdg62/dg184/6feg99/7fffffffeg121/dffffdffffffff5g15/5fdg38/7dfdg38/7ff5g11/7f",
  "ffff7g53/efeg57/7fffffddg14/dfddg29/7ffffffffdg14/dg28/7fffeffeeeffffffff77ffffffffeg1",
  "0/7g26/7eg24/eeeffffeg11/e7f7ff77ffeeg15/66efffffffeg37/7ef6effffeg16/eeg18/efefef7g19",
  "/efeg33/effeg16/eg24/eg20/7g123/dfffffff7g21/dffdg28/7fffffffffdg32/dffff7g23/77g35/7g",
  "10/7g27/dg23/dg125/dg13/cg53/efffdfeg17/eg17/effffffeg127/eg20/eg23/eg12/effffffeeg40/",
  "eg11/efffffeg42/7fffffffffdfeg21/deeg17/eg10/ef"]

/-- Packed bitset 81 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask81 : Nat := sunMask% [
  "g132/eg28/7g18/eg29/eg36/77g22/7ffffff6g10/7g11/77ffff77g10/76feg26/77g17/efffdff5g10/",
  "7fefdff7g14/dg13/46f7g44/6fffff7feffdfffdff5ffddf5g41/5ff5cfcff7ef6ff7ffffffffefffffff",
  "ffefefffffffffefffffefffffff5g147/7f6ffff7dff7ff6ff7fffffff7eff7f75g11/6ff7ffffffff5ff",
  "7g20/dfffffffff7f7g128/dffefedg14/efeffffffdffefffffffffcdeffdefeffdfdg12/efeffdffedff",
  "ffeg13/cg11/dg18/7fdg15/7dg18/dfffffffff7g18/dg23/ddg14/dfffffffdfffeg11/efffffdffff7g",
  "18/efffffeffff7effff7ffffffffdg32/7dfdffffdfffdf7cff5f5g11/7g12/cff7fffffffdeffff7eff7",
  "fdfff7f7fff7g11/dffffffffeg17/eff7ffffffddg22/eg23/eg14/dffeffffffdfffffdg22/ddg144/6f",
  "eg14/77g35/eg47/7fffffffeg126/dffffffffdfeffffffff7fffff7dg20/df7dff5fffffff7ffffffdff",
  "dff7fffffffeg23/e7ff5g11/7ff7g14/7ffffdffffffeg10/5fffff76ffffffff7ffeffffdfffffdg23/d",
  "g31/dg14/ddfdg26/57f7ffffffffdffffff5g23/dg19/eefffffffdffdffffffffefffffddfffdffeg15/",
  "efffffcfeeg16/efffffffefeffffffffdffcg15/eg13/efe6efffffff6fffefffffffffefffffffffefef",
  "ff6fffff6feef7g14/eff7ffffeg19/efefef7g13/7ffdffefefffffffff6fefffffffff6g11/effdfffff",
  "dg17/dff7g29/7fffff7ffffdfeefffffefefefeg14/dddg15/dffffefefffefeeg12/efffcg35/dfefdff",
  "ffdff7g21/dffdffff7g15/7fffffdf7fffff7fffdffffdfffffdg21/dff7f7g22/7f7g32/d5g17/7g34/d",
  "ffffff7ffffdg12/76ffff76g16/7g17/7fffff7g11/7g24/eg23/7fffdg13/cg47/efffffefffdfefffff",
  "cg11/eg17/eg155/efeg33/eeg10/efefffffefffffeg21/efeg10/effffffeg14/7fffffffff7fffff7g1",
  "3/7fff7fffeg18/eg26/7ffffffffef"]

/-- Packed bitset 82 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask82 : Nat := sunMask% [
  "g186/7fffffffffeg37/7g10/dfffff5g20/7ff7g17/7ffffffff7ffdff7g20/7fffffdffffffffdfffff7",
  "ff7g21/5g14/dff7g28/56g12/eg33/6fffff7feg273/5g17/e7f7g33/7f7g14/dfffffffff7f7g17/dg77",
  "/eg11/dfffefefff7fffeffffffdffffedg18/dfdg15/efeg11/dffdg48/dg135/eg65/eg37/dfdfffffff",
  "fdfffff5g53/dg26/eg17/eff7ffdfffdg47/eg14/dffeg183/eg21/7g77/7fffffffeg121/dffffdg24/5",
  "f57g32/7fffffdg14/5g25/77f5g17/7g53/eg37/eg27/ddg14/dfddg29/7ffffffffdg14/dg28/7g17/77",
  "g19/7g26/7g26/7g18/7f7ff77g19/77g46/7effff7g39/efefef7g55/eg36/dg11/dg16/7g185/7ffd7f7",
  "fffdg31/ddffff7g24/7g47/7g50/dg19/7g17/7g59/effdg14/6fffffffffdfdg11/dg57/dg19/eeg270/",
  "efffffeg95/eg11/ef"]

/-- Packed bitset 83 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask83 : Nat := sunMask% [
  "g23/dffdffdg65/dffffffffdfffffffffdg11/efffedffffffff5ff5g24/eg17/7f7ff7efffefffffffeg",
  "13/dg15/7f5ffffffffdfffff5ffffffff5ff5fffffdfffff7g17/7ffffffff7ff5ff7g17/efffff7fe5ff",
  "ffffffdffffffff7ffffefdg19/cffdffdffdfffff5g26/5ffdg26/7ff5g17/7df5g243/7g13/7g15/7fdg",
  "17/eg21/eg31/dfffffffff7f7fff5fdfffdg19/dg21/7g43/eg11/dg15/dfeffdcfffedffffffffefffff",
  "ffffdfdffdg14/eg11/dffdg40/efffffefdfdfffffffeg43/efeg21/eg19/efeg25/7fffffdfffeg12/7f",
  "fdg26/7g11/7ffffefffffeg17/eg11/efffffff5fdfffffffedfffff5ff5ffffffff7g41/7ff6fe7g14/e",
  "fffffffefffdfffffdfffffffe7ff5feg21/dg77/dfffffdg11/dfffff4feg15/cg41/dg53/5fffff7fefe",
  "fffefff7g38/7g12/ef7fe7g34/efffffefffffeg121/5g22/7ffdffd5fdg33/7f7ff7dg22/5g17/77f7ff",
  "fffeg11/7g47/7fffffefefffffeg15/7g13/eg27/dfffff7fffffdfff5g41/dg19/7g21/7f7g243/7ffff",
  "dg14/efffffffff7g17/efeg14/d6fffefefffeg29/efffffff7f7g125/7fff7g41/7g13/7fffff7fffdg3",
  "1/dfffffffff5g11/dfffffff7g47/7fffffffffdg19/7g21/dfffffff7ffffffff7ff7fffff7ff5g11/5g",
  "17/7g14/7ff7g41/7ffffffdg71/dg13/eg155/eg20/dfffffdfffffdg30/efffffeg22/dg28/effffffdg",
  "11/7g29/7g11/dg29/5g10/eg11/ef"]

/-- Packed bitset 84 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask84 : Nat := sunMask% [
  "g126/efffeg37/eg27/efffffffeg129/eg435/eg161/eg33/eg13/eg29/eg61/eg55/efeg79/eg65/eg17",
  "/eg137/efffffeg141/eg105/efffeg55/eg45/eg315/eg461/eg25/eg609/eg219/eg171/ef"]

/-- Packed bitset 85 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask85 : Nat := sunMask% [
  "g126/effffdg11/5g47/7eg58/5g11/5g38/7ff5ff7g25/eg18/7ffffeg24/dg11/7g26/5ffdg48/df5g24",
  "3/7g13/7g15/7g19/eg21/eg41/7f7fffdfffffdg41/7g43/eg27/dfffffcffffdg18/dg31/dffdg40/eff",
  "fffefdfdfffffffeg43/eg23/eg21/eg25/7fffffdg16/7g29/7g11/7ffffeg35/eg17/effffff5ff5ffff",
  "ffff7g41/7ffffe7g26/dg13/e7ffffeg125/eg57/dg53/5fffffffffefffffff7g51/ef7fe7g34/efffff",
  "efffffeg255/7g47/7fffffefeg35/eg27/dg15/dg41/dg41/7f7g243/7g19/eg29/eg15/6fffefefffeg2",
  "9/efffffff7f7g129/7g55/7fffff7fffdg53/dfffffff7g297/dg13/eg225/eg51/effffffdg53/dg40/e",
  "g11/ef"]

/-- Packed bitset 86 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask86 : Nat := sunMask% [
  "g126/efffedg54/7fffffffffefffffffeg29/7g16/5g23/7g17/7ffffffff7ffdff7g25/edffffffffdff",
  "ffffff7ffffefdg61/5g50/7ff7g243/7g29/7fdg17/eg53/dfffffffff7f7fff5fdfffdg85/eg11/dg15/",
  "dfffffcfffedg18/dg31/dffdg40/efffffeg127/7fffffdfffeg12/7g29/7g52/efffffff7g16/5g11/7g",
  "62/eg17/dfffffffe7ff7feg99/dg23/dg17/eg41/dg53/7fffff7fffefffefff7g51/eg39/efffffeg127",
  "/5g29/5g35/7fffffdg41/7g19/7g53/eg37/eg27/dg15/dg41/dg43/7g293/eg14/dg10/eg39/7g125/7f",
  "ff7g55/7fffff7fffdg31/dg21/dfffffff7g47/7g59/7g11/7g105/dg71/dg13/eg284/dg41/7g11/dg29",
  "/dg10/eg11/ef"]

/-- Packed bitset 87 in the quad geo6r02neg x certificate. -/
noncomputable def certificateQuadGeo6R02NegXMask87 : Nat := sunMask% [
  "g126/eg16/7g44/7ff7eg43/7g14/7g11/7g38/7fffff7g25/eg18/7g41/7g26/7g53/7g243/7g13/7g15/",
  "7g19/eg21/eg41/7f7g51/7g43/eg33/eg99/efffffeg55/eg23/eg21/eg48/7g29/7g16/eg23/eg11/eg2",
  "4/7ff7ffffffff7g47/7g40/e7ffffeg237/7fffffffffefffffff7g51/ef7fe7g34/efffffeg261/7g53/",
  "efefffffeg29/eg127/7f7g243/7g19/efffffffff7g17/efeg15/6fffffeg41/7f7g129/7g55/7fffff7g",
  "65/7g116/7ff7ffffffff7g11/7g17/7g17/7g134/eg219/efffffeg70/7g29/7g52/eg11/ef"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R02NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R02NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R02NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R02NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R02NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R02NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R02NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R02NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R02NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R02NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R02NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R02NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R02NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R02NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R02NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R02NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R02NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R02NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R02NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R02NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R02NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R02NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R02NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R02NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R02NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R02NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R02NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R02NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R02NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R02NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R02NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R02NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R02NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R02NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R02NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R02NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R02NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R02NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R02NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R02NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R02NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R02NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R02NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R02NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R02NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R02NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R02NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R02NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R02NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R02NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R02NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R02NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R02NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R02NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R02NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R02NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R02NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R02NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R02NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R02NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R02NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R02NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R02NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R02NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R02NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R02NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R02NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R02NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R02NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R02NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R02NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R02NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R02NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R02NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R02NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R02NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R02NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R02NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R02NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R02NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R02NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R02NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R02NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R02NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R02NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R02NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R02NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R02NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [27450, 82023, 40776, 63111, 126984, 29840, 54822, 54835, 164265, 131331, 9263, 9269, 284,
    48162, 100721, 136890, 104120, 48187, 152977, 33548, 9379, 242776, 9329, 31570, 22579, 31024,
    83110, 27523, 48226, 164299, 103407, 27623, 111937, 27764, 426, 49599, 75754, 27604, 225987,
    117780, 134058, 222175, 38402, 226012, 158966, 160906, 155093, 226089, 214995, 9749, 226058,
    63687, 9661, 230635, 9664, 41051, 114077, 270194, 91528, 158954, 88859, 226021, 63566, 63901,
    91647, 52768, 226145, 1546, 2143, 22957, 134604, 55162, 80397, 28365, 82334, 80431, 221485,
    252578, 1248, 170304, 56000, 83337, 241169, 82318, 104772, 202461, 76247, 247037, 266023,
    315092, 870, 294843, 48350, 163423, 226106, 55305, 38613, 91674, 76452, 176351, 183190,
    184642, 226112, 30329, 173182, 226143, 302540, 262667, 55748, 49657, 144695, 184595, 34511,
    103967, 30082, 257550, 10409, 1335, 226166, 120407, 41380, 88940, 181377, 10815, 76678, 23620,
    114129, 252449, 63887, 51296, 100963, 48466, 41282, 219553, 100260, 31804, 170976, 38927,
    55650, 23147, 223573, 285133, 55928, 28049, 146802, 155509, 28136, 109696, 173243, 160930,
    104369, 130288, 223590, 92708, 215693, 287110, 203674, 258721, 83707, 30348, 165146, 165997,
    100300, 3386, 184177, 170637, 56761, 102616, 288939, 92734, 41471, 165347, 101525, 261287,
    137682, 152754, 42171, 241666, 190197, 173765, 134666, 197836, 226528, 215491, 48431, 195300,
    226559, 165008, 2097, 252829, 290788, 155560, 132257, 34558, 188976, 87418, 57017, 57029,
    25308, 188704, 53380, 166290, 112301, 100946, 226298, 164823, 35893, 82518, 155823, 252798,
    160610, 221547, 114352, 119111, 164903, 315117, 165256, 165264, 3331, 155718, 80864, 238208,
    28198, 11600, 185250, 185275, 195325, 143137, 170656, 297630, 226361, 51762, 121373, 51786,
    251736, 165399, 109829, 147773, 206614, 315123, 122000, 25403, 201694, 54473, 224105, 42621,
    129661, 42683, 191983, 13631, 12709, 51580, 24102, 226490, 30273, 77761, 226719, 4215, 91148,
    90361, 115541, 12921, 85726, 24189, 81625, 315137, 105100, 219974, 100281, 93574, 294855,
    265346, 31840, 226316, 162514, 78156, 65910, 2618, 41695, 11260, 65500, 165462, 39310, 121958,
    57892, 38682, 243153, 284194, 37388, 77497, 15284, 206447, 286877, 164053, 241343, 58151,
    88486, 159462, 195452, 4538, 243613, 57361, 122308, 68531, 54656, 32427, 221795, 253406,
    163616, 119197, 67880, 93897, 223626, 28308, 166358, 138647, 271214, 262349, 3926, 122397,
    112812, 48808, 41871, 121730, 54187, 112816, 216197, 91130, 146025, 24081, 145569, 249387,
    4082, 122464, 67051, 29245, 166434, 278622, 13738, 93989, 100058, 256942, 14888, 85496, 67211,
    123159, 315159, 165049, 226696, 172844, 315175, 112493, 181825, 15065, 128626, 145588, 148248,
    211846, 181898, 12974, 4349, 14179, 219731, 2217, 35738, 197712, 226282, 78005, 65731, 137507,
    83839, 57108, 315197, 98858, 13143, 215738, 226761, 226777, 112419, 263266, 122109, 226810,
    258743, 66657, 39019, 92976, 115071, 203773, 122916, 39402, 111204, 110029, 189077, 66703,
    226873, 181557, 112626, 66759, 184933, 33976, 153330, 226570, 94181, 143363, 237959, 2804,
    14568, 235801, 226921, 315208, 14592, 58802, 3741, 226604, 105445, 106218, 236335, 153345,
    156284, 4011, 176628, 106455, 226645, 12731, 12749, 87588, 290967, 270210, 226682, 156638,
    32069, 215946, 114914, 115490, 14995, 58580, 67433, 40545, 148226, 102998, 58607, 57564,
    243853, 136778, 247666, 81086, 28561, 112280, 147776, 147510]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [138430, 25467, 78263, 190145, 25525, 14262, 226842, 106009, 145004, 58171, 286910, 15357,
    227018, 31973, 51497, 300619, 226437, 92413, 58380, 41777, 177521, 170474, 29302, 13889,
    154424, 25966, 145612, 94437, 227203, 113095, 159915, 275927, 111740, 267773, 107114, 5011,
    223814, 15835, 209430, 223830, 99147, 111386, 251912, 139520, 315224, 315233, 315255, 271395,
    315277, 181993, 16213, 313752, 116298, 315291, 227385, 5275, 259240, 16319, 223875, 315307,
    227423, 148854, 315316, 116415, 273108, 160836, 315336, 119398, 224537, 139661, 294759,
    227450, 184777, 118563, 119423, 16557, 223904, 116678, 214497, 315345, 167389, 227504, 26141,
    227535, 267963, 16686, 315369, 298004, 44417, 267980, 116749, 227635, 273293, 198678, 193060,
    247697, 263927, 221657, 244529, 227793, 315378, 266183, 99184, 315406, 227813, 315411, 178475,
    178488, 90695, 107639, 220563, 315438, 227877, 139888, 227907, 227930, 17024, 157231, 275988,
    315447, 94843, 315463, 81769, 212336, 163820, 17099, 178647, 149499, 315485, 315501, 79188,
    315506, 228058, 304203, 140072, 302640, 254158, 233512, 17312, 212428, 84686, 149638, 315526,
    193282, 208293, 208318, 143511, 6210, 256618, 210362, 146129, 146149, 6292, 300968, 44992,
    196396, 178882, 196411, 270570, 302697, 270972, 294252, 244884, 132764, 270647, 268312,
    294269, 254322, 315551, 228224, 123738, 228240, 287868, 6894, 206834, 222964, 222982, 143659,
    208578, 228304, 176007, 217350, 123881, 228367, 315553, 280456, 315571, 224281, 228394,
    315586, 315604, 228405, 45632, 315621, 17997, 228422, 212688, 168045, 172136, 179023, 228531,
    220832, 242453, 212735, 182460, 228544, 228579, 228595, 273803, 315645, 270056, 315661, 99358,
    137045, 7418, 305116, 161509, 315675, 291963, 85776, 303718, 233828, 228661, 228678, 228694,
    217852, 245313, 95988, 268766, 301187, 174658, 298589, 315695, 228707, 124578, 315697, 60404,
    179299, 187456, 228790, 228806, 150519, 315712, 158283, 230939, 228844, 158324, 158340,
    283733, 223079, 60757, 269096, 284471, 315732, 228860, 254798, 60795, 315758, 315769, 39889,
    315787, 234137, 72931, 89183, 8021, 61103, 96581, 295933, 220976, 228908, 254859, 228928,
    204959, 315805, 234217, 179718, 305601, 279511, 315822, 61499, 54289, 228975, 81933, 150749,
    163055, 229007, 315833, 229040, 172300, 315855, 315859, 53757, 223162, 46900, 229071, 73200,
    315877, 292329, 141391, 315889, 229081, 19585, 229097, 224689, 196498, 8726, 283970, 260154,
    213129, 168991, 218233, 194341, 292471, 229174, 172980, 26912, 229231, 141722, 284053, 218463,
    229237, 133184, 229253, 20147, 315905, 281079, 130820, 169280, 315928, 304635, 180143, 229285,
    296120, 229305, 241501, 126120, 102048, 73818, 229359, 304668, 62132, 223211, 62174, 315946,
    229381, 180294, 180313, 229404, 229419, 20439, 315956, 314398, 229617, 315982, 315991, 47451,
    316014, 316024, 242603, 229641, 200694, 229651, 201219, 194826, 133328, 316032, 260558, 49812,
    299154, 21601, 316061, 224795, 229779, 288904, 316065, 113538, 205561, 229812, 97973, 316093,
    173024, 316109, 169669, 286786, 316118, 316137, 113606, 196175, 229869, 316159, 299351, 98117,
    126833, 248632, 316164, 22020, 221349, 40756, 48082, 295058, 62953, 113721, 143002, 63013,
    102508, 22201, 22213]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [38256, 221772, 75387, 37199, 9116, 230800, 9080, 82038, 75466, 27488, 9137, 37275, 144827,
    127049, 54853, 169953, 9224, 91473, 85308, 50217, 164278, 22862, 221454, 242797, 235652,
    109539, 29881, 9359, 246930, 119940, 30982, 232511, 75719, 63417, 308, 183141, 209078, 53974,
    262249, 31167, 203532, 153121, 129887, 75989, 214941, 76000, 202235, 144398, 144441, 206996,
    161540, 52536, 22477, 258503, 170056, 146383, 85556, 118007, 31321, 22734, 113791, 117869,
    214379, 31655, 63285, 1429, 231721, 158994, 158926, 98437, 99710, 56162, 10986, 219646,
    219549, 206089, 64585, 10772, 89384, 51282, 1389, 260708, 104417, 10855, 31384, 173166,
    206334, 231484, 12613, 66705, 75882, 127972, 127433, 101112, 183521, 41243, 80792, 86844,
    37939, 170382, 127462, 236600, 316180, 56300, 252962, 101504, 162403, 236277, 131100, 120766,
    131733, 144902, 286890, 165372, 200910, 65517, 128171, 236181, 51266, 266392, 132303, 15242,
    32302, 203692, 252894, 121869, 253362, 1365, 160487, 265794, 112231, 38586, 63942, 30128,
    155469, 1028, 249246, 63970, 76416, 30179, 28747, 23478, 38594, 120740, 93631, 127740, 303243,
    173741, 34392, 166708, 261413, 144483, 102883, 302554, 316196, 2656, 153764, 170707, 183051,
    316217, 41712, 129612, 191693, 172887, 147475, 205673, 25373, 176417, 235702, 111181, 119593,
    232694, 104903, 112062, 231466, 112517, 66618, 81375, 25513, 181703, 144514, 200357, 222357,
    163572, 202598, 153615, 210173, 25606, 164075, 143330, 147878, 250926, 207438, 57320, 210187,
    145896, 209284, 110106, 176938, 243385, 13603, 198021, 238153, 257657, 291026, 166933, 66280,
    48870, 87649, 24775, 230129, 242052, 173603, 172927, 244745, 268103, 155411, 236707, 135543,
    316231, 316253, 254477, 298487, 233880, 187393, 18633, 231850, 60740, 7882, 125807, 141897,
    130893, 126182, 316264, 33311, 316275, 33324, 316299, 203064, 182781, 79993, 231936, 231029,
    316317, 108942, 180986, 314982, 27262, 142581, 143954, 316320, 200047, 316345, 75128]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [3, 52749, 40838, 248686, 91410, 231174, 137202, 119891, 131699, 29973, 303378, 134014, 1349,
    101083, 81038, 35615, 64030, 104572, 256920, 31725, 65876, 173420, 50353, 162743, 153272,
    120711, 105961, 132356, 13222, 222395, 138487, 121768, 52055, 316367, 170825, 298295, 308004,
    232298, 60662, 179470, 274027]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22415, 63158, 248686, 40838, 206053, 145507, 63273, 129932, 50818, 50760, 113750, 240151,
    86807, 27598, 23207, 27639, 231174, 35290, 237868, 86359, 206206, 303378, 134000, 290802,
    138734, 3047, 52547, 164663, 55949, 10845, 54052, 10436, 256920, 137371, 31725, 82426, 56840,
    65876, 171231, 173420, 162743, 120711, 166213, 222395, 138487, 105238, 52055, 177065, 43659,
    170825, 289373, 179470, 269037, 108050, 180898]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [52749, 37555, 63158, 91410, 248686, 214839, 129932, 22428, 113750, 137202, 240151, 86807,
    81038, 127018, 27598, 231174, 29973, 303378, 132356, 134014, 170825, 206206, 169991, 275240,
    1349, 101083, 35615, 219618, 64030, 54052, 10285, 104572, 256920, 31725, 56840, 65876, 162743,
    153272, 120711, 166213, 11962, 105960, 13222, 67721, 159600, 114817, 78688, 298295, 17894,
    232298, 60662, 179470, 269037, 162312, 108050, 21793]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [37179, 3, 40838, 99633, 206053, 453, 50818, 237868, 101083, 10436, 56840, 65876, 173420, 50353,
    120711, 105961, 134000, 43816, 179470]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [38256, 50207, 9116, 22364, 27598, 75403, 219438, 63158, 22477, 22814, 63273, 187, 27570,
    214831, 34223, 40915, 50910, 221454, 219450, 75672, 134125, 206053, 75989, 63417, 232511,
    52914, 55329, 75663, 209078, 206206, 75715, 33592, 38288, 258503, 34224, 27964, 30978, 63314,
    85531, 88732, 258397, 31270, 109593, 54895, 301649, 55232, 266926, 145507, 222124, 80286,
    31321, 48263, 52547, 111139, 222256, 231721, 144750, 10772, 237868, 127377, 89361, 31461,
    31384, 146851, 38427, 89218, 1636, 1395, 10285, 23305, 76073, 10720, 127433, 80792, 56162,
    23478, 83586, 219549, 206334, 80446, 51688, 222211, 171020, 75837, 164686, 55838, 63997,
    35645, 86327, 89566, 23456, 55672, 236600, 257847, 316180, 302226, 56107, 28379, 55606, 41243,
    53037, 290654, 274877, 155250, 10184, 41104, 98591, 10031, 111133, 10986, 31453, 76828, 56704,
    120740, 93614, 236852, 31725, 83678, 56840, 56874, 159108, 56526, 43185, 130349, 185572,
    250808, 226394, 118170, 115249, 68639, 2990, 177065, 80761, 89322, 136682, 89527, 48456,
    100864, 171078, 39162, 81190, 127740, 82596, 236277, 232771, 261485, 28484, 1964, 145908,
    120823, 38628, 303286, 171231, 173426, 162743, 183051, 2122, 166213, 48550, 147475, 316376,
    109855, 176417, 185375, 200857, 111181, 84172, 162759, 15242, 192140, 203879, 222399, 76737,
    138487, 153615, 122168, 152078, 223436, 52014, 200285, 313349, 226928, 48612, 111280, 4701,
    166400, 238128, 198021, 161805, 278732, 211933, 137882, 66280, 13744, 230000, 173230, 188749,
    24775, 316397, 285227, 238316, 165900, 297522, 293229, 3221, 55949, 63905, 30128, 111959,
    1851, 266408, 65815, 50362, 173210, 302567, 230032, 41711, 129986, 65532, 127508, 241247,
    222291, 242123, 12564, 25513, 181703, 58767, 15267, 134000, 77000, 31921, 25606, 176849,
    66705, 290865, 230063, 112461, 135187, 84187, 57320, 230079, 106069, 2759, 209284, 39468,
    105385, 67721, 105439, 202621, 2860, 145973, 78377, 171342, 152158, 284424, 50471, 249374,
    119221, 43569, 231813, 230099, 253265, 29207, 148150, 121769, 131459, 222604, 137894, 266119,
    316407, 173918, 68230, 66316, 43659, 14936, 166964, 231224, 78696, 156500, 222064, 290927,
    235715, 81563, 59063, 300242, 68426, 261425, 201010, 202636, 43750, 216130, 165963, 293305,
    210252, 82486, 103117, 316429, 59195, 204384, 242419, 305304, 26291, 289406, 316436, 217168,
    143625, 316450, 316475, 123846, 298295, 160230, 316480, 316510, 124020, 239203, 124283,
    189939, 290257, 289718, 230268, 230277, 303673, 316513, 316530, 292127, 96027, 60392, 236450,
    18633, 198882, 136380, 184065, 158254, 280699, 223059, 254746, 230317, 316546, 241861, 254910,
    168785, 174739, 316573, 316583, 303045, 313676, 316593, 316618, 230368, 316634, 218194,
    221114, 316651, 54503, 134508, 292671, 231314, 73875, 73929, 205345, 103318, 316657, 110821,
    230473, 223317, 37067, 218986, 316674, 224756, 316703, 108765, 126411, 230553, 196111, 202127,
    99495, 304888, 175330, 151874]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [221772, 37199, 9080, 82038, 230800, 75466, 85308, 9224, 169953, 248686, 164278, 144827, 127049,
    29881, 9137, 109539, 127152, 91473, 246930, 242797, 31167, 35290, 262249, 119940, 235476,
    127103, 119914, 235652, 9359, 153121, 50760, 86807, 50217, 52536, 230831, 37939, 120287,
    31655, 129887, 172808, 129932, 158918, 120091, 118007, 86359, 23845, 10845, 183521, 1429,
    219618, 117869, 127462, 219646, 930, 236181, 32302, 170825, 63285, 22726, 127170, 51282,
    160487, 56119, 10422, 120539, 1583, 32175, 155469, 1028, 251608, 101112, 134156, 99710, 28747,
    48383, 213680, 89384, 236841, 247079, 56300, 256920, 166137, 286890, 2656, 230714, 132303,
    58005, 144514, 200357, 121631, 163572, 290802, 12613, 163330, 250926, 145896, 176938, 243385,
    183327, 112720, 198287, 106334, 143257, 147437, 242038, 106708, 316706, 222916, 17622, 174449,
    242080, 316733, 7882, 316736, 141897, 130893, 316299, 203064, 270900, 99486, 316345]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [37199, 22372, 248686, 85308, 22423, 54936, 35499, 111527, 214812, 9355, 98452, 29915, 52536,
    119914, 127035, 22726, 63726, 164493, 118007, 54859, 91410, 214937, 50842, 127221, 215200,
    129932, 31116, 153121, 235476, 172808, 242820, 996, 213680, 153732, 109657, 55381, 75696,
    55032, 144399, 120091, 64007, 41370, 120257, 23194, 31017, 29867, 55131, 170081, 171007,
    48383, 215089, 23283, 54579, 23450, 86359, 249304, 75585, 23331, 127170, 23375, 219618, 64021,
    80815, 31359, 223559, 215424, 195413, 2024, 170455, 224412, 109809, 316753, 106334, 170825,
    201584, 89915, 164692, 91656, 77173, 32175, 251608, 120582, 38752, 63842, 64035, 89412, 91814,
    219998, 133696, 171139, 147234, 131930, 222504, 171244, 221823, 230714, 155590, 51862, 130356,
    205673, 80712, 92275, 290802, 250926, 176547, 316782, 176938, 198287, 215840, 192010, 214441,
    165036, 316785, 270136, 147737, 15055, 113005, 203720, 222916, 128844, 45609, 174449, 233779,
    72365, 26661, 217772, 316814, 46257, 72594, 295805, 316830, 135697, 152833, 72956, 316736,
    125877, 230784, 62157, 307175, 113623, 265223, 131037]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [221772, 9080, 82038, 230800, 85308, 75466, 37555, 9224, 9137, 248686, 164278, 127049, 91473,
    235652, 129887, 242797, 161540, 246930, 262249, 31167, 63726, 40909, 9359, 127103, 164493,
    31116, 63285, 86817, 214937, 234818, 91410, 52536, 144399, 170081, 120091, 230831, 86807,
    303378, 118007, 23450, 129932, 23845, 183521, 1429, 219618, 117869, 153732, 75585, 55115,
    23331, 160487, 120604, 930, 272839, 170455, 146456, 65876, 137497, 82636, 32288, 192010,
    22734, 127170, 51282, 1656, 91656, 56119, 10422, 120539, 63942, 1028, 48383, 163073, 91742,
    213680, 256920, 221823, 200906, 41735, 104736, 58005, 121631, 247501, 163572, 98932, 130540,
    43816, 176938, 183327, 165618, 215840, 58495, 106334, 225158, 232188, 143257, 156341, 147437,
    82685, 170825, 89044, 242038, 230129, 106708, 17622, 316837, 256980, 72594, 153711, 7882,
    282033, 316736, 292287, 316863, 316867, 125877, 230784, 231308, 108050, 99486]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [37199, 9080, 34178, 75466, 22372, 9137, 22423, 127058, 127049, 129937, 144827, 127152, 82101,
    29881, 35499, 9359, 109539, 129388, 91473, 29915, 129887, 127034, 54859, 98452, 158926, 35290,
    40314, 63666, 63726, 143047, 119914, 127075, 75696, 37939, 215200, 119940, 33615, 214937,
    153121, 281730, 99665, 50760, 172808, 29867, 215089, 120257, 89384, 55381, 235476, 33658,
    120091, 127170, 23450, 129982, 49558, 121060, 28289, 111605, 251511, 22795, 75882, 64284,
    164663, 23353, 64021, 127462, 219646, 219579, 56087, 35385, 86359, 28879, 171139, 236181,
    250926, 86269, 23331, 51282, 54532, 77173, 120604, 63942, 32175, 251608, 120582, 23375,
    101112, 63824, 89412, 185166, 117853, 236841, 247079, 92690, 56300, 173741, 173420, 2656,
    230714, 130356, 128171, 163572, 290802, 13341, 176547, 198287, 215840, 128513, 242039, 242054,
    294747, 316887, 222916, 17622, 174449, 242080, 72594, 316733, 73004, 316736, 203064, 183759,
    47425, 201444, 151646, 99486, 316345, 88299]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38256, 221772, 230800, 9116, 82038, 37555, 9080, 75466, 127018, 9137, 27598, 75403, 85308,
    169953, 127049, 63158, 248686, 22533, 113750, 222148, 91410, 9224, 134115, 235652, 164278,
    221454, 109539, 129887, 242797, 246930, 129932, 75719, 52914, 52547, 30978, 262249, 234818,
    129392, 222114, 27964, 127103, 76000, 31167, 206206, 88732, 258503, 52536, 214941, 137202,
    278676, 22477, 230831, 100938, 145396, 63285, 117869, 10772, 22734, 86807, 89361, 48263,
    127433, 104417, 1429, 76416, 55838, 64283, 38709, 75837, 183521, 219618, 56162, 232153, 10285,
    127462, 219549, 303378, 231721, 35645, 118007, 98437, 1028, 127391, 23305, 930, 31384, 170250,
    51282, 51688, 57637, 112231, 120539, 76598, 23845, 170288, 99710, 23478, 100864, 38594, 83590,
    93614, 166708, 316196, 82636, 185572, 67069, 86327, 127972, 63942, 163073, 104572, 213680,
    221967, 101504, 144902, 65876, 137497, 171231, 231453, 92769, 200906, 260760, 147475, 176417,
    285151, 58711, 132356, 121631, 134014, 32302, 93864, 196834, 316407, 253362, 115448, 1656,
    56119, 56208, 55949, 63905, 222025, 30128, 10031, 302527, 196376, 236841, 127740, 256920,
    173741, 137348, 232771, 144483, 31725, 28484, 56840, 286890, 90062, 162743, 183051, 166213,
    101178, 41735, 42365, 296880, 236181, 119585, 232694, 231466, 283078, 58005, 181703, 90158,
    163572, 13222, 114431, 77000, 153615, 131404, 25606, 290865, 57320, 106069, 145896, 198228,
    209284, 130540, 176938, 258658, 90227, 52014, 200285, 183327, 58890, 112720, 284424, 170779,
    50471, 223705, 205681, 135264, 156249, 68639, 106334, 13603, 29207, 225158, 148150, 238128,
    198017, 156341, 147437, 82685, 170825, 242038, 166964, 24775, 230129, 248784, 78688, 106708,
    316903, 233673, 222006, 17622, 298295, 316480, 316921, 239164, 217607, 295664, 124283, 288151,
    232298, 179107, 233880, 18633, 284451, 198882, 231548, 60740, 7882, 241429, 283811, 316943,
    231882, 316736, 254910, 218092, 316948, 292287, 313676, 152639, 8682, 205119, 316867, 125807,
    141677, 274989, 141897, 130893, 108050, 37067, 176172, 142581, 109102, 255739, 316969, 99486,
    286813, 200047, 248606]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [30, 75387, 22428, 100694, 27488, 119941, 91473, 164341, 158918, 89384, 146383, 86296, 275240,
    53974, 155248, 1389, 10206, 80792, 10986, 219646, 29973, 158994, 225765, 225046, 146643, 308,
    113791, 1349, 35615, 1088, 10223, 81278, 48406, 286853, 159600, 148175, 128551, 175627,
    216098, 135543, 298487, 60662, 125024, 316987, 162312, 301354, 316345, 117611, 75128]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [205, 100694, 206053, 9974, 119941, 232511, 63273, 91473, 33592, 89566, 111133, 164493, 144750,
    54560, 86817, 170081, 55253, 266926, 64195, 222256, 290654, 275240, 164686, 10986, 23450,
    225765, 146643, 38288, 53974, 164373, 155248, 160487, 1395, 36123, 120604, 55606, 222211,
    80792, 98510, 1851, 39162, 236871, 43569, 118336, 109571, 86296, 234875, 10184, 89527, 81038,
    24293, 98591, 111959, 86397, 272839, 82426, 316996, 129986, 65532, 185375, 122077, 15242,
    247501, 76737, 230079, 98932, 128551, 177065, 173230, 216098, 178697, 311639, 123763, 316510,
    96027, 184065, 158254, 60662, 125024, 316546, 316593, 317022, 117119, 205345, 108765, 230553,
    202127, 75106]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30, 75387, 22428, 100694, 27488, 119941, 235487, 164341, 160452, 164493, 275240, 146383,
    164373, 98510, 50217, 63211, 53974, 86296, 164686, 10223, 29973, 237875, 225765, 290654,
    225046, 118336, 37299, 146643, 38348, 1349, 36123, 89527, 120604, 48385, 111959, 89566,
    266926, 112039, 236871, 230079, 98932, 36023, 159600, 148175, 128551, 175627, 216098, 316510,
    60662, 316593, 317022, 317037, 317049, 111483, 316345, 75106]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [27488, 205, 22862, 206053, 232511, 119940, 63273, 183141, 89384, 209078, 158918, 266926, 50217,
    170056, 146383, 164686, 219646, 91473, 75989, 10986, 102883, 286853, 308, 53974, 237868,
    275240, 80792, 37939, 261485, 290654, 76737, 43569, 113791, 155248, 80761, 38586, 89527,
    101112, 10223, 155060, 206334, 56300, 236277, 82426, 2656, 197419, 232024, 12388, 129612,
    65534, 25513, 15242, 200357, 250926, 106190, 119221, 152174, 231813, 128551, 66280, 177065,
    43659, 317071, 59946, 135543, 316510, 298487, 184065, 158254, 60662, 289944, 294446, 316987,
    316593, 317074, 205345, 108765, 316345]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [38256, 37199, 9116, 9080, 75466, 37275, 52714, 127049, 129937, 22423, 22415, 29881, 22814,
    22477, 127152, 144827, 221452, 153141, 9359, 172808, 251511, 82101, 203532, 206053, 129388,
    127034, 50910, 40848, 63417, 129887, 134125, 209078, 52934, 109539, 27570, 52914, 242797,
    91473, 34223, 119940, 50217, 206206, 203543, 55329, 49542, 30978, 98452, 75989, 127075,
    169991, 225688, 35290, 120091, 113791, 9913, 231705, 222124, 50760, 153121, 63666, 235476,
    232511, 48263, 214941, 143047, 54396, 563, 206996, 53974, 170056, 64174, 145507, 89384, 28183,
    31321, 258503, 33615, 257847, 127377, 231721, 86359, 237868, 10845, 99710, 37939, 10285,
    219646, 236600, 206089, 158994, 54603, 37981, 158926, 1636, 114349, 41243, 219549, 99665,
    129982, 33732, 51282, 76793, 10986, 127462, 267330, 185166, 155497, 35385, 206334, 64348,
    102883, 53925, 41104, 1586, 63942, 1028, 80792, 10855, 117865, 28747, 53037, 10056, 89412,
    31384, 56300, 173741, 101504, 144483, 286890, 183051, 317100, 128171, 205673, 127832, 236181,
    111605, 317117, 48718, 231484, 156234, 83948, 75882, 56119, 56132, 1583, 164663, 155271,
    101112, 222211, 104417, 10436, 88918, 30179, 1088, 55840, 170382, 219579, 155530, 23525,
    161249, 56704, 161101, 247079, 211046, 120904, 236624, 236277, 120766, 131733, 209177, 65815,
    56840, 231453, 147124, 2656, 153764, 2122, 166213, 87229, 316376, 250808, 28289, 242285,
    176417, 121989, 111177, 104903, 112062, 222399, 134000, 13249, 290802, 252894, 101676, 250926,
    112619, 106190, 90227, 203348, 152174, 235824, 51564, 231813, 68755, 13744, 192023, 215930,
    84379, 253362, 294747, 155986, 77071, 54196, 160487, 265794, 56107, 32175, 251608, 170302,
    236841, 266408, 39193, 120740, 159203, 137371, 31725, 28484, 1966, 162543, 290413, 11643,
    173420, 173210, 13033, 31893, 304936, 224435, 87210, 224348, 191693, 38669, 11295, 172887,
    173502, 252727, 240360, 235005, 200857, 232694, 105961, 112517, 181703, 92913, 15242, 202598,
    138487, 105238, 13267, 164075, 226402, 192150, 181729, 176547, 207438, 57320, 66792, 207451,
    209284, 39468, 243385, 98978, 85652, 115249, 261934, 58890, 112720, 198287, 184256, 58527,
    68654, 230121, 52055, 257657, 66280, 177065, 231834, 122515, 105635, 87638, 316407, 68230,
    253095, 43659, 87649, 156404, 242038, 309397, 12828, 242052, 316397, 173603, 222064, 190357,
    81563, 57529, 300242, 68426, 201010, 66403, 66416, 216130, 224903, 160963, 163670, 25065,
    82486, 43083, 95113, 268103, 242647, 155411, 35095, 17483, 316887, 17576, 230182, 222916,
    17622, 208535, 317129, 228294, 71714, 236707, 174449, 317137, 212624, 316253, 174523, 317155,
    286820, 254477, 298487, 289718, 140802, 168421, 143718, 236422, 290333, 233880, 316733, 60458,
    317178, 234021, 61107, 279690, 231567, 317188, 194143, 282174, 317209, 317225, 169128, 218346,
    288473, 237513, 234256, 191515, 298961, 182703, 125989, 231929, 218591, 61900, 234366, 126182,
    20382, 316275, 203068, 79993, 231936, 317239, 183759, 317257, 201444, 265704, 270900, 142367,
    211600, 108765, 129167, 307174, 151646, 181006, 314982, 27262, 316345, 317264, 88299, 151874,
    131037, 130252, 205662, 231996, 63083]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 37179, 221772, 169953, 85308, 40838, 230800, 75379, 22862, 453, 82038, 146383, 389, 134076,
    22356, 202235, 10772, 236870, 75719, 1389, 260708, 38586, 183521, 1429, 64585, 170707, 163572,
    145896, 110106, 230129, 18633, 7882, 179599, 125807]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [22372, 127058, 169953, 75403, 63158, 54859, 9139, 136157, 22364, 40915, 35499, 246930, 91594,
    63273, 48254, 22613, 31016, 48304, 34787, 144750, 215200, 82361, 275241, 63726, 55606, 38941,
    222256, 52547, 203306, 49558, 147468, 39337, 22795, 31278, 54532, 64284, 111959, 215089,
    24359, 231422, 303243, 226394, 176849, 119914, 75696, 23207, 27639, 34780, 89535, 98591,
    127433, 48458, 1429, 23456, 266926, 23478, 76828, 171118, 144170, 102876, 50362, 3462, 29014,
    129574, 236870, 51808, 15199, 163572, 122168, 152078, 105439, 152158, 52014, 200285, 215842,
    68639, 176999, 137882, 24775, 317288, 173939, 317298, 261425, 77796, 210252, 204608, 222998,
    18633, 317320, 179597, 278288, 317336, 163371, 141897, 33300, 47425, 317355, 316703, 317364]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [221772, 169953, 85308, 230800, 40838, 164278, 75403, 63158, 22533, 104148, 9137, 22356, 9224,
    246930, 75719, 52536, 453, 301649, 144441, 100938, 27598, 38288, 118007, 27639, 203306,
    146383, 127433, 55672, 144750, 63273, 88732, 308, 52547, 55606, 111959, 183521, 56162, 120287,
    83586, 10772, 316180, 144902, 132303, 12613, 119914, 23207, 22734, 30128, 155469, 23665, 1429,
    55838, 215089, 266926, 23478, 930, 24359, 252962, 162403, 34392, 137497, 162743, 226394,
    121631, 163572, 25606, 66705, 317387, 145896, 223436, 170779, 67893, 176990, 13603, 121869,
    24775, 230129, 248784, 106708, 172927, 17268, 244745, 230170, 204593, 208511, 222998, 280471,
    18633, 269037, 7882, 125807, 141897, 130893, 316299, 313785, 113453, 316674]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [3, 37179, 40838, 169953, 246904, 40268, 22372, 136157, 453, 27660, 9139, 275222, 146383,
    215200, 161540, 52547, 203306, 55606, 144750, 22364, 48304, 22613, 34787, 23119, 23930,
    275103, 261600, 134076, 260708, 38941, 196795, 3462, 29014, 129574, 236870, 317387, 122168,
    176886, 173939, 230129, 202728, 29406, 302912, 317320, 179597]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [40, 27450, 9116, 27499, 214790, 22515, 246904, 54859, 54835, 144235, 219438, 134125, 27660,
    75625, 63273, 31580, 22579, 35499, 100721, 91410, 131580, 75585, 98392, 50857, 83110, 301,
    63304, 38326, 34840, 29867, 164299, 55032, 75674, 9355, 226, 426, 22740, 242820, 9464, 55057,
    203533, 317399, 31278, 31424, 63475, 83169, 215011, 91528, 34243, 578, 114067, 214995, 287227,
    127170, 9634, 31221, 215087, 37856, 63726, 9661, 136614, 129892, 214944, 215046, 64739, 48385,
    48458, 80815, 23283, 76164, 137314, 28379, 127404, 64021, 80431, 38752, 120257, 215196, 52961,
    1312, 91805, 213680, 703, 76538, 103477, 1636, 54532, 51688, 120582, 23665, 63824, 63842,
    104571, 114106, 23620, 129982, 317419, 55381, 120245, 104940, 104953, 171007, 23851, 131764,
    64035, 261451, 164606, 83586, 109657, 99937, 100956, 91045, 144736, 31385, 2143, 54052, 1072,
    315092, 10436, 10938, 1335, 164692, 104437, 80761, 127565, 89322, 38589, 55672, 996, 25076,
    1679, 87363, 1242, 56107, 120539, 209223, 287339, 93594, 121365, 3462, 50666, 185923, 130436,
    200910, 295143, 11747, 226209, 51854, 57017, 42365, 235790, 51351, 190072, 114189, 111163,
    35881, 197726, 311886, 237938, 171046, 261803, 93574, 34956, 12083, 215424, 173723, 171080,
    133700, 207376, 215983, 231435, 23644, 23770, 262140, 232965, 297630, 83657, 262212, 131930,
    215466, 39203, 56853, 317425, 297314, 247373, 48406, 200316, 262146, 191839, 56376, 290654,
    147124, 41473, 171252, 230040, 147169, 161638, 287101, 215513, 127502, 188704, 112155, 57892,
    130356, 175700, 185336, 127833, 242285, 109809, 92841, 186151, 66603, 200329, 198176, 215738,
    66661, 13179, 138487, 105179, 12581, 115129, 58153, 316782, 32387, 32032, 240417, 94214,
    171404, 122427, 192199, 173541, 119775, 238128, 297656, 258590, 165900, 163657, 128668, 92522,
    137921, 173686, 64858, 89623, 119077, 82558, 215226, 92565, 1754, 215241, 99977, 2287, 109919,
    271163, 215305, 28879, 249448, 225860, 195286, 281762, 176775, 286881, 39252, 162649, 152013,
    154133, 155590, 170727, 38817, 185572, 316376, 87441, 112282, 112203, 38018, 111181, 101060,
    12043, 296632, 183897, 105978, 226788, 153487, 258743, 215744, 134014, 185978, 110029, 37394,
    226872, 105270, 226402, 112649, 78301, 192293, 267488, 202621, 143236, 101319, 67825, 93855,
    166813, 216016, 110191, 195367, 28308, 175775, 216063, 215898, 176968, 59046, 68717, 171452,
    78501, 66180, 153809, 138953, 138270, 145569, 166400, 105556, 4099, 215916, 166927, 144401,
    278732, 211929, 137874, 13758, 215578, 92480, 32090, 66392, 4761, 77071, 203720, 14142,
    219908, 91161, 14166, 173316, 181642, 82482, 236116, 156024, 183029, 191623, 165333, 65379,
    65815, 164939, 102884, 29045, 11278, 215354, 251751, 104736, 29110, 105117, 106022, 32288,
    31921, 14315, 293880, 13341, 188829, 153330, 110051, 232838, 98932, 235129, 214107, 267578,
    36023, 110115, 68531, 232906, 39053, 216006, 225025, 215840, 260936, 42583, 13578, 68680,
    153360, 68747, 24663, 106363, 173572, 170788, 216197, 118124, 232917, 89811, 173267, 148183,
    196852, 58580, 67401, 174000, 216117, 12921, 130128, 120766, 65828, 203856, 101241, 92890,
    138430, 261917, 4463, 93732, 216175, 93119, 145960, 161756, 234945, 110172, 253252, 133770,
    3058, 15545, 30564, 32148, 207536, 207563, 273038, 94244, 285271, 296462, 291062, 238357,
    227085, 238383, 115690, 192452, 216256, 216277, 233028, 317447, 139076, 317457, 249581,
    233063, 69276, 69292, 241743, 216310, 317474, 4907]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [69365, 94437, 304022, 107080, 317499, 69447, 216342, 15813, 216378, 216389, 189210, 161991,
    233189, 69523, 216425, 276546, 317506, 69706, 216492, 116239, 317520, 317547, 285671, 49798,
    44214, 206506, 174104, 306439, 216620, 279065, 174118, 167239, 273172, 171864, 317556, 216640,
    84516, 249681, 116534, 107445, 159990, 53604, 216677, 70230, 118563, 5647, 241011, 16537,
    116678, 216726, 44579, 162867, 216937, 32785, 295445, 160046, 160082, 94831, 317568, 244612,
    317590, 317608, 70755, 103117, 317617, 317641, 217078, 162612, 268087, 295533, 241380, 235260,
    317652, 249762, 45209, 217148, 217162, 26333, 204559, 123738, 233607, 6544, 6617, 217194,
    220673, 217205, 206824, 206967, 283320, 217257, 317670, 217338, 146543, 123914, 161461, 7084,
    210484, 174443, 304324, 174449, 208667, 71889, 314075, 71905, 214539, 217493, 7272, 193760,
    217724, 217728, 140768, 46075, 291994, 124393, 150284, 26634, 217772, 187299, 317691, 79409,
    46223, 292028, 217797, 217823, 124439, 217833, 217852, 104062, 124512, 316530, 217868, 317706,
    317719, 295789, 183438, 35105, 18473, 198836, 18526, 150384, 152470, 317738, 140931, 79532,
    204840, 317755, 286080, 153711, 223079, 217904, 212970, 256728, 256766, 214401, 217939,
    317773, 8006, 130699, 280740, 8223, 254859, 218015, 315805, 218030, 239360, 317776, 218060,
    96804, 315822, 61499, 150706, 317794, 282671, 125322, 290008, 317816, 262084, 292242, 316583,
    317824, 292297, 239474, 218159, 218169, 8597, 8625, 182622, 315877, 317850, 316634, 317857,
    197481, 218198, 81937, 261158, 300042, 218393, 218400, 301384, 218508, 284081, 155052, 125964,
    317872, 97275, 26989, 317902, 317912, 8922, 73637, 169255, 234342, 79928, 305963, 180123,
    317927, 317937, 218617, 97448, 180175, 20285, 317959, 187935, 126129, 317968, 296598, 117118,
    208696, 201073, 218735, 317995, 187995, 300307, 318014, 260258, 137075, 218758, 297501,
    318029, 218816, 310841, 234483, 318034, 97716, 239868, 318057, 274713, 234587, 199498, 218883,
    318078, 118748, 231006, 108392, 318091, 255403, 318103, 218934, 62569, 318119, 47491, 318135,
    218986, 261234, 224756, 272198, 250178, 21297, 117422, 97922, 318148, 133387, 219065, 260571,
    108800, 47631, 21465, 142457, 21601, 250744, 27258, 219148, 219164, 99493, 318161, 318184,
    200091, 281453, 318206, 195176, 126811, 318219, 188538, 136086, 229894, 33518, 22066, 117731,
    126957, 219337, 48111, 219354, 219366, 49434, 196576]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [221772, 40776, 22372, 75403, 63111, 222124, 50709, 219450, 119914, 187, 30978, 22625, 75571,
    9269, 219482, 54895, 63261, 209078, 214812, 63314, 33592, 63158, 31116, 9325, 28101, 172808,
    49599, 497, 236753, 38360, 164265, 22814, 163400, 134058, 222175, 134835, 111139, 183243,
    55131, 469, 50842, 134604, 222256, 127391, 164439, 83577, 129392, 80449, 53029, 237277,
    112317, 145507, 53954, 181311, 214937, 23331, 215066, 184816, 206941, 222252, 3221, 221485,
    23930, 89300, 243092, 164493, 23450, 49913, 170288, 40453, 41243, 211775, 137308, 226143,
    85562, 153732, 144399, 1395, 170976, 111959, 56163, 215089, 41257, 31602, 868, 38615, 196376,
    54035, 41370, 76231, 127989, 241169, 10285, 31453, 23147, 88681, 257207, 83453, 28365, 91656,
    41104, 63905, 55983, 30128, 41380, 111133, 10986, 76828, 10997, 257847, 10358, 64786, 122127,
    1656, 120604, 23375, 82370, 109689, 35696, 77207, 81086, 275314, 265771, 89956, 221520,
    232771, 1936, 162518, 28963, 129574, 57806, 2122, 102697, 57978, 242123, 115055, 15267,
    135009, 293627, 77000, 76737, 25679, 210219, 114625, 195479, 48612, 148150, 232941, 156354,
    177065, 230001, 155250, 89535, 136211, 98591, 127433, 55606, 164686, 23456, 89576, 226032,
    54012, 10720, 215602, 64810, 160550, 11454, 93493, 81136, 28004, 152754, 2024, 171231, 222502,
    28942, 188780, 128095, 221823, 2618, 50362, 12354, 77380, 286852, 163490, 318225, 147475,
    165503, 42294, 250808, 166255, 222291, 12540, 118170, 25465, 159220, 226810, 80712, 279298,
    266088, 147843, 183282, 122168, 230063, 112457, 112634, 88494, 186198, 2860, 78377, 238125,
    171342, 191951, 249374, 138647, 283118, 129651, 42658, 4701, 278042, 147406, 136303, 130100,
    222604, 161795, 137894, 66282, 77173, 1148, 10169, 48383, 104409, 197802, 109901, 181466,
    161266, 77261, 219753, 102786, 100281, 104586, 238181, 33919, 219998, 12211, 102860, 1930,
    144245, 145908, 56840, 56874, 302567, 215491, 25287, 78171, 191868, 41711, 65534, 202590,
    78225, 136936, 38682, 200857, 122000, 25403, 12564, 57991, 119143, 92275, 222399, 186062,
    222441, 183304, 128378, 92405, 105439, 112700, 257901, 90245, 224357, 50471, 223620, 166358,
    313349, 93945, 243899, 112812, 284447, 171479, 129674, 24672, 192010, 220281, 135318, 318245,
    15598, 115674, 94313, 156819, 161879, 94338, 111702, 15661, 216292, 139231, 69297, 259005,
    241744, 303973, 282843, 69432, 35427, 69537, 118536, 113115, 163735, 207828, 318270, 212078,
    222774, 263676, 198552, 107272, 44239, 304071, 220421, 198578, 116415, 273108, 192871, 222825,
    318279, 253878, 164140, 87860, 44340, 192935, 222835, 293638, 304189, 305304, 222901, 318302,
    143625, 316450, 206844, 318306, 318322, 134702, 276951, 208634, 140455, 223039, 292127,
    254605, 292144, 136355, 268854, 187455, 124740, 136380, 135697, 293688, 234087, 248249,
    228844, 318346, 221007, 223110, 278288, 37519, 284379, 218071, 318359, 318369, 8531, 158625,
    229040, 318388, 214777, 316593, 223162, 8685, 280916, 288289, 221114, 19634, 214751, 316651,
    292671, 73875, 62157, 73965, 318414, 318430, 108765, 133342, 230553, 130909, 318441, 223391,
    223531]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [9102, 37555, 22364, 29840, 126984, 258503, 54923, 98452, 136890, 75696, 248686, 221454, 22423,
    27570, 9379, 52914, 27604, 22734, 48263, 318452, 158887, 267262, 55305, 33548, 215155, 22477,
    48162, 55748, 251656, 176356, 34224, 111267, 51296, 88940, 127593, 219553, 10815, 223573,
    164823, 25525, 106334, 206206, 41051, 120091, 82318, 82334, 104772, 226145, 222025, 91674,
    251608, 1201, 219618, 89412, 185166, 215200, 223559, 64759, 252420, 251736, 155560, 98858,
    66051, 189063, 67665, 290802, 145004, 132071, 153345, 43859, 121730, 223735, 24102, 106455,
    161809, 55162, 56208, 28049, 1027, 155293, 104369, 100864, 238160, 35738, 165997, 232684,
    36154, 155718, 1832, 312663, 161612, 288939, 102876, 120676, 51762, 25254, 284862, 203674,
    131966, 57108, 241247, 84172, 147510, 247501, 251067, 211320, 189098, 198228, 2835, 98978,
    52014, 156254, 223718, 128513, 67051, 221861, 90491, 110627, 223904, 318476, 318493, 222916,
    167869, 18633, 228790, 228806, 252119, 318502, 174854, 19675, 229381, 318515, 27170]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [22261, 9102, 37555, 102363, 100666, 144828, 22853, 221454, 219417, 54923, 27598, 40788, 98448,
    75696, 119883, 22415, 22734, 86039, 34755, 83323, 38371, 119963, 86296, 22795, 83246, 267262,
    229962, 214427, 98525, 76613, 85546, 31060, 225992, 77163, 215155, 27550, 146643, 154147,
    86030, 9588, 225847, 51297, 215142, 37605, 219933, 23264, 145696, 213703, 223573, 25448,
    159271, 220246, 158887, 63543, 38926, 56208, 28148, 260733, 251608, 31305, 100913, 1201,
    146757, 11171, 196192, 12989, 2533, 14227, 98858, 283079, 132371, 186168, 67665, 102268,
    223455, 68092, 219856, 148174, 32049, 51587, 68204, 48163, 28033, 222025, 155293, 104369,
    120424, 37944, 1274, 51169, 55650, 92021, 219712, 28795, 77966, 137937, 238160, 219957, 89480,
    77986, 165997, 89747, 312663, 220005, 161612, 176488, 252420, 120676, 219779, 173415, 165380,
    3475, 77394, 223418, 56476, 31905, 11767, 211777, 57860, 191600, 296881, 85642, 189098,
    223436, 42570, 68022, 43553, 224983, 3933, 37446, 3004, 223718, 159588, 53185, 224222, 128513,
    13674, 293856, 221861, 12742, 273022, 161809, 13729, 90491, 118974, 318531, 81660, 318553,
    318476, 318493, 123847, 160199, 316246, 273878, 135625, 305818, 298783, 224719, 53780, 21088,
    296315, 27180, 318567, 21690]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [22261, 37555, 144828, 221454, 27598, 37260, 52914, 9379, 119963, 9800, 48263, 86039, 34224,
    22734, 83323, 38371, 29892, 83146, 257035, 83246, 241977, 86296, 267262, 76609, 34755, 242859,
    77163, 215155, 223559, 223573, 9688, 9974, 104369, 219637, 251656, 91758, 86030, 206206,
    41051, 120091, 51296, 219933, 183190, 25448, 189063, 67665, 166840, 118107, 220244, 48163,
    51671, 1201, 134941, 146805, 164823, 224064, 247258, 155577, 38964, 261901, 11767, 42247,
    247169, 14227, 98858, 192250, 185952, 144994, 106060, 68022, 223735, 224222, 24102, 238227,
    224188, 55115, 234875, 154147, 56208, 222025, 215181, 1027, 155293, 219618, 89566, 37944,
    51169, 100864, 55650, 23120, 249256, 155781, 64827, 238160, 276258, 287259, 146907, 1832,
    312663, 242260, 130406, 101525, 176488, 261842, 219779, 173415, 25254, 165380, 128102, 48420,
    77394, 223418, 225110, 173443, 191600, 241247, 84172, 152780, 147510, 57232, 132371, 85642,
    137860, 223436, 52014, 138697, 121730, 223718, 159588, 53185, 219856, 293856, 198017, 66991,
    115355, 106455, 161809, 222637, 223760, 207605, 118974, 318588, 253714, 318593, 318613, 70841,
    240623, 318493, 222867, 241828, 123846, 167869, 224270, 209727, 315695, 124592, 72586, 292136,
    18633, 228790, 283665, 292223, 318635, 298783, 285076, 73097, 318502, 283923, 315889, 223225,
    229381, 47579, 318651, 296315, 318665, 318567, 21690]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [88356, 22261, 9102, 22364, 98421, 136890, 258503, 22853, 219417, 37269, 242776, 22686, 27570,
    40788, 119963, 22477, 158887, 160904, 197261, 234821, 224026, 29892, 52914, 663, 35290,
    267262, 22704, 85546, 31060, 48263, 145696, 206206, 98452, 83323, 41051, 225847, 37605,
    219935, 34325, 86359, 75696, 22795, 226145, 154147, 31305, 23353, 48330, 164823, 89675, 67665,
    63543, 82318, 82334, 55726, 164663, 64146, 28033, 215181, 91674, 251608, 55748, 1274, 91758,
    219712, 28793, 1734, 98795, 196192, 89480, 165997, 78005, 232684, 161612, 131844, 102876,
    57108, 234995, 43258, 296881, 232694, 283079, 66051, 211320, 102268, 224983, 3004, 68094,
    128513, 153936, 68182, 119303, 81660, 224516, 220442, 318476, 311639, 6491, 157669, 318680,
    224281, 318702, 259585, 316246, 73902, 235377, 21088, 27180, 126435, 21690]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [22261, 50206, 34146, 52905, 29813, 34174, 102363, 100666, 50709, 22853, 27598, 34178, 40788,
    144828, 52734, 219417, 219450, 119883, 22415, 83075, 54829, 219456, 27695, 75571, 9214, 50768,
    232094, 22448, 48163, 111874, 127135, 33547, 89204, 40848, 209078, 88430, 214889, 54923,
    54956, 63314, 82213, 38381, 63211, 85320, 83246, 22814, 50801, 34755, 164439, 183243, 163404,
    236753, 241977, 219500, 164273, 29915, 119963, 76091, 215066, 86039, 55223, 214427, 23716,
    63261, 9435, 113816, 242900, 80449, 83577, 55232, 32194, 89308, 86030, 53954, 27550, 31116,
    164555, 161221, 213703, 55096, 206985, 52782, 224312, 215142, 155293, 41270, 219692, 23454,
    251590, 49599, 98525, 260733, 215181, 76231, 89711, 28460, 85562, 83323, 164760, 77163,
    225847, 41104, 154147, 28148, 127989, 10285, 219657, 185166, 137300, 170250, 89480, 225992,
    36123, 51297, 55983, 54035, 41370, 100913, 40453, 120424, 1452, 221485, 219578, 23264, 10997,
    248693, 34929, 11930, 25448, 293627, 89004, 122127, 290870, 219856, 38926, 55915, 252657,
    28033, 1027, 221777, 10845, 175465, 231682, 89566, 56163, 215103, 55900, 145520, 82229, 82370,
    49558, 64774, 275314, 144470, 30348, 64810, 160550, 77966, 137937, 11482, 101139, 225056,
    41513, 184146, 226257, 215282, 65239, 146907, 24386, 176488, 25216, 65849, 188780, 165445,
    143160, 136716, 13100, 247169, 12547, 14227, 306164, 159228, 15242, 115055, 15267, 80712,
    114420, 92975, 290992, 67665, 163594, 238125, 216039, 223455, 156303, 159271, 159588, 220246,
    224222, 147406, 219891, 12720, 291029, 13729, 66282, 51587, 55606, 10169, 55749, 35614, 1466,
    241169, 37944, 1274, 152016, 219933, 163073, 89576, 53037, 55358, 92021, 181466, 219712,
    11454, 28795, 238160, 276258, 11171, 219957, 219753, 154160, 221547, 114218, 80643, 1832,
    176753, 25127, 39162, 220005, 98548, 219773, 91951, 195325, 247098, 234896, 120662, 131747,
    131844, 83796, 252420, 2024, 56840, 42171, 161628, 11697, 165380, 3483, 215491, 57806, 247403,
    103556, 134634, 223418, 11767, 57025, 41711, 57860, 136234, 77423, 39301, 24500, 121140,
    220139, 315121, 11965, 29088, 12540, 92896, 58756, 14257, 186168, 185952, 266088, 93005,
    29121, 276483, 230063, 192150, 112457, 128390, 68578, 202675, 165621, 203428, 87563, 58960,
    68022, 102268, 14733, 165680, 48612, 220227, 198300, 12692, 129674, 278042, 118331, 148150,
    53185, 293983, 148174, 130100, 219884, 86436, 106469, 106496, 220281, 303812, 137894, 273022,
    32049, 135318, 230001, 145737, 90409, 203462, 220365, 34036, 202636, 185835, 30118, 24234,
    68908, 318717, 184294, 222650, 318725, 303908, 90491, 78853, 15661, 216292, 119609, 69204,
    81660, 318553, 216463, 287487, 44084, 318749, 291263, 280063, 233356, 318279, 318760, 318779,
    192935, 291440, 220597, 139888, 318798, 217103, 268096, 271517, 264228, 220652, 289508,
    220703, 204593, 302792, 123847, 220764, 71714, 160199, 318807, 318821, 72586, 135625, 202923,
    189596, 292144, 200517, 305818, 140947, 150426, 283665, 214387, 293688, 234087, 318844, 46833,
    8531, 205039, 314599, 61997, 223254, 269550, 21088, 126298, 135935, 47579, 318651, 239987,
    318848, 318872]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [221772, 9102, 63111, 37269, 22372, 221452, 222114, 9269, 119915, 134058, 127377, 187, 28101,
    229962, 98448, 219482, 86296, 224026, 240153, 1395, 111139, 203597, 164493, 172808, 22795,
    144399, 28365, 37605, 243092, 38615, 64786, 215602, 318891, 161795, 221861, 33592, 230824,
    83732, 31305, 23375, 23456, 109689, 114279, 219998, 242260, 12225, 262303, 222502, 221823,
    173415, 2122, 57978, 57991, 85642, 189098, 25679, 132467, 223718, 128513, 13674, 278622,
    232941, 78564, 177065, 87607, 318897, 118974, 318926, 266163, 5530, 318322, 224262, 292127,
    318635, 318388, 229378]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [54774, 119915, 134058, 22372, 27552, 232002, 242972, 80336, 34887, 22619, 255, 98448, 22795,
    37605, 23436, 80437, 127857, 205708, 48444, 31305, 99623, 76613, 76360, 203597, 183863, 720,
    171102, 318891, 15192, 105996, 240835, 118177, 80286, 48263, 86274, 230824, 1179, 144863,
    23458, 234891, 111252, 156548, 251127, 101482, 164919, 262303, 171231, 111661, 144983, 284333,
    251068, 265401, 132467, 41840, 270231, 263022, 203964, 318926, 221872, 314540, 123745, 282601,
    292127, 234380, 131037]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [221772, 22322, 119890, 37555, 221454, 134058, 127080, 104096, 34887, 134819, 237888, 247030,
    119915, 86296, 240153, 219482, 51671, 111139, 127857, 205708, 9325, 33592, 144399, 76609,
    219613, 173706, 112338, 318891, 284333, 15192, 105996, 161809, 48444, 56208, 136211, 23375,
    55645, 23456, 76247, 89445, 3287, 242260, 12225, 65393, 82613, 262303, 171231, 173415, 144180,
    177217, 121049, 137823, 11945, 57991, 144983, 240835, 66067, 85642, 237790, 223436, 265401,
    132467, 53477, 278622, 232941, 78564, 177065, 318897, 303890, 227173, 69297, 266163, 123745,
    45389, 282601, 225376, 318322, 224270, 53678, 292127, 239536, 229378]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [54774, 88356, 40268, 63111, 222114, 40827, 9102, 37269, 187, 242972, 229962, 22372, 80336,
    50736, 172808, 22619, 66, 380, 117853, 27552, 98448, 22795, 28365, 111139, 720, 25423, 104096,
    48263, 230824, 23375, 1179, 144863, 109689, 257847, 251127, 165243, 101482, 111661, 57991,
    118177, 25679, 132467, 68842, 262738, 193631, 234380]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [221772, 22261, 34154, 22322, 37555, 102363, 100666, 219450, 127080, 144828, 40848, 222124,
    27598, 52734, 221454, 187, 219482, 119915, 27550, 63158, 63314, 40788, 83246, 34755, 146643,
    50801, 86296, 85320, 134058, 241977, 267262, 63211, 22448, 31116, 38381, 240153, 252634,
    119961, 23716, 89308, 237888, 249256, 63261, 215066, 318936, 63692, 9325, 164493, 86030,
    48163, 144399, 1395, 51297, 153732, 223573, 33592, 154147, 155293, 243092, 226114, 213703,
    85562, 196376, 38288, 77163, 51671, 1027, 54035, 76609, 111139, 55358, 183190, 83323, 225992,
    36123, 1656, 91656, 170976, 40453, 215155, 10285, 89711, 225020, 215181, 30128, 41370, 170302,
    1201, 127989, 41380, 37944, 219933, 219657, 88681, 12989, 318891, 25448, 98858, 15267, 247501,
    80712, 132371, 186168, 293627, 127857, 122127, 67665, 156303, 159588, 266843, 220244, 219856,
    224222, 232941, 279846, 161809, 177065, 89535, 38926, 56208, 104369, 100913, 120424, 89566,
    23456, 1274, 152016, 55650, 89576, 221485, 145520, 82370, 275314, 144470, 215602, 181466,
    155781, 28795, 247258, 41513, 119104, 318945, 89747, 161101, 220005, 12225, 192102, 176488,
    65849, 261842, 77350, 221823, 50362, 12364, 57806, 56476, 56552, 57860, 147475, 206395,
    136716, 247169, 12540, 14227, 192250, 58025, 98734, 92975, 185952, 102976, 85642, 15311,
    237790, 137860, 192150, 223436, 238125, 166840, 112741, 223620, 121684, 68092, 4707, 106416,
    23793, 293856, 147406, 198021, 238227, 278622, 106496, 220281, 78564, 137894, 273022, 32049,
    156354, 13729, 136211, 63905, 222025, 10161, 35614, 175465, 1452, 111133, 31343, 51169,
    104409, 197802, 214623, 92021, 30348, 11454, 238160, 265771, 276258, 170420, 221520, 225056,
    221547, 3287, 215282, 146907, 312663, 242260, 25127, 155577, 91951, 3397, 247098, 120662,
    12328, 145908, 2024, 65393, 56840, 65876, 82613, 171231, 222502, 219779, 173415, 165380,
    224411, 77394, 252829, 223418, 225110, 11767, 165445, 41711, 195348, 240336, 202590, 78225,
    191600, 121140, 137823, 13100, 296881, 57991, 191878, 159228, 92896, 114435, 266088, 66067,
    276208, 106060, 29121, 171342, 210704, 68022, 112812, 223718, 278042, 118331, 192010, 53185,
    318974, 38065, 214441, 130100, 222604, 115355, 66230, 106469, 220300, 68182, 238337, 318725,
    156819, 69078, 216292, 69200, 94371, 177784, 227173, 69297, 159855, 207689, 233102, 318553,
    318976, 160805, 318999, 318613, 318279, 139699, 184775, 139720, 192935, 293638, 283183,
    304189, 319016, 318493, 186843, 271517, 241828, 228196, 254340, 235273, 319024, 71694, 225376,
    318322, 224270, 17866, 212659, 292127, 72586, 190906, 296570, 248186, 179300, 283665, 318635,
    289863, 262062, 319040, 182606, 8531, 239536, 319063, 314599, 315889, 288289, 19651, 61997,
    319080, 62157, 223225, 319094, 21088, 315982, 315991, 209956, 129117, 47579, 318651, 296315,
    133375, 230553, 318665]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [119890, 75403, 23097, 34887, 209078, 9379, 9269, 163384, 257035, 9800, 22625, 22734, 34803,
    22814, 37260, 83075, 127391, 27782, 236753, 38615, 33608, 9974, 184816, 120604, 63763, 23861,
    102697, 148150, 80449, 214937, 225846, 111959, 134621, 23450, 160550, 100281, 42247, 138406,
    176829, 267470, 77000, 105198, 230063, 225132, 121730, 118107, 49599, 55115, 234875, 28727,
    55637, 134941, 219637, 76247, 41257, 77207, 64802, 114218, 104586, 130406, 1936, 11625,
    302567, 51482, 41712, 65532, 11878, 12564, 147843, 122168, 52014, 249351, 50471, 25679,
    283118, 171479, 225046, 146025, 136303, 53208, 66282, 318245, 15661, 139231, 238501, 303973,
    318593, 198578, 256493, 164140, 240623, 282603, 123846, 167869, 145077, 209727, 276951,
    277097, 254605, 187455, 294827, 293688, 318359, 318502, 158625, 283923, 292671, 319106, 73902,
    97507, 240768, 135934, 267302]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22853, 119890, 34174, 34178, 88430, 34887, 50709, 22814, 209078, 54956, 9800, 33547, 54923,
    82213, 76091, 214889, 55223, 34803, 85546, 83075, 119883, 224312, 86039, 163400, 236753,
    134819, 98525, 53954, 33608, 214427, 225846, 28148, 76231, 23861, 219692, 161221, 129958,
    80449, 120604, 260733, 76247, 23454, 138406, 12547, 306164, 115055, 267470, 240835, 205708,
    223455, 164273, 49599, 146694, 252657, 55645, 231682, 56163, 215103, 82229, 137300, 64774,
    64810, 160550, 89480, 114218, 226257, 1832, 219773, 195325, 131747, 225765, 25216, 161628,
    11711, 3483, 177217, 220081, 200201, 143160, 11945, 11965, 105996, 109996, 114420, 290992,
    105198, 290870, 230063, 265401, 225791, 159271, 225046, 148174, 291029, 66282, 318897, 291082,
    303890, 303908, 15661, 119609, 220421, 291263, 266163, 240615, 217103, 264228, 282603, 228342,
    53678, 318821, 293688, 234087, 293437, 298871, 240768, 260473, 135935, 239987, 319123, 126474,
    288824, 117441]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [119890, 75403, 23097, 34887, 164316, 163384, 54956, 22625, 33547, 22734, 257035, 9800, 34803,
    88399, 37260, 91594, 83075, 119883, 9974, 55223, 27782, 80533, 214427, 55253, 30012, 33608,
    120604, 63763, 23861, 219692, 102697, 22796, 214937, 146694, 225846, 98525, 55749, 111959,
    23254, 134621, 23450, 129958, 267534, 42247, 138406, 12547, 176829, 307534, 306164, 267470,
    240835, 105198, 225132, 164273, 55645, 134941, 55682, 219637, 76247, 82229, 114218, 67611,
    130406, 78053, 219773, 177217, 220067, 220081, 240284, 51482, 65532, 24500, 11878, 127508,
    11965, 114386, 12564, 238070, 122077, 121629, 109996, 319137, 52014, 249351, 265401, 165678,
    225791, 225046, 293912, 53208, 291029, 147437, 291082, 319159, 238501, 303973, 318593, 315316,
    240615, 264228, 167869, 145077, 53678, 209741, 154859, 294827, 318359, 318502, 158625, 283923,
    174861, 73902, 97507, 240768, 267302]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [22853, 22372, 50709, 22415, 22814, 158887, 75571, 22625, 209078, 163384, 9269, 54923, 22734,
    54956, 229962, 55223, 85546, 119883, 31060, 242900, 83577, 127391, 86039, 83075, 28101,
    236753, 98525, 53954, 163400, 214937, 214427, 76231, 80449, 55983, 219692, 148150, 219417,
    184816, 146694, 28365, 120604, 260733, 111959, 215103, 38615, 64786, 89480, 120676, 163494,
    102697, 57978, 12547, 306164, 115055, 147843, 210219, 223455, 118107, 49599, 28727, 28033,
    215142, 23375, 56163, 41257, 82229, 137300, 23454, 64774, 34929, 64810, 160550, 137937,
    114218, 104586, 219773, 195325, 1936, 3483, 302567, 2122, 143160, 25432, 114420, 230063,
    25679, 132071, 102268, 48612, 159271, 148174, 86436, 291029, 66282, 318245, 291082, 303908,
    90491, 15661, 119609, 303973, 192871, 266163, 233356, 164140, 264228, 316450, 123847, 276951,
    316246, 318821, 254605, 150426, 293688, 234087, 46833, 269550, 239987, 126474]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [88356, 22261, 52905, 40268, 75403, 9102, 63111, 22372, 66, 102363, 50709, 37269, 40788, 75571,
    22853, 222114, 219417, 187, 119883, 219450, 40827, 22686, 153141, 27695, 144828, 127058,
    232094, 158887, 172808, 209078, 146643, 380, 48263, 9588, 31060, 267262, 63211, 111874,
    197261, 22795, 27552, 164439, 663, 224026, 55232, 98452, 113816, 163400, 219500, 214937,
    49599, 229962, 63543, 230824, 215066, 242951, 111139, 83577, 85546, 127377, 22619, 181311,
    28365, 22814, 225847, 10285, 55901, 720, 117826, 86359, 117853, 53037, 89308, 185166, 153732,
    23454, 23194, 75696, 83323, 224310, 37605, 219935, 23930, 85556, 38615, 154003, 31848, 41104,
    120604, 154147, 76613, 56163, 215103, 56017, 31453, 76828, 48330, 10997, 257847, 49558, 64786,
    215602, 34929, 77966, 89480, 41711, 32049, 36123, 51297, 38926, 31305, 221777, 23375, 155293,
    41370, 1274, 10986, 145520, 109689, 160550, 137937, 196192, 251127, 165243, 219998, 12989,
    220005, 131844, 83796, 1936, 102876, 152754, 224435, 76979, 205673, 315121, 296881, 122000,
    222291, 25465, 67665, 276483, 210219, 138647, 48612, 3004, 68094, 87588, 24189, 55726, 1586,
    55915, 28033, 1134, 1027, 251608, 127418, 23353, 155271, 31343, 54012, 88954, 92021, 219712,
    28793, 11171, 114279, 215265, 1807, 155718, 176753, 56705, 219765, 207215, 128009, 1930,
    40398, 136234, 315197, 136716, 25403, 138397, 57978, 25423, 57991, 283079, 92275, 230063,
    192150, 238125, 25679, 87563, 243645, 58960, 132467, 68022, 102268, 43553, 224983, 3933,
    111693, 37446, 223455, 283118, 159271, 207492, 128513, 153936, 138974, 161795, 106469, 136311,
    221861, 148313, 12742, 68182, 135318, 66282, 39647, 87673, 84394, 49955, 12974, 262738,
    241693, 319181, 319185, 162798, 319209, 111702, 15661, 318531, 81660, 69297, 259005, 318270,
    192657, 223858, 225235, 304071, 280063, 220442, 178238, 192935, 116636, 274544, 26188, 319218,
    295512, 222901, 53661, 123847, 220764, 318322, 71714, 160199, 318680, 224283, 318702, 259585,
    316246, 107787, 20301, 62157, 235385, 239726, 318414, 88215, 62708, 278358, 133342, 27180,
    319245, 126435, 52412, 230553, 74684, 319255, 318567, 21690, 223531, 188488, 256097]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [54774, 221772, 61, 98421, 50736, 22364, 52914, 22477, 22625, 63314, 31116, 33615, 9325, 33592,
    183243, 232684, 3962, 63223, 215142, 55748, 28405, 111959, 40453, 215153, 41257, 104496,
    23264, 64468, 109901, 266408, 92109, 137689, 78225, 49945, 12540, 14227, 118177, 147843,
    271169, 191951, 318245, 161109, 304189, 206844]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [54774, 98421, 9214, 164273, 50736, 219456, 50768, 54829, 52734, 55223, 27598, 54956, 82213,
    34755, 232511, 63314, 219676, 221463, 164555, 242776, 119963, 215142, 31116, 55096, 111266,
    28405, 215153, 219578, 64348, 13223, 148058, 29915, 262, 33547, 183243, 127221, 252657,
    100913, 40453, 35614, 37944, 54584, 82370, 234891, 34325, 144470, 238160, 196259, 162393,
    92109, 131909, 12540, 14227, 111661, 118177, 224895, 318717, 161109, 91182, 216463, 295597,
    221365]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [221772, 29813, 9214, 22625, 164273, 134058, 222175, 54829, 52726, 63314, 83246, 144399, 23716,
    82213, 34755, 38381, 55223, 27598, 183243, 203597, 213703, 112317, 243092, 145507, 164493,
    9325, 54956, 31116, 119963, 215142, 40453, 232771, 25448, 156303, 220246, 219856, 50801,
    33592, 164760, 1395, 100913, 111959, 37944, 41257, 23264, 34325, 77207, 213734, 275314,
    238160, 234896, 120662, 176488, 202590, 12540, 14227, 132371, 186168, 189063, 118177, 89004,
    122127, 147843, 191951, 159590, 147406, 232943, 13729, 51587, 318717, 318245, 212078, 318279]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [54774, 61, 98421, 9214, 22364, 22625, 50736, 219456, 52914, 37556, 27598, 54829, 52734, 35521,
    164555, 232511, 33615, 242776, 54956, 82213, 215142, 13223, 262, 111266, 183242, 86001, 28405,
    215153, 318891, 158874, 10001, 53985, 252657, 56226, 40453, 64174, 41257, 104496, 248717,
    23264, 234891, 154231, 162393, 137689, 14227, 118177, 147843, 271169, 224493, 161109, 91182,
    265451, 229307, 33300]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [221772, 75403, 40776, 37555, 27598, 9180, 54835, 221454, 54859, 83075, 63158, 222124, 242797,
    9325, 75672, 9355, 9379, 63261, 91461, 131580, 129392, 98392, 40909, 187, 219450, 23097,
    129932, 37260, 22734, 52547, 75715, 27964, 31570, 22579, 83146, 52914, 34224, 38288, 88732,
    55061, 31017, 318452, 158966, 50842, 257035, 55253, 242859, 37243, 100746, 237868, 111635,
    134050, 222175, 86817, 214937, 144399, 86296, 214995, 134594, 9634, 10139, 164373, 63566,
    203204, 55650, 120245, 100946, 56162, 55838, 104346, 237888, 1395, 1656, 104369, 111959,
    10285, 223573, 196376, 100864, 163073, 120337, 41282, 153732, 118007, 49913, 170976, 51296,
    120604, 91045, 164686, 111133, 48383, 23478, 222256, 183190, 184595, 89361, 38194, 86327,
    91656, 127565, 48385, 170288, 215155, 89566, 164493, 237875, 10358, 23450, 215173, 48456,
    23665, 868, 206941, 89527, 237109, 112081, 10720, 1509, 31602, 56208, 55949, 104953, 63905,
    222025, 160930, 98591, 104409, 51671, 120539, 130288, 30128, 55867, 136211, 87363, 89464,
    221547, 51198, 3287, 184656, 237942, 65654, 238181, 226526, 165997, 33919, 1936, 65379,
    226559, 203674, 235527, 64759, 197802, 30348, 173686, 181466, 155781, 89593, 190072, 28814,
    265771, 276258, 113844, 185851, 221520, 197712, 4357, 147068, 238201, 84110, 159168, 215424,
    238208, 130406, 215983, 30353, 23644, 57673, 31701, 56761, 92109, 86397, 101525, 2024, 65849,
    80474, 171231, 200316, 147126, 128102, 200906, 251736, 316210, 56430, 166163, 93646, 51862,
    215505, 42247, 220097, 127502, 195348, 57892, 147475, 185572, 65532, 243153, 127508, 147776,
    29110, 25448, 98858, 284198, 122077, 32302, 31921, 147878, 238092, 238124, 52014, 200285,
    106334, 24653, 171479, 220244, 225158, 192010, 24102, 198017, 238227, 232941, 137894, 237987,
    161809, 147437, 14936, 32557, 115448, 51365, 41513, 109919, 237292, 100584, 185892, 210055,
    133696, 220005, 84128, 185260, 165347, 154274, 131747, 1930, 215689, 144336, 230911, 272839,
    76712, 170455, 236580, 261842, 77350, 85924, 190197, 12354, 290654, 262308, 162743, 252829,
    132275, 170727, 165445, 129986, 65500, 99655, 185375, 12019, 296632, 84172, 102697, 12564,
    247501, 192140, 80712, 251067, 189063, 114431, 134000, 76737, 67653, 183282, 111206, 13285,
    122168, 112461, 112634, 198228, 98940, 235129, 14592, 235540, 223436, 152158, 91089, 58876,
    58890, 249351, 58914, 58495, 135264, 13582, 14706, 195479, 112812, 272878, 290658, 42656,
    159588, 78501, 38065, 145583, 136303, 138302, 147674, 42778, 232188, 12749, 156354, 177065,
    122632, 89044, 24775, 170853, 175454, 192061, 243742, 123216, 225174, 176688, 78688, 105722,
    216098, 238316, 238160, 35738, 219974, 81190, 127732, 91947, 192102, 297630, 145908, 171244,
    2097, 173782, 235790, 109873, 144968, 238070, 92890, 58729, 135129, 159220, 184163, 58025,
    191896, 135153, 147835, 93067, 236256, 15311, 135187, 231490, 78293, 66759, 185708, 135243,
    258658, 105439, 110155, 202621, 2835, 98978, 39504, 221803, 112741, 223620, 156284, 284447,
    59042, 24672, 122455, 119761, 238128, 220281, 122483, 171532, 68212, 14864, 82685, 317288,
    230129, 270136, 156548, 238281, 143197, 202527, 92896, 293627, 85642, 88494, 236316, 213792,
    183304, 256327, 287319, 156204, 260893, 284416, 223718, 24663, 253112, 248784, 222064, 101869,
    319274, 319284, 238357, 238383, 115690, 154508, 192495, 295213, 319159, 216292, 238416,
    319298, 26036, 139227, 69297, 274514, 15682, 238501, 303973, 233102, 233119, 319316, 223814,
    222725, 15835]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [211634, 69484, 285492, 139463, 111386, 139516, 223854, 272290, 233235, 233289, 233302, 116239,
    238607, 253714, 85751, 238614, 319331, 16213, 198552, 178176, 203172, 70004, 318593, 306452,
    216620, 319344, 148854, 238649, 116470, 300786, 291247, 162011, 318279, 167275, 319369,
    319386, 319396, 192935, 116653, 319416, 149048, 203476, 186490, 30576, 227533, 149117, 91220,
    101948, 202183, 186536, 227706, 221657, 238694, 238716, 94684, 299645, 319438, 238748, 16859,
    238757, 116870, 238787, 82821, 70495, 315485, 247863, 244660, 204384, 318493, 222867, 222883,
    204413, 140123, 289373, 190733, 233548, 238821, 319453, 140153, 238857, 95290, 196648, 196411,
    238908, 238918, 238931, 197107, 238970, 239001, 273553, 71443, 209902, 268312, 319459, 209645,
    6413, 71458, 217162, 140299, 26333, 318302, 217259, 143625, 157567, 316450, 302762, 319024,
    222966, 59946, 26387, 123846, 220748, 146512, 132778, 300558, 210452, 224270, 145077, 209727,
    298295, 17866, 319483, 146198, 316510, 71878, 289639, 204699, 72073, 239142, 319500, 82931,
    228483, 204705, 316837, 239164, 217607, 239199, 239203, 244994, 150110, 124283, 288151,
    319517, 193947, 99337, 72365, 88007, 264290, 292127, 124592, 124612, 96027, 296570, 35105,
    319522, 319548, 60404, 319564, 18633, 319580, 319584, 319608, 136386, 158254, 152542, 187534,
    72766, 150494, 319617, 283665, 284304, 262062, 158283, 231548, 239283, 239306, 158324, 158340,
    283735, 130674, 179496, 304519, 318346, 319643, 39889, 319650, 319668, 61037, 61103, 39928,
    316546, 221007, 53683, 282654, 194195, 202351, 254910, 317794, 96845, 146288, 283876, 318359,
    172287, 262084, 150749, 292242, 316583, 239440, 292287, 125421, 8531, 318502, 239503, 229040,
    239536, 316593, 230368, 314599, 315889, 288289, 302318, 221114, 179840, 214751, 319684,
    245822, 282494, 133114, 125749, 141574, 319697, 319714, 269364, 73479, 239584, 172791, 239625,
    218648, 230784, 239635, 191056, 319106, 319729, 205326, 239653, 229381, 237027, 239740,
    316657, 239754, 319748, 239779, 206757, 319773, 53858, 239893, 240756, 62569, 315991, 47451,
    316006, 319780, 319793, 318119, 119473, 142332, 239951, 239964, 272196, 307134, 318651,
    319821, 229701, 219097, 319838, 214588, 237621, 27222, 180970, 197552, 223529, 240785, 319843,
    319858, 299293, 229812, 182897, 316109, 109128, 319880, 255874, 109158, 319901, 319912,
    229853, 319921, 202127, 195083, 30867, 300600, 319946, 75106, 240101, 188471, 277928]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [38256, 22257, 80221, 9080, 27450, 82038, 63119, 29840, 127018, 37299, 85308, 9137, 22448,
    248686, 134115, 205, 235652, 91410, 83110, 143027, 164278, 113750, 9224, 127159, 127080,
    131331, 100694, 9263, 33548, 63211, 206206, 52536, 49599, 146725, 54912, 9974, 146643, 22666,
    262249, 225987, 222148, 27812, 55162, 31167, 234818, 27604, 38348, 155093, 275240, 9661,
    48263, 55115, 63548, 144847, 230831, 133618, 266926, 247037, 303378, 38613, 111939, 86807,
    127433, 27523, 38927, 38752, 170304, 34511, 30329, 10772, 82186, 1256, 83590, 213680, 30082,
    191336, 76678, 109571, 117780, 81038, 104417, 266023, 91742, 226112, 127391, 28171, 42204,
    104772, 36123, 51688, 40449, 56000, 241169, 88930, 80814, 41392, 173182, 930, 219553, 10815,
    93614, 220054, 2618, 56874, 173765, 133996, 198197, 80397, 54533, 225846, 154147, 120407,
    51161, 1429, 219618, 51169, 76247, 23147, 35645, 92690, 170637, 82283, 288939, 225765, 28484,
    1964, 81237, 90062, 144959, 215491, 195300, 41712, 38817, 48550, 42365, 176417, 241247,
    220144, 241200, 25525, 122109, 121631, 77504, 68639, 319955, 129661, 118336, 265419, 172844,
    234875, 31804, 51282, 75882, 103443, 38709, 76598, 63942, 75837, 55807, 202461, 38594, 12155,
    221967, 256920, 98832, 232771, 120842, 252306, 316196, 231453, 103538, 92769, 236871, 165399,
    57029, 30420, 11806, 130348, 11301, 29085, 38018, 231466, 77497, 147510, 90158, 163572,
    106011, 13222, 92976, 144994, 147566, 241343, 181729, 181557, 238301, 114510, 112654, 240416,
    50471, 93897, 53155, 306212, 252958, 156249, 114617, 165678, 14747, 309528, 101813, 220223,
    128511, 278042, 144720, 223735, 301682, 67051, 106455, 278622, 175627, 166964, 240850, 85970,
    12838, 319976, 304189, 178697, 228056, 304203, 319992, 86730, 311639, 241382, 320010, 320026,
    320047, 212587, 228304, 283385, 211251, 17894, 160230, 316480, 228413, 320060, 295664, 124567,
    124578, 268854, 96083, 124849, 153711, 204959, 241440, 283811, 302027, 218092, 125450, 315833,
    313676, 303536, 46902, 317022, 179837, 315877, 292329, 278318, 19585, 269261, 317037, 125807,
    231308, 241491, 73818, 73839, 117119, 320077, 97507, 180294, 202391, 308380, 316024, 241504,
    317049]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [30, 230800, 104120, 52726, 126984, 9269, 160452, 127140, 426, 27488, 214790, 22428, 9214,
    164341, 89379, 258503, 63687, 54344, 119809, 284, 91902, 138975, 35310, 120090, 134834,
    184133, 23845, 183521, 225046, 246930, 1365, 57637, 136682, 24293, 76609, 41380, 117869,
    76416, 114173, 56095, 112035, 129590, 65517, 166244, 318974, 159600, 4082, 156341, 100073,
    236707, 315621, 316948, 152639, 261142]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [40, 88369, 52726, 9269, 40828, 215079, 63726, 22428, 9214, 219482, 34803, 127170, 164576,
    127115, 119809, 119961, 88399, 214790, 134835, 86953, 240207, 55305, 262667, 109657, 23552,
    54344, 63273, 33592, 38371, 91902, 76609, 25403, 200331, 176829, 57230, 173541, 80533, 31116,
    28379, 34860, 23861, 80431, 41380, 114173, 219637, 114129, 137430, 102884, 221823, 238062,
    50362, 104716, 258654, 243364, 183899, 122127, 247515, 290805, 58151, 171342, 53185, 318974,
    159600, 243693, 147406, 4082, 171500, 115355, 166927, 317738, 61311, 294441, 158625]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [30, 104120, 52726, 40828, 160452, 127140, 40884, 22428, 9214, 88399, 214790, 54344, 127115,
    119809, 258503, 219482, 151960, 76671, 89379, 284, 38371, 91902, 33592, 9500, 120090, 23845,
    183521, 88919, 86664, 165698, 138975, 40915, 35310, 172803, 170081, 134835, 57637, 23861,
    76609, 23254, 232153, 64195, 219637, 112035, 114129, 102884, 267534, 137723, 65517, 127833,
    32257, 2903, 136272, 53185, 318974, 159600, 256980, 217986, 316948, 294441, 152639, 85148]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [30, 40, 230800, 104120, 160452, 126984, 426, 164265, 9269, 219482, 33592, 63687, 63273, 31116,
    134835, 155560, 86098, 127103, 23845, 91902, 183521, 109696, 76609, 80431, 41380, 117869,
    114173, 86960, 215445, 236852, 320089, 11260, 127833, 166244, 171342, 53185, 318974, 159600,
    4082, 156341, 316948, 158625, 108765, 230553]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [40, 22257, 22322, 34154, 27499, 37299, 119890, 91410, 144828, 127080, 246916, 134125, 214790,
    9206, 22515, 83110, 63314, 48163, 27782, 219438, 219482, 22448, 34803, 127115, 63211, 80533,
    31221, 164316, 9800, 9974, 215087, 146643, 40788, 33592, 119961, 153549, 33858, 38381, 164576,
    76164, 191336, 225020, 75625, 33608, 55115, 100709, 63273, 11062, 109657, 119915, 127170,
    54533, 28379, 120257, 213680, 31116, 36123, 51161, 215196, 226114, 85562, 240207, 23552,
    22740, 234875, 89915, 1679, 63763, 40453, 266926, 129958, 129982, 109571, 22796, 1636, 127404,
    154147, 104940, 23851, 76609, 55682, 38752, 249256, 99945, 996, 1201, 219618, 131766, 127989,
    170504, 89576, 219637, 41257, 91740, 41712, 138406, 200329, 176829, 183897, 57230, 92975,
    105198, 12581, 110029, 58153, 121730, 171452, 192199, 173541, 225046, 133770, 293856, 147406,
    118336, 215916, 171500, 115355, 2135, 225846, 164692, 50284, 23861, 64021, 23456, 51169,
    64195, 221485, 134621, 76247, 64035, 64739, 88681, 77207, 275314, 92520, 64858, 114189, 89623,
    232591, 318945, 173723, 89747, 78053, 155577, 256920, 317425, 297314, 231443, 50362, 56874,
    267534, 39252, 29015, 48420, 56476, 240284, 215536, 38817, 206395, 251751, 104716, 307534,
    121629, 66661, 13179, 319137, 185952, 127857, 122127, 240390, 290805, 185978, 198197, 13341,
    137860, 192150, 13344, 316782, 67825, 240416, 225025, 225132, 215840, 210704, 118107, 68680,
    78399, 222492, 53185, 318974, 224222, 24081, 23793, 66230, 278622, 106496, 3058, 148183,
    56107, 104437, 38589, 55637, 23254, 55672, 1496, 91933, 63824, 38594, 145520, 214623, 51351,
    64827, 11454, 170420, 219957, 35881, 35724, 93493, 51737, 89974, 171071, 235034, 215305,
    146907, 66503, 242260, 207376, 225860, 93614, 3397, 103982, 137430, 256260, 215445, 12328,
    225765, 102884, 215466, 39203, 82613, 222502, 262146, 173415, 92769, 56376, 3462, 50666,
    41473, 177217, 40442, 223418, 56552, 51482, 165503, 240336, 215358, 121140, 13100, 104736,
    114386, 258654, 186151, 12540, 14227, 57991, 191878, 138430, 57232, 249304, 132371, 215744,
    266088, 101688, 237790, 181729, 114510, 191951, 121684, 176968, 165678, 153368, 253252,
    278042, 118331, 214441, 14818, 110261, 53208, 191755, 177396, 273038, 238337, 154495, 317457,
    320107, 69276, 69292, 159855, 241743, 198578, 306439, 318999, 53586, 167239, 221920, 216677,
    174195, 70223, 70230, 304189, 240623, 241828, 228214, 204559, 254340, 235273, 233706, 217321,
    30611, 217338, 217388, 225401, 212622, 316480, 320116, 72586, 292136, 294296, 152817, 317738,
    294827, 292223, 202332, 153711, 320129, 73067, 319040, 8597, 230359, 315877, 266353, 319063,
    19557, 195901, 174861, 261158, 176077, 150846, 296606, 20321, 97507, 260258, 320146, 21088,
    240768, 209956, 267302, 21297, 133356, 219065, 21363, 307159, 230553, 320174, 219129, 318665]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [235652, 29840, 85304, 54375, 27523, 9263, 248686, 22625, 31059, 9269, 206206, 30012, 38326,
    54344, 133618, 88399, 303378, 143027, 54912, 230832, 34911, 247037, 38615, 144235, 9329,
    184805, 184585, 11098, 155093, 9661, 146694, 10031, 63701, 48439, 206088, 242123, 205, 183140,
    214427, 55593, 51688, 127433, 80431, 88930, 127391, 35893, 81134, 2618, 133996, 90158, 192250,
    319955, 2990, 257929, 66180, 223735, 123054, 4082, 48263, 38709, 240895, 91902, 120407, 41380,
    85892, 80814, 83590, 41120, 104998, 104586, 265346, 56732, 81237, 90062, 241666, 23790,
    173765, 85943, 302567, 30428, 42365, 25388, 231466, 25525, 93695, 144994, 66096, 189089,
    50471, 132463, 309528, 123029, 138261, 106455, 242156, 171808, 320177, 164140, 320207, 216711,
    320210, 271698, 254431, 315695, 250987, 33016, 293688, 320224, 172243, 314235, 158625, 312504,
    313676, 81937, 292671, 117119, 202391, 62597, 218986]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [100666, 27450, 301, 76207, 85320, 54344, 30012, 9269, 172803, 38326, 83246, 55223, 215011,
    241977, 34840, 63666, 144235, 143027, 267262, 88399, 27550, 50801, 83169, 146694, 163384,
    63692, 77163, 51688, 100913, 206088, 66180, 225992, 214427, 9661, 184585, 38926, 35614,
    109697, 80431, 152016, 55358, 83586, 144470, 23770, 166840, 225791, 4707, 257929, 266843,
    123054, 219856, 83954, 279846, 40828, 10169, 37944, 1274, 85892, 23120, 89711, 225056, 65685,
    67611, 171080, 80880, 64942, 25127, 12225, 247098, 83657, 234985, 85943, 220067, 30428, 57860,
    112155, 318891, 267470, 115129, 106060, 66732, 189089, 32387, 175775, 68022, 14733, 171404,
    68092, 106363, 138953, 106416, 42744, 207563, 318245, 291062, 207618, 318553, 295030, 139699,
    228196, 71694, 217350, 318322, 124633, 150384, 314235, 218159, 317857, 81937, 218630, 126129,
    218697, 129065, 62597, 133375]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [235652, 100666, 37830, 75466, 27670, 76207, 85304, 27523, 54344, 206206, 241977, 31059, 172803,
    119809, 54979, 75645, 83246, 88399, 303378, 144235, 143027, 81036, 34911, 296674, 155093,
    184805, 184585, 11098, 63692, 146694, 50992, 38926, 10031, 100913, 55358, 206088, 300113,
    63701, 55593, 51688, 1274, 83590, 90158, 225791, 2990, 257929, 266843, 123054, 83954, 241373,
    40828, 48263, 214427, 57637, 10169, 85892, 41203, 88930, 80814, 41120, 83640, 104791, 159380,
    225056, 104998, 65685, 258104, 56732, 236221, 234985, 90062, 241666, 23790, 85943, 133996,
    50373, 30428, 82636, 112203, 296881, 25388, 318891, 231466, 267470, 93695, 144994, 189089,
    14733, 138261, 13665, 249416, 42744, 106455, 25774, 279846, 156809, 241082, 320177, 164140,
    320207, 241093, 298156, 193243, 320210, 228196, 249853, 271698, 268455, 258167, 250987,
    286017, 320224, 314235, 290026, 320252, 312504, 313676, 218630, 304695, 62597, 242627, 133375,
    292887]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [100666, 27450, 301, 76207, 22625, 206206, 35499, 30012, 215011, 241977, 9269, 38326, 83246,
    27523, 34840, 144235, 38615, 27550, 184805, 127391, 183140, 63692, 267262, 77163, 51688,
    100913, 242123, 66180, 63701, 9661, 38926, 80431, 152016, 83586, 23770, 90062, 77380, 15267,
    192250, 166840, 225791, 266843, 219856, 146025, 106455, 279846, 48263, 215066, 240895, 1027,
    10161, 41380, 37944, 1274, 23120, 104586, 171080, 64942, 25127, 12989, 241674, 221823, 85943,
    302567, 112155, 42365, 235709, 318891, 215738, 147510, 258743, 77000, 144994, 106060, 32387,
    50471, 25679, 175775, 138953, 4082, 278732, 207563, 318245, 291062, 207618, 244343, 171808,
    256493, 139699, 164140, 228196, 268454, 71694, 217350, 318322, 123914, 276951, 277097, 150384,
    248186, 293688, 158625, 313676, 317857, 218198, 81937, 317959, 292671, 126129, 218697, 117118,
    242627, 133375]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [22257, 27510, 22330, 80221, 88369, 37830, 37299, 119890, 85308, 235652, 214790, 75466, 22448,
    9214, 127080, 91410, 205, 143027, 54375, 144235, 22428, 127140, 127159, 248686, 52726, 40884,
    100694, 40788, 119915, 22666, 63186, 172803, 109520, 246916, 206206, 27670, 75645, 31059,
    54344, 219482, 119809, 119961, 164316, 146643, 34803, 27523, 80533, 127115, 9800, 155093,
    134835, 55162, 184805, 275240, 40828, 40915, 54979, 38371, 55115, 34911, 88399, 146694,
    164576, 75625, 38348, 9523, 230832, 63701, 247037, 27812, 11062, 11098, 257546, 191336, 27782,
    33592, 89379, 300113, 240207, 9500, 144440, 164399, 81036, 91902, 51161, 83590, 164638,
    206088, 38542, 48263, 184585, 55593, 99945, 10031, 55682, 226114, 23544, 109571, 50992,
    104772, 36123, 38927, 63763, 34860, 1201, 38752, 170504, 674, 41120, 76678, 133996, 22796,
    48439, 89915, 54533, 154147, 50284, 219618, 23861, 76609, 88919, 114173, 23456, 91933, 23729,
    219553, 308642, 173765, 176829, 173541, 133770, 243693, 147406, 25774, 234875, 225846, 103443,
    57637, 38709, 1429, 38729, 170305, 51169, 64195, 85892, 1496, 41203, 88930, 64035, 80814,
    173182, 207041, 114189, 159380, 225860, 56732, 256920, 12328, 152727, 171214, 81237, 220054,
    90062, 241666, 23790, 50362, 267534, 56376, 39252, 262170, 177217, 40442, 163238, 223418,
    50373, 50399, 104716, 200331, 231466, 183897, 90158, 57230, 200923, 92975, 122127, 247515,
    290805, 144994, 176548, 189089, 240416, 52026, 4011, 2990, 121730, 153368, 257929, 222492,
    123054, 318974, 224222, 138261, 13665, 118336, 215916, 144546, 82318, 55645, 109697, 23254,
    1256, 63819, 219637, 134621, 76247, 76828, 91740, 1312, 88681, 129958, 83640, 104789, 219731,
    171029, 35881, 93493, 232591, 236826, 51737, 105006, 165243, 171071, 215269, 159154, 50336,
    146907, 80880, 215639, 2337, 78053, 12155, 93614, 3397, 127764, 282995, 1964, 234985, 38628,
    102884, 39203, 252306, 65876, 297314, 316196, 222502, 231443, 92769, 3462, 85943, 31902,
    66577, 30428, 51482, 196754, 38817, 81280, 82636, 11301, 215358, 112203, 220144, 241200,
    25388, 114386, 258654, 243364, 242123, 12540, 13143, 57991, 191878, 164040, 283024, 25525,
    189010, 57232, 25544, 66686, 93695, 241301, 240390, 147566, 198197, 13341, 34912, 66096,
    137860, 181729, 316782, 267585, 195456, 295119, 177346, 267607, 53155, 306212, 265401, 211860,
    165678, 309528, 210880, 253252, 121744, 53185, 23793, 214441, 171500, 265419, 110261, 106455,
    278622, 211933, 66265, 122596, 265780, 83979, 290172, 67269, 316785, 122750, 320258, 77736,
    154403, 242156, 273038, 278888, 320286, 241743, 203284, 207944, 320291, 119364, 318999,
    250580, 320177, 206747, 320306, 216677, 259291, 164140, 320207, 216711, 145410, 254340,
    271698, 268455, 30611, 217338, 225401, 301790, 254431, 240644, 45861, 258167, 124567, 33016,
    317738, 295829, 212867, 153711, 242496, 217986, 8226, 172217, 320129, 320224, 172243, 260087,
    320322, 294441, 8597, 312504, 313676, 290724, 19585, 174861, 176073, 189672, 36877, 125702,
    320337, 144095, 73818, 73839, 97500, 117119, 320077, 266888, 288695, 237568, 62597, 88165,
    292887, 219129, 199860]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [30, 38256, 9080, 63119, 134115, 164278, 82038, 9137, 83110, 151921, 133618, 29840, 80228,
    33548, 160452, 111939, 127018, 52536, 30329, 222148, 225987, 27604, 127433, 266926, 10772,
    301682, 38276, 49599, 63548, 120407, 164746, 120546, 35645, 10815, 144959, 215491, 183051,
    50471, 14747, 136272, 278042, 159600, 315159, 280456, 125450, 199671]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [40, 34154, 100666, 27499, 22515, 215079, 144828, 38276, 76207, 296674, 76164, 83582, 48163,
    153549, 31221, 63314, 1679, 266926, 293856, 241373, 63273, 31116, 127170, 40453, 31673,
    251723, 37919, 12581, 177004, 4681, 225046, 249416, 164692, 56107, 55976, 10169, 120407, 1274,
    221485, 214623, 176439, 51351, 170420, 35724, 225056, 137977, 53085, 103982, 236221, 90081,
    50666, 240284, 240336, 12520, 110029, 192150, 58153, 13344, 67825, 14733, 14747, 127887,
    278042, 83954, 66230, 3058, 191755, 317457, 167239, 174458, 250987, 290026, 320252, 315877,
    266353, 218630, 296606, 20321, 97507, 288677, 296249, 242637]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 48163, 215079, 29840, 75843, 222148, 151921, 80228, 76207, 111939, 103767, 27604, 225987,
    104417, 100888, 275745, 293856, 241373, 80397, 55976, 55791, 40453, 129564, 86953, 243119,
    10772, 296723, 177004, 225046, 83954, 159600, 249416, 214831, 49599, 229978, 63548, 164746,
    221487, 120546, 112035, 176439, 51351, 82518, 203856, 282976, 144959, 183051, 253204, 14733,
    14747, 127887, 4681, 136272, 4104, 266739, 171594, 167239, 280456, 312364, 19012, 224134,
    306136, 320353, 288677, 242637]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [40, 82038, 63119, 9137, 29840, 22513, 134115, 22625, 48163, 215079, 38613, 83110, 9329, 133618,
    27604, 63314, 31221, 153549, 234818, 28379, 266926, 86953, 109657, 33548, 225987, 127170,
    127433, 104417, 127391, 23552, 2618, 56874, 106011, 181553, 225046, 31116, 63548, 224960,
    80397, 120407, 221485, 35645, 77207, 214623, 176439, 11454, 265346, 120842, 240284, 48550,
    240336, 138430, 92976, 291003, 112607, 110029, 192150, 58153, 13344, 50471, 14747, 278042,
    223735, 3058, 291026, 227093, 167239, 174195, 174458, 250987, 259879, 224134, 320252, 320383,
    296606, 97507]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [40, 9116, 29840, 27450, 63119, 134125, 85304, 91410, 48162, 83110, 54895, 9269, 248686, 22625,
    63314, 30978, 75625, 206206, 54936, 219482, 31116, 219438, 33592, 9329, 33548, 63273, 48263,
    469, 226012, 184805, 22477, 27523, 155093, 215087, 183243, 63726, 266926, 497, 317399, 114077,
    134835, 226058, 38615, 23620, 55162, 247037, 75585, 63701, 1256, 11098, 153561, 55305, 262667,
    41051, 183140, 55115, 9661, 86807, 251656, 31385, 226145, 23456, 266023, 91805, 83586, 191328,
    109657, 23552, 222211, 76609, 131764, 197655, 226114, 213680, 223559, 41128, 127170, 1636,
    28379, 80431, 41380, 88940, 80814, 215196, 127391, 10938, 144736, 89915, 10031, 1201, 219618,
    56000, 38752, 10986, 89576, 76828, 31359, 223609, 48439, 996, 104772, 104437, 104940, 127433,
    241169, 63824, 41257, 23147, 164606, 219553, 10815, 2618, 147406, 51688, 127404, 120407,
    64195, 10660, 35645, 80830, 164823, 252798, 232591, 265346, 215466, 221823, 25254, 50362,
    165008, 41473, 42365, 25403, 242123, 25525, 241301, 185978, 110029, 58153, 50471, 216063,
    231813, 319955, 2990, 121730, 111280, 66180, 223735, 148150, 133770, 146025, 166400, 1335,
    82318, 28365, 2143, 56107, 91674, 120582, 63997, 202461, 221485, 88681, 315092, 77207, 64786,
    275314, 92522, 51351, 64838, 11454, 207041, 243218, 35881, 100281, 81130, 241648, 173723,
    312663, 30236, 185275, 236277, 288939, 137682, 56840, 90062, 241674, 222502, 56874, 290788,
    109829, 241247, 57991, 147510, 226794, 25467, 147817, 258743, 57232, 249304, 106011, 122127,
    144994, 316782, 4463, 232727, 315208, 243613, 171342, 240416, 191951, 166358, 68639, 54187,
    129661, 153360, 29207, 53185, 214441, 4082, 215916, 226490, 278732, 106455, 211933, 137882,
    215578, 10184, 28049, 55645, 55672, 63842, 215602, 93493, 104586, 165243, 207039, 114296,
    1811, 171078, 93614, 13017, 147234, 137430, 215445, 232771, 31725, 28484, 175660, 38628,
    65859, 297314, 262146, 320089, 77380, 302567, 51786, 295143, 226209, 87070, 274877, 48550,
    38018, 316753, 104736, 186151, 13143, 215738, 105117, 147566, 13341, 191389, 222454, 105385,
    43816, 226913, 36023, 232882, 161756, 85652, 210644, 249374, 25679, 215840, 176968, 42583,
    153345, 122397, 230099, 313071, 278042, 138953, 91134, 67051, 273038, 318245, 291062, 154464,
    156799, 253528, 94338, 216277, 207593, 139076, 227093, 238451, 233063, 203978, 69292, 241744,
    317474, 69432, 285453, 69447, 317506, 69694, 320386, 148724, 320406, 304071, 244343, 49056,
    171808, 315307, 119364, 167239, 164140, 320207, 16525, 223904, 70841, 304189, 244765, 241382,
    193282, 320047, 206844, 316475, 276951, 84793, 160230, 316480, 240927, 315695, 72594, 233881,
    268854, 286017, 248186, 295805, 317738, 320430, 150519, 315716, 293688, 320432, 153711,
    280699, 228844, 320451, 125120, 72931, 72956, 89183, 61211, 204959, 241861, 61311, 218060,
    241884, 19271, 277329, 73067, 172269, 265615, 218098, 292262, 158625, 8597, 313676, 223162,
    317022, 315877, 280916, 292329, 218194, 81937, 292671, 231314, 182726, 97507, 142046, 255322,
    218934, 316024, 218986, 224756, 201215, 108765, 230553, 320174, 234716]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [38256, 22257, 82038, 126984, 104120, 27570, 232511, 205, 235652, 9137, 284, 113750, 136890,
    22448, 38371, 164265, 9263, 224017, 226089, 262249, 234818, 54560, 426, 9974, 31167, 38402,
    161540, 303378, 54912, 49599, 316180, 209078, 109571, 27604, 23331, 38927, 104417, 91742,
    34511, 114129, 225987, 117780, 80397, 36123, 3221, 75837, 930, 162518, 13603, 118336, 230831,
    99945, 155250, 31804, 1546, 63887, 38709, 63942, 55606, 226166, 109696, 76247, 55510, 80864,
    92734, 225765, 261287, 83678, 120823, 287110, 316196, 231453, 195300, 133996, 258721, 155560,
    57017, 43185, 176417, 220144, 122109, 121631, 163572, 92976, 114510, 309528, 220223, 128511,
    42683, 224188, 228056, 304203, 311639, 254340, 217350, 228405, 124578, 316736, 320479, 19585,
    231308, 241501, 255217, 180294, 202391, 308380, 229619, 126424, 21690]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [22261, 27499, 127080, 22515, 214790, 34840, 426, 35499, 38371, 241977, 49599, 34911, 38326,
    242820, 109571, 119963, 54560, 226, 9800, 34803, 215011, 9974, 31221, 40453, 127115, 63475,
    63763, 23851, 120257, 211775, 164428, 267262, 64021, 37944, 11062, 222252, 55510, 209078,
    111267, 23331, 54532, 91740, 129982, 200329, 192250, 225132, 173541, 118336, 166927, 119915,
    1679, 127989, 23120, 219521, 203840, 224064, 171071, 23770, 162518, 261901, 29015, 56552,
    57978, 13179, 92975, 138487, 211320, 165678, 118107, 192199, 222492, 318974, 23793, 53208,
    66282, 215066, 99945, 234875, 36123, 164692, 38589, 1027, 41370, 51161, 134941, 219637, 64035,
    64739, 145520, 52961, 225020, 81086, 214623, 64827, 64858, 51737, 311886, 119104, 287259,
    235034, 146907, 66503, 256260, 152754, 102884, 39203, 317425, 219779, 223418, 173443, 112155,
    82636, 165503, 240336, 109809, 104716, 12540, 176829, 183897, 138430, 15267, 203879, 66661,
    132371, 127857, 12581, 230063, 32387, 67825, 159565, 283118, 153817, 206465, 130100, 115355,
    106496, 3058, 207563, 222637, 207618, 69276, 5255, 192761, 318999, 318613, 192871, 273172,
    84516, 32750, 216677, 174195, 184775, 86730, 311639, 241828, 233706, 30611, 217338, 174449,
    320116, 292136, 150384, 282671, 73097, 135777, 205012, 320383, 320488, 317959, 296606, 218697,
    117118, 133367, 133387, 219065, 130909, 318665]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [22257, 82038, 27499, 37299, 119890, 127080, 235652, 22515, 205, 31059, 214790, 22448, 27604,
    117780, 143027, 54375, 38326, 34911, 127115, 109571, 38371, 119963, 31221, 225987, 9974,
    34803, 133618, 146694, 184585, 40453, 303378, 54912, 22796, 63763, 23851, 27782, 63211, 36123,
    11062, 146725, 54533, 38927, 91902, 104417, 114173, 91740, 120257, 240207, 316180, 200331,
    231466, 173541, 9263, 230831, 50992, 55593, 80397, 31804, 225846, 164692, 23861, 127989,
    109665, 252306, 195300, 41712, 165528, 176829, 90158, 121629, 93695, 159128, 247515, 198197,
    309528, 128511, 192199, 318974, 118336, 171500, 115355, 119915, 38709, 38589, 50284, 51161,
    64021, 219637, 76247, 64739, 145520, 214623, 64827, 171029, 35893, 51737, 105006, 242229,
    318945, 171071, 226181, 235034, 146907, 78053, 256260, 225765, 81237, 220054, 102884, 65876,
    316196, 231443, 92769, 133996, 87418, 57017, 43185, 38817, 206395, 165503, 104716, 12540,
    183897, 138430, 122109, 92975, 92976, 291003, 127857, 12581, 240390, 290805, 181557, 112654,
    67825, 252958, 156249, 165678, 110210, 101813, 220223, 3058, 291026, 238464, 238519, 5255,
    250580, 116427, 320306, 228056, 86730, 311639, 254340, 233706, 172243, 320383, 278318, 19585,
    174861, 73839, 117119, 202391, 126424, 219065]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [82038, 27499, 126984, 22372, 22364, 232511, 31059, 27604, 27570, 117780, 22515, 54822, 75571,
    136890, 35499, 426, 98452, 38326, 49599, 31424, 9263, 9974, 112317, 172808, 23851, 164265,
    119914, 109696, 55312, 222252, 242820, 120091, 54532, 215089, 10997, 250429, 120257, 257847,
    162518, 94214, 48612, 209078, 111267, 23331, 155250, 31804, 38589, 3221, 41104, 55606, 226166,
    41370, 127989, 83337, 76452, 211775, 76678, 171029, 232684, 34956, 191839, 57978, 263266,
    15267, 138487, 12581, 230063, 132463, 313349, 42683, 192199, 118336, 166927, 13738, 66280,
    164439, 234875, 164692, 77173, 51161, 64021, 52961, 81086, 226298, 35893, 287339, 112335,
    80864, 171139, 152754, 65815, 102884, 155560, 144290, 165399, 57017, 43185, 82636, 165503,
    176417, 222291, 138430, 92275, 92976, 181557, 192293, 214107, 267578, 32387, 3926, 171452,
    283118, 153817, 4099, 291026, 224188, 207563, 320499, 318558, 233167, 84516, 280135, 32750,
    228058, 268466, 174449, 198882, 135697, 172243, 218697, 229641, 126424, 219065]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [75403, 9116, 37199, 63119, 22364, 22372, 22423, 54859, 22477, 127058, 242776, 22625, 158887,
    98421, 119914, 91461, 27570, 50910, 232485, 172808, 35499, 284, 28101, 75674, 9355, 22814,
    235476, 187, 127034, 52547, 38311, 242687, 48304, 22613, 52914, 48263, 89218, 98452, 22795,
    75696, 35290, 215079, 63726, 160904, 163400, 226091, 31278, 38360, 267313, 33615, 214937,
    55131, 563, 9634, 160464, 27794, 164385, 23331, 164404, 134604, 237868, 38394, 275222, 164459,
    153121, 215046, 3221, 64146, 89535, 119708, 114077, 164439, 31305, 127433, 226166, 111959,
    23456, 10223, 53037, 55901, 31453, 89412, 76828, 41104, 55606, 1274, 54012, 83577, 23930,
    112317, 127377, 136179, 144750, 10720, 190022, 113831, 302226, 155250, 197655, 100792, 145507,
    215200, 28183, 85556, 55402, 129982, 117853, 49558, 109696, 50957, 32198, 219549, 80591,
    35591, 86359, 317419, 23194, 82334, 98591, 23375, 215089, 41257, 222256, 185166, 34325,
    257847, 31461, 181397, 54532, 164663, 153570, 10997, 214016, 201546, 76538, 1636, 225847,
    251608, 10986, 64739, 120257, 232569, 320524, 77173, 801, 219530, 64284, 55748, 195267, 89322,
    64021, 25076, 103943, 98795, 287339, 211299, 78005, 121445, 111177, 137921, 34929, 86984,
    165138, 64810, 219731, 196192, 209223, 183029, 89956, 11508, 165243, 119111, 112261, 272822,
    191652, 77986, 165997, 165256, 215265, 81136, 232684, 215305, 30353, 101504, 144170, 209177,
    56380, 134658, 57017, 278840, 320540, 258555, 136597, 205673, 242285, 166255, 43258, 241247,
    109809, 232694, 222291, 104903, 12043, 48458, 226298, 89456, 102786, 34956, 155718, 28004,
    11614, 137369, 232771, 28484, 1966, 162518, 164919, 120676, 170686, 51762, 3462, 30404, 48431,
    230714, 129574, 159108, 197851, 165399, 51808, 191855, 25308, 57108, 130356, 316378, 42294,
    236007, 206612, 166272, 25388, 24065, 56637, 29110, 25465, 66051, 78263, 181703, 92913,
    279298, 286877, 138487, 106212, 177535, 41796, 93929, 176660, 248728, 320559, 29292, 317288,
    13903, 172844, 112957, 190357, 77840, 48949, 99063, 41422, 64786, 156033, 164819, 271287,
    215424, 266408, 249448, 2342, 231422, 171118, 147234, 232965, 164939, 290413, 77380, 42196,
    196637, 93646, 137807, 2122, 144968, 284212, 15267, 226810, 15284, 92275, 222395, 134000,
    102976, 77000, 138474, 147843, 290802, 156137, 122186, 192150, 4455, 2759, 101729, 135243,
    42496, 32357, 271186, 78377, 88713, 87532, 115249, 166790, 216014, 198287, 41777, 249374,
    215842, 243645, 135264, 156254, 93945, 176968, 51564, 320567, 68639, 48790, 42633, 122431,
    253265, 207492, 51580, 122464, 67031, 136311, 232943, 122545, 123085, 165049, 185407, 122754,
    110313, 12838, 285227, 42988, 263502, 136335, 68842, 106790, 113913, 226970, 67433, 261425,
    201010, 49754, 145588, 90425, 24189, 59125, 29417, 173355, 80864, 271111, 98832, 65815, 42171,
    230696, 147124, 258721, 153170, 236290, 115033, 15242, 77504, 66703, 102737, 230063, 176547,
    112649, 135187, 84187, 32325, 232838, 209284, 39468, 14507, 101722, 106105, 155957, 235793,
    148281, 148296, 92413, 105453, 2860, 143236, 58394, 54471, 261934, 313349, 260936, 177602,
    43859, 3004, 54187, 192207, 171479, 129674, 173556, 88548, 128513, 4078, 198021, 136303,
    131459, 232189, 137882, 221857, 118137, 232944, 293986, 177065, 13744, 121841, 290967, 316407,
    173918, 203706, 221493, 14864, 14888, 183678, 200953, 270336, 36106, 115490, 202728, 181631,
    110331, 68426, 66442, 136778, 67554, 232981, 154284, 262212, 25254, 138082]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [232828, 237124, 207451, 15334, 4404, 43359, 57338, 185720, 226921, 93169, 54656, 201680,
    226928, 48612, 210887, 283118, 223718, 129651, 191983, 87570, 161805, 66280, 170921, 231224,
    156502, 81563, 85712, 241693, 243943, 32631, 69001, 227081, 115703, 162784, 94338, 139076,
    300360, 320590, 162802, 227132, 320606, 320623, 69239, 320628, 320654, 203985, 139202, 320660,
    69276, 81660, 15668, 69297, 259005, 207653, 233082, 267676, 177823, 82736, 69336, 69350,
    274531, 87715, 320676, 69365, 94437, 304020, 233119, 253569, 69432, 186403, 15813, 161991,
    107194, 251912, 113115, 163735, 315233, 237393, 318270, 320701, 320705, 233235, 233257,
    280001, 315277, 295310, 233289, 110524, 320735, 238614, 319331, 5269, 320741, 192871, 253835,
    220442, 221931, 178212, 216640, 280135, 253878, 32750, 87860, 118563, 275381, 252491, 238671,
    198656, 320756, 44388, 275783, 16785, 320772, 94567, 320786, 320801, 320829, 320837, 16902,
    272391, 163761, 244580, 320855, 320869, 107761, 190599, 99258, 320883, 140032, 320907, 95148,
    17360, 155411, 233548, 233558, 233568, 222901, 6485, 228214, 204559, 123738, 233615, 233638,
    230182, 222916, 320033, 280337, 320923, 208546, 222982, 143659, 45470, 233744, 71714, 45559,
    71729, 320941, 320956, 236717, 128844, 224281, 174449, 318702, 195766, 233779, 135543, 233797,
    128909, 124125, 183099, 277007, 275468, 320965, 153680, 242080, 232273, 72192, 152413, 273764,
    320987, 321000, 286820, 228595, 132915, 220941, 79373, 137041, 217724, 204745, 140765, 140768,
    174628, 95935, 182498, 268696, 316814, 206250, 316513, 18430, 254589, 321010, 124544, 124633,
    72594, 233881, 245362, 72638, 124695, 136355, 18526, 321037, 302912, 317178, 233920, 135692,
    316830, 233980, 135697, 234021, 152542, 187538, 292221, 158283, 234079, 212904, 46313, 96367,
    223059, 96383, 158324, 254738, 321051, 7938, 256766, 72923, 217939, 234137, 130699, 18948,
    8021, 73004, 321063, 294403, 19039, 321083, 234217, 234237, 321091, 264477, 305603, 221036,
    290008, 303029, 280887, 321110, 168961, 310314, 169066, 141534, 141536, 320337, 301330,
    277457, 245883, 125735, 169119, 36883, 205199, 169128, 20040, 277505, 218346, 218358, 284762,
    231913, 321131, 321145, 97150, 321165, 234256, 218510, 169199, 321178, 221181, 234288, 303184,
    303228, 321196, 30785, 26989, 231929, 180106, 234332, 136435, 73693, 160440, 321210, 47375,
    169331, 163371, 61900, 234352, 126080, 234380, 126101, 241501, 191083, 229335, 200639, 73902,
    135848, 73929, 235377, 199330, 74010, 117182, 33300, 33324, 194525, 180394, 321218, 214218,
    234463, 20660, 321247, 321261, 224001, 234474, 234483, 142117, 321265, 234560, 270876, 239868,
    142169, 264817, 229530, 62509, 321282, 20968, 21041, 321305, 108520, 47425, 47451, 281294,
    255425, 21194, 62708, 200694, 321327, 316703, 108755, 260558, 117408, 223514, 27170, 126435,
    21440, 234681, 21465, 151638, 234732, 312884, 321334, 130958, 321358, 223391, 117548, 321373,
    321377, 301538, 255793, 111016, 189914, 246666, 173028, 209940, 142718, 293557, 113584,
    191238, 319912, 200047, 47902, 317264, 321392, 200056, 321419, 27339, 169835, 317364, 304921,
    133484, 293079, 321437, 299511, 49844, 136072, 231156, 129353, 126940, 48082, 205658, 117753,
    234806, 293147]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [88356, 82023, 40776, 40268, 34178, 9139, 82066, 63149, 163200, 54822, 54375, 102349, 27523,
    164265, 27684, 127075, 22513, 9224, 22583, 33548, 91473, 34223, 31016, 55329, 50760, 48179,
    48226, 246916, 86269, 37847, 222124, 206206, 54974, 136890, 48254, 426, 27660, 82101, 251511,
    169, 136157, 209078, 719, 206053, 80366, 54895, 54993, 27600, 144827, 214879, 34780, 111267,
    38402, 359, 76029, 206996, 129388, 134125, 226021, 91594, 31024, 49599, 258503, 170056, 40314,
    9657, 9913, 230635, 27758, 54396, 56095, 176351, 164556, 262667, 232511, 109565, 63687, 64365,
    34511, 38613, 10815, 91528, 100822, 38729, 38752, 37939, 82361, 219646, 890, 86851, 219693,
    197673, 158926, 80409, 170976, 222211, 183190, 237925, 10409, 261600, 127418, 241197, 28747,
    23147, 86664, 184886, 10829, 146778, 76678, 50333, 238171, 31121, 234864, 104772, 55726,
    75882, 171020, 83337, 98533, 1248, 117878, 127462, 104500, 206940, 51362, 101482, 159203,
    170637, 92108, 120904, 166721, 92761, 81222, 166737, 87229, 39337, 53380, 175723, 3873,
    243623, 166456, 160487, 63887, 1586, 234847, 22880, 37605, 55807, 134156, 41243, 88918, 30179,
    1509, 170382, 38941, 219579, 1297, 52561, 164610, 76277, 28793, 93493, 35738, 321444, 197712,
    265346, 173360, 120740, 56300, 56761, 185260, 236277, 83788, 143286, 41471, 102876, 252712,
    215693, 215536, 130349, 11295, 173502, 317100, 196964, 250808, 202527, 197457, 112301, 195435,
    111204, 58419, 249502, 110201, 114625, 122374, 114660, 48808, 91134, 145569, 220264, 106515,
    200790, 67125, 13738, 48870, 105635, 175454, 173603, 186080, 13959, 213766, 128675, 12954,
    64007, 31804, 1583, 51706, 136211, 131766, 214616, 105100, 11162, 104983, 80648, 155828,
    210620, 236841, 247079, 39193, 211046, 65775, 236104, 92690, 131803, 92734, 56348, 203647,
    31725, 83664, 166213, 191693, 11260, 38669, 147763, 128171, 315123, 129634, 200857, 122000,
    130504, 202598, 145004, 110029, 164075, 90162, 185997, 184933, 33976, 159497, 227018, 223676,
    267578, 177341, 101319, 211341, 253406, 224357, 163616, 236335, 198004, 166374, 166887, 4011,
    13631, 12709, 110244, 177016, 24102, 52055, 147674, 278622, 106469, 12731, 52086, 211390,
    122515, 4203, 100058, 270210, 173923, 29302, 24788, 270333, 38115, 317298, 106637, 106654,
    105726, 171667, 175855, 115467, 235715, 133797, 137913, 237691, 106806, 294747, 29406, 58607,
    185822, 102549, 155986, 24172, 93416, 82717, 30564, 315137, 263595, 321461, 321486, 321490,
    90578, 269958, 321513, 273109, 294759, 321527, 214497, 216750, 16628, 16666, 216768, 321544,
    44417, 193060, 227807, 273346, 178488, 163820, 276733, 17099, 321560, 183380, 271486, 143479,
    254150, 140127, 242647, 59459, 316887, 193481, 6804, 204608, 204636, 306593, 206844, 17730,
    7240, 317137, 71926, 236406, 7262, 17970, 157820, 317155, 312364, 266504, 193907, 86749,
    273807, 236422, 321572, 298589, 229307, 73818, 229381, 202396, 231936, 321585, 183759, 321614,
    270092, 242603, 229641, 317355, 211000, 52374, 80024, 197551, 180947, 199871, 314982, 113538,
    196110, 200010, 321630, 47921, 88299, 47936, 321635, 151874, 175388, 22213, 275711]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [37179, 3, 117, 48199, 9180, 9080, 29840, 50217, 242980, 242797, 37275, 88859, 37202, 76452,
    22704, 164299, 176290, 82318, 870, 126984, 111937, 27764, 63403, 117799, 266023, 224199,
    33732, 219517, 1552, 1088, 154067, 252798, 221547, 247259, 1806, 176583, 278732, 302627,
    87638, 32069, 181874, 130128, 285532, 139661, 321660]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [40, 117, 50705, 61, 48199, 40827, 27450, 219438, 119860, 85520, 37269, 126976, 153141, 158874,
    29871, 380, 242980, 120144, 9899, 206984, 214790, 22740, 703, 9407, 176290, 37202, 28365,
    104409, 870, 9325, 103376, 9464, 164299, 82318, 28405, 80431, 80815, 720, 145696, 23450,
    195255, 42103, 87470, 24737, 48162, 38334, 335, 996, 34457, 221777, 91045, 88940, 104571,
    111139, 23283, 48330, 52824, 2287, 163106, 147338, 92827, 104693, 201642, 89675, 105257,
    85481, 165594, 67825, 138248, 138630, 68094, 153936, 302627, 166942, 209205, 32090, 130128,
    160688, 4791, 32148, 321671, 235193, 84516, 319218, 208493, 59871, 302736, 321693, 167929,
    26467, 199359, 250690, 175111, 88165, 321710, 126400, 301533]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [29840, 117, 131331, 27450, 219438, 54835, 37275, 50217, 126984, 29915, 158874, 9379, 63666,
    9325, 109539, 111937, 203532, 27764, 63403, 870, 76452, 236600, 219501, 222175, 82318, 1088,
    23620, 164299, 176290, 173182, 173741, 11905, 225987, 158974, 51296, 28136, 80431, 88940,
    163106, 147338, 165462, 43235, 42821, 48162, 9407, 117780, 335, 225688, 1335, 28365, 2143,
    221777, 100946, 241169, 221485, 104571, 111139, 275314, 252798, 221547, 247259, 315117, 1806,
    121958, 176417, 166290, 15199, 112626, 36023, 32387, 32032, 93855, 223626, 138647, 176999,
    153936, 278732, 114742, 93989, 171637, 105800, 32090, 66403, 181874, 12921, 285532, 148724,
    84516, 321660, 167401, 315411, 228224, 6894, 228294, 321693, 315621, 220832, 201444, 321710]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [37179, 3, 40, 117, 50705, 48199, 61, 75387, 235663, 242980, 9102, 37202, 75905, 219517, 126976,
    27923, 720, 1806, 29871, 1552, 321721, 222018, 28405, 221777, 35629, 109931, 85481, 93778,
    153936, 130128, 321671, 285534, 84516, 319218]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [88356, 40, 61, 40776, 9102, 27499, 40268, 34178, 66, 37269, 214790, 27450, 50709, 117, 63149,
    219438, 75571, 119860, 22686, 27552, 219450, 153141, 22853, 222114, 40827, 22515, 48254,
    37847, 27660, 158874, 63304, 29871, 426, 164299, 54895, 197261, 224026, 75585, 134115, 55032,
    63223, 163060, 663, 209078, 232511, 9464, 380, 63459, 83248, 9661, 164265, 63543, 9899,
    119840, 80257, 104500, 720, 38334, 181311, 55381, 49599, 28365, 37605, 221777, 248717, 23283,
    28131, 28033, 23353, 28405, 41370, 28747, 38752, 80815, 54584, 64365, 109689, 85546, 703,
    10409, 99633, 234864, 48330, 674, 206940, 38615, 211741, 120604, 252657, 28399, 1134, 87363,
    127418, 100822, 215153, 131764, 31343, 104571, 52961, 23454, 219712, 1832, 133700, 41711,
    33945, 234921, 55726, 101392, 171007, 23473, 1312, 153732, 92021, 51351, 28793, 52824, 219957,
    237938, 215420, 173723, 190103, 102876, 40398, 53380, 87470, 57420, 132490, 147653, 68094,
    309738, 145583, 119775, 58607, 128668, 12954, 996, 164692, 104437, 80761, 38589, 127404,
    234847, 76231, 215196, 127607, 160550, 51362, 93493, 2287, 101482, 42095, 285170, 120740,
    12293, 92734, 225764, 1936, 166737, 29053, 191693, 24048, 136716, 39337, 200857, 122000,
    25403, 175723, 66603, 242123, 118170, 89675, 66661, 31921, 271169, 115129, 85481, 192293,
    184933, 128292, 223676, 134248, 232906, 211074, 32387, 253186, 32032, 101319, 211341, 234953,
    165594, 249502, 28308, 25679, 58941, 90277, 138647, 94214, 3933, 223455, 128510, 165729,
    13631, 159271, 138270, 146025, 249326, 111325, 153936, 138974, 25765, 166942, 102781, 237691,
    32090, 87673, 67401, 130128, 160688, 32148, 236116, 285271, 319181, 161109, 91182, 207586,
    15661, 321671, 198360, 78933, 107080, 210286, 223858, 184322, 44214, 224516, 273109, 321739,
    84516, 110627, 157214, 149383, 319218, 6025, 321750, 311649, 321693, 157712, 167929, 182419,
    45951, 321768, 270771, 245169, 258070, 300201, 174658, 236435, 187935, 62157, 239918, 321614,
    281316, 27199, 318184, 85229, 256097, 229894, 321778, 219366, 49434, 272242]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [37556, 219417, 235663, 55329, 258503, 169, 9325, 184817, 164556, 206206, 158926, 111139,
    136157, 37202, 54396, 120582, 37939, 82101, 54993, 23147, 238171, 241649, 103376, 27758,
    219500, 91528, 171020, 219646, 173686, 77449, 119221, 166400, 359, 2143, 55949, 222018, 91668,
    134156, 252578, 184886, 55536, 321799, 321444, 171078, 210097, 89770, 83772, 41584, 87229,
    250808, 144719, 145004, 110029, 58419, 114625, 43569, 122374, 4011, 177620, 112845, 200790,
    235715, 318710, 257946, 216277, 184730, 190414, 279676, 304172, 241011, 206844, 193701,
    321572, 315946, 300307, 288775, 97922, 275711]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [54774, 75379, 54829, 232094, 37556, 168, 31031, 35521, 50736, 109657, 37202, 219500, 129892,
    173094, 136157, 146643, 27758, 31221, 120582, 252578, 261451, 112017, 173686, 296881, 318891,
    67665, 102363, 63211, 113816, 120245, 2143, 51688, 154147, 120561, 80431, 111139, 64035,
    234895, 1807, 144719, 118177, 93694, 78293, 15367, 105439, 84394, 181642, 216277, 111702,
    190414, 26188, 295512, 60099, 217823, 321572, 300307]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [219417, 232094, 55329, 267262, 168, 258503, 9325, 82101, 31116, 64035, 63824, 870, 109657,
    29892, 83169, 37856, 127221, 111139, 82370, 23620, 173686, 219500, 120582, 23147, 83586,
    296881, 63211, 27758, 22740, 129892, 82318, 51688, 1583, 28379, 154147, 91668, 171020, 41243,
    173094, 1807, 196754, 78211, 67665, 119221, 83323, 31221, 224310, 10001, 1335, 2143, 1148,
    1027, 80431, 215226, 321799, 171080, 28879, 236080, 176775, 92841, 144719, 110029, 78293,
    15367, 171404, 4011, 171452, 166400, 29366, 181642, 216277, 111702, 190414, 271373, 69706,
    174118, 304172, 241011, 304189, 206844, 123847, 193701, 217823, 316530, 300307, 47566, 319245,
    21690]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [54774, 75379, 54829, 232094, 37556, 169, 82101, 35521, 158926, 164556, 37202, 219500, 31221,
    27758, 321721, 91668, 171020, 247062, 37939, 23147, 890, 112017, 296881, 318891, 63211,
    103376, 359, 120561, 23255, 38941, 252578, 28814, 196998, 241649, 144719, 118177, 93694,
    84394, 181642, 257946, 190414, 271373, 256523, 94780, 292054, 95973, 321572, 315946, 275711]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [88356, 27511, 40776, 126984, 214790, 27450, 63158, 219438, 164265, 27523, 9325, 83110, 136890,
    80286, 251511, 29915, 48179, 22515, 91410, 31580, 222124, 55329, 54993, 86269, 258503, 426,
    206053, 111527, 209078, 206206, 29867, 31116, 22740, 232511, 242820, 55032, 54895, 104147,
    219482, 9464, 158974, 633, 321812, 30978, 120144, 27812, 111139, 262667, 134125, 214831,
    109565, 49599, 164299, 266926, 64365, 870, 720, 23620, 91528, 206940, 232139, 11027, 38613,
    252449, 55381, 75754, 170976, 28379, 38752, 315092, 211741, 175421, 28365, 171020, 104571,
    80815, 275750, 184886, 23450, 10409, 120604, 23353, 120582, 41243, 80792, 23283, 226032,
    109689, 171007, 82361, 221485, 64035, 104409, 145696, 226106, 10815, 82318, 1395, 136211,
    222211, 1248, 173686, 102860, 1335, 104772, 1148, 91674, 76231, 56000, 241169, 63824, 23147,
    215602, 93493, 88982, 165264, 133696, 56704, 161612, 163106, 236277, 41711, 166213, 130349,
    49945, 234995, 200857, 115055, 110029, 163616, 138647, 29207, 2143, 55949, 56226, 160930,
    100956, 52961, 51351, 165207, 1734, 219753, 85599, 2287, 265346, 101482, 219998, 173723,
    120740, 185260, 120919, 31725, 176775, 102876, 215689, 29053, 196754, 11278, 65534, 105056,
    250808, 315121, 122000, 104736, 77449, 25403, 147817, 190145, 25525, 135009, 66657, 106009,
    76737, 31921, 241300, 145004, 111204, 122168, 112457, 112626, 32387, 32032, 67825, 153345,
    4011, 68717, 153809, 156330, 91134, 24102, 166400, 249326, 66991, 278732, 114742, 14936,
    24835, 147737, 32090, 29366, 186105, 24172, 203720, 14179, 996, 226145, 104437, 80761, 80431,
    275314, 35738, 104983, 104586, 147060, 171080, 28879, 93614, 288939, 83657, 152754, 11260,
    78211, 13124, 242123, 118170, 37388, 39019, 249304, 300143, 316782, 159462, 184933, 33976,
    128292, 153330, 226570, 223676, 15367, 235129, 36023, 315208, 58305, 243613, 257901, 87517,
    234953, 93855, 191951, 25679, 166358, 119221, 114625, 243899, 43569, 121730, 112845, 13631,
    121751, 148150, 138953, 146025, 145569, 238128, 106455, 25765, 211929, 166942, 42821, 209205,
    93989, 100058, 270210, 156390, 173923, 114807, 43659, 29302, 24827, 38115, 316785, 105726,
    99021, 123267, 105800, 235715, 165900, 87673, 68365, 102998, 58607, 185822, 25952, 30564,
    145612, 236124, 321826, 307289, 238383, 69061, 216277, 192514, 233028, 139105, 15661, 238451,
    321855, 139231, 274514, 317474, 227211, 159915, 35427, 211724, 207828, 69706, 44214, 174118,
    167239, 110588, 91199, 84516, 304172, 241011, 110627, 16525, 5864, 304189, 17267, 321750,
    321857, 59871, 143625, 316450, 6894, 206844, 316475, 276951, 208634, 193701, 315604, 124020,
    290718, 217493, 7313, 217546, 157836, 204719, 317155, 289719, 316530, 187935, 73875, 117118,
    62157, 300307, 318414, 230473, 287057, 218986, 224756, 318148, 219097, 229737, 321875, 234716,
    321899, 265003, 321910, 47753, 196110, 321920, 142728, 321937, 169669, 202127, 109252, 22066,
    321954, 219366]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [82023, 40268, 75466, 34178, 29840, 37269, 54822, 131331, 163200, 63149, 127075, 27684, 91473,
    102349, 9379, 22583, 48254, 50760, 40915, 82101, 37847, 48226, 54835, 158926, 27604, 91594,
    222175, 40314, 38402, 143047, 144827, 48162, 117780, 219646, 76452, 169, 226021, 33658, 63687,
    9661, 237925, 129388, 33548, 75715, 88940, 164556, 89361, 223573, 31024, 111267, 144399,
    281730, 183190, 83586, 173182, 266057, 83788, 166721, 34223, 225987, 63887, 1586, 28136,
    104369, 75837, 88918, 28747, 37939, 64166, 34511, 50333, 166737, 131966, 129986, 200790,
    63417, 41051, 64007, 31804, 51688, 55726, 51296, 28049, 127418, 164686, 120407, 134156, 83337,
    111133, 30329, 76678, 214616, 321444, 160610, 238208, 159203, 224435, 87229, 191693, 11295,
    39337, 92976, 253406, 223620, 153936, 220281, 12731, 13738, 105635, 237691, 102551, 315224,
    224516, 321513, 116415, 254158, 316887, 228224, 204608, 157820, 45951, 236422, 321572, 229381,
    183759, 321614, 229641, 316164]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [40, 40268, 9102, 61, 50709, 34178, 27499, 153141, 37269, 40827, 75571, 63149, 82101, 22853,
    37847, 27660, 22704, 158874, 197261, 222175, 663, 50857, 63223, 22583, 109657, 80257, 33592,
    224026, 37856, 9661, 219450, 380, 127170, 111267, 181311, 63543, 127221, 85546, 83586, 703,
    63304, 28405, 221777, 41370, 215153, 104496, 213680, 129392, 41051, 215066, 51688, 1583,
    48330, 3257, 52824, 219957, 215226, 1754, 1832, 186151, 119761, 38334, 144399, 234864, 55726,
    127404, 234847, 104940, 56158, 87363, 127418, 219935, 63842, 1312, 153732, 77207, 237938,
    42095, 145908, 136716, 66603, 271169, 115129, 226872, 258781, 78293, 134248, 112700, 211074,
    267594, 253186, 195367, 223620, 94214, 68094, 171452, 165729, 153936, 102781, 92480, 237691,
    67401, 130128, 160688, 285271, 321970, 321671, 237632, 224516, 116415, 192935, 157214, 227940,
    210484, 318680, 182419, 45951, 321614, 318161, 221365]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [82023, 29840, 50709, 75571, 54822, 214812, 9379, 75663, 54936, 22579, 27604, 40915, 380, 48162,
    48227, 38334, 222175, 703, 109657, 54835, 219450, 317399, 170081, 9661, 76452, 33592, 63304,
    226021, 31024, 33548, 34224, 30128, 213680, 164493, 89361, 153732, 117780, 27964, 111267,
    127170, 32175, 219618, 30082, 223573, 203533, 75715, 226058, 127221, 86327, 55838, 232146,
    88940, 63842, 34511, 83586, 222604, 129392, 41051, 144399, 104369, 41370, 120407, 56162,
    257207, 211775, 35881, 1754, 89969, 101525, 144245, 57892, 35985, 94214, 102781, 113005,
    64007, 31804, 56208, 104940, 28049, 54035, 164686, 89566, 83337, 48383, 10285, 23518, 77207,
    11452, 156024, 185851, 160610, 210055, 238208, 231435, 170637, 131966, 48550, 185572, 38682,
    186151, 266088, 211074, 253406, 223620, 215916, 67051, 200790, 137894, 12731, 13738, 39623,
    201584, 238316, 15021, 202636, 216117, 293229, 118536, 224516, 116415, 119398, 222825, 237660,
    223904, 227940, 143478, 210484, 316480, 312364, 124458, 7839, 126120, 62174, 260285, 229381,
    229641, 109128, 221256, 113606, 29717, 219337]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [40, 82023, 40268, 9102, 61, 34178, 50709, 153141, 117, 40827, 75571, 127075, 102349, 63149,
    37269, 48254, 27684, 82101, 158874, 27660, 663, 197261, 38402, 169, 31024, 63223, 22853,
    48162, 22583, 226021, 129388, 181311, 136157, 380, 63543, 219646, 10719, 195255, 37847, 33548,
    158926, 63304, 111267, 34511, 703, 28405, 221777, 41370, 215153, 38729, 28747, 37939, 104500,
    48330, 166737, 119775, 102781, 80257, 38334, 144399, 64007, 34457, 234864, 31804, 160487,
    1583, 234847, 56158, 87363, 127418, 101112, 100822, 134156, 127462, 63842, 164556, 153732,
    51362, 321444, 160610, 42103, 87229, 191693, 11295, 136716, 38701, 115129, 258781, 85481,
    177341, 211074, 253186, 211341, 253406, 94214, 135283, 177620, 68094, 165729, 153936, 105610,
    200790, 13738, 24737, 237691, 160688, 321671, 224516, 321513, 193481, 321693, 167929, 26467,
    157820, 45951, 321572, 229381, 88147, 321614, 229641, 316164]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [88356, 40, 75379, 82023, 40776, 61, 40268, 9102, 34178, 37556, 37269, 9139, 127075, 63149,
    54833, 117, 153141, 82101, 50705, 136157, 40827, 235663, 22515, 27660, 22853, 48254, 102349,
    22583, 158874, 169, 54895, 258503, 29871, 86269, 103376, 184817, 206206, 27758, 197261, 663,
    31016, 226021, 37847, 54993, 163060, 9657, 27923, 127171, 206984, 9913, 22704, 380, 164265,
    232511, 37202, 54396, 226112, 703, 38334, 109565, 359, 104500, 83363, 10719, 80257, 221777,
    64365, 890, 158926, 99633, 100822, 37939, 80815, 23147, 219693, 35629, 720, 164556, 10409,
    1552, 321721, 127418, 37605, 117878, 206940, 38182, 184886, 166456, 24737, 209205, 28365,
    1586, 101392, 28405, 222211, 171020, 134156, 30187, 28747, 82361, 219646, 28753, 145696,
    51362, 23757, 237942, 162393, 159203, 289148, 42103, 166737, 56810, 87229, 92827, 250808,
    201642, 53380, 11997, 202527, 197457, 87470, 105257, 4011, 119775, 127912, 48870, 12954, 996,
    34457, 234864, 55726, 53985, 1583, 51706, 28399, 222018, 91766, 31343, 56051, 170382, 127462,
    104571, 248717, 219712, 238171, 89723, 321444, 173360, 109931, 12088, 101482, 173723, 12989,
    210097, 236841, 65775, 170637, 12301, 92734, 143286, 41471, 35945, 102876, 11630, 215689,
    57054, 166213, 29053, 104693, 33945, 39337, 43235, 236772, 175723, 89675, 66661, 25601,
    145004, 252894, 58781, 185997, 189098, 85481, 184933, 192170, 223676, 93778, 177341, 211074,
    135283, 177620, 112845, 13631, 159271, 177016, 209367, 112850, 52055, 249326, 115361, 153936,
    200790, 52086, 106569, 166942, 122515, 278602, 258590, 133797, 32090, 102549, 155986, 130128,
    4791, 321671, 78933, 321986, 273109, 276645, 84516, 319218, 140017, 140127, 242647, 289380,
    71075, 264167, 321693, 167929, 274956, 7240, 317137, 7262, 322012, 315630, 17970, 17997,
    26467, 157820, 245169, 303162, 150260, 95973, 321572, 174658, 229307, 315946, 195983, 202396,
    301533, 199871, 113538, 175388, 275711]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [37179, 3, 48199, 98437, 55329, 242980, 158991, 91528, 103907, 1509, 214616, 275317, 219957,
    93493, 42079, 112700, 110244, 145569, 161942]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [49465, 27499, 219438, 219450, 75571, 31055, 63304, 54829, 22686, 63459, 153551, 181311, 224310,
    66, 214790, 279726, 85546, 112017, 147653, 145583, 102781, 209078, 214879, 219500, 103907,
    120561, 104374, 41370, 23255, 38752, 23473, 237109, 219957, 93493, 2287, 185884, 42079,
    120740, 234978, 136716, 200857, 118177, 87517, 110245, 138974, 143424, 236116, 161942, 235193,
    190414, 94780, 182419, 133888, 187935, 239726, 272242]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [54375, 219438, 48199, 75571, 55329, 262667, 9325, 63304, 158991, 129388, 22686, 181311, 153551,
    214790, 9407, 335, 91528, 38402, 279726, 34511, 209078, 85546, 232630, 242351, 145569, 13738,
    164299, 63887, 80761, 38729, 237109, 1509, 214616, 51351, 219957, 93493, 321799, 2287, 42079,
    120740, 147763, 136716, 200857, 202598, 110029, 91130, 24102, 211390, 102781, 235715, 161942,
    235193, 17407, 182419, 219148]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [37179, 49465, 48199, 75571, 219450, 63459, 279726, 100667, 119979, 85546, 112017, 145583,
    224310, 103907, 120561, 104374, 23255, 23473, 214616, 275317, 219957, 2287, 185884, 42079,
    136716, 200857, 13125, 202598, 147653, 110244, 91130, 24102, 138974, 102781, 15134, 161942,
    190414, 237206, 187935, 275056, 272242]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,0,3) (-2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,0,3) (-2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,0,3) (-2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (1,0,3) (-8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (1,0,3) (-4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (1,0,3) (-2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo6.R02.NegX
