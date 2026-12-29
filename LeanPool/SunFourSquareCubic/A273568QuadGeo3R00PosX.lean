/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R00Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R00.PosX
/-- Packed bitset 0 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask0 : Nat := sunMask% [
  "af8f8f8fff8fafaf8f9ff9fffffcdf8f8fff9fbd9fff999fff88afcfcccf8f888f9f9bff8ff9ffcffccf9f",
  "9fdfcf888f9f888f8f888faf8c8fffff8fffa98f9f99fffffccfefcfff8fff8f9ff88f8f88afcfeccf8f88",
  "8f9f999f9fd99fffffff8f8fcfcf88ff9f888f9f8a8fffacbfffff9ffff99g15/afffffacg10/88bfffddd",
  "fff88ffff999ffffd9ffff8ffff8fdfff889fff98bfff889fbf9fdfffffffefedcf9f99fffffccfcfcfff8",
  "fac8fffffff8fcaafcfcfcf8fce8f9f999f9ff99f8ff88f8f8fcfffcccfffffff8f888ffffc9fcg20/cdfc",
  "ffffffffc9faff89f8ffcbffffcff8ff89fdff9bf8ff9bf8ff89f8fffdffff89fdffb9f8fff9g11/bfffab",
  "eg10/eefffaffffffeaffffaafffafefffeeefffeaafffbbbffffbbffffeefffafefffeaafffaaafffaaff",
  "bfac8f8fff8fafa98f9f99fffffcffcfcfffffaeaf8f8f8fefeeefcfcccf8f98ffff999f8fc9cf8ff8cf8f",
  "8fcfcfcccfffffffaf988faf8ebf8fffdfafabff9f9bfffffedf8f8fff8fae9fffffffaf8abfcfcedfcf8a",
  "9f9f9b9fffffff8ffadfafafffef8f9f9f9aff9f8a9g109/af8f8f8fff8fffefcf9f99fffffccf8f8fff8f",
  "af8f8f888f8f8cafcfcccf8f88cf9f999fffffffcffccf8f8fefcfcccfffffff8f888fafffafdfffdfafbb",
  "8fdfddfffffccf8f8g11/988f8f8fafefffefdfdddfff9d9f8fcf8fcffccf8f8fefff898fbf888f8f8c8ff",
  "f8c9f8fff9fafa99fdfddfffffcdfff8fffcfecff8ff89f8f88bfcfccdf9f9f9fbffbbfffffffaffabf9fa",
  "fdfcf88dfffffff8f899g111/ccdfffff9fffefdfff9dffffffdfff8fffffec9fffc8ffff88bfffcedfff8",
  "fdfffbbbfffc99ffff89fffdfdfff889fff8f9fff889fbf9d9fffffbfbfb9bfbffbfffffddf9f9ffffffdd",
  "fbffbbf9f99bfffdddf9f999f9f999f9fd9ffdfff9fff9fdfdfd99fdf999f9f999faf8e9fdfff9fafafbf9",
  "f9ffffffeff8g11/9f8cff9fddffcfccdf8f8c9f9ffd9fafcdff8ffc9f8f8fdfcfcf9f9facdf9f8c9fefff",
  "8fcg14/9ffffffefffffffcffdffcff98ffff9afcffddfffffffdffb9fcff9ffcff99fcfffefefff8fdff9",
  "ffeffbafbfaf8f9fff8fffaf8f9fffffffffdfdfffff9fbf9fdfffdf9fefafffffcf9faf8f9fbf9f9fef8f",
  "9fff9f9fafcfdfafcfbfbfaf9fff8fffffffdfffdfefedcfdfdffffffccfcfcfffcfeccfcfccffffffffcf",
  "dcffcfccffdfdddfcfcfffeffeefcfdfcfcfcccfffcccfcfcccfffffff8fff9fffad9f9f9dfffffcdfff8f",
  "ff8facdfffffff8f8cbfcfccdf9f8cdf9f9d9f8fcd9f9ffc9f8f8fdfcf8c9fff8c9faf8c9fafaeff9fffff",
  "fffdff9f99fffffcffafbfffffadff8f88ffcfccffcfccff8f88ff9f99ff8fc9ffaffaff8fffffcfccffbf",
  "88ffaf99ffaffc8f8fff8faff98f9ff9fffffccfbg11/8fffff8ff8afcffccfffffffdffb9f8ff9ff9ff99",
  "fffffcfcff88fbff88ffff8ffffbfffffffbfffbbbfffbbg10/bfffffbfbfffbbbg15/bbffffbfbg10/bbf",
  "ffffffffbbbfffbbbfffffffaf8caf9fff9fafafaf9fdffffffdcf8f8fff8fac8f8f89af8faaafeffccf8f",
  "88cf9f999fffffffcffccf8f8fcfcf888f9f888f8f888faf8ccf8fffcfbfa9cf9f99fffffdcf8f8fff8fac",
  "cf8f88cf8f88efcffeff8f8fcf9f99df8fc9cg13/cf88cf9f88cf8f88cfff8c8f8fffffaff98g10/eef8f8",
  "fffcfbc8f8f8a8f8f8eafcfccdf9f999fbf99bf8fcb8ffff9bf8f8fcfff898f9f88ff9f889fffffff9fff8",
  "fffad8f9f9ffffffdcfff8fffffffff9f8d8fdf8dafffcdcf9f8f8f9f9dff9fcd8ffffdcf9fcfcfdf8d8ff",
  "fffffdfcdcfeffcef8fff8faff98ffff9fffffccf8fffff9ffc8fffffff8ff8afcffccfcffccffff99f9ff",
  "99f8ff98f9fffdfcfff8f9ff88f8ff8ffafcf8f8fffafafbf8f9f9fffffffcfffafff8fef8fffffffdfcfe",
  "fdfcfcf8f8fffbfffbfffffffcfffcf8fffefcf8f8f9f8faf8f8f8fefeeef8fff8fafef8g10/ccf8fcg12/",
  "8bfffffffcfcdcf9fc88f9fd99f8febafcff88fffffffcfc88f9fd88f8fc88f"]

/-- Packed bitset 1 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask1 : Nat := sunMask% [
  "af8f8f8fff8fafaf8f9ff9fffffcdf8f8fff9fbd9fff999fff88afcfcccf8f888f9f9bff8ff9ffcffccf9f",
  "9fdfcf888f9f888f8f888faf8c8fffff8fffa98f9f99fffffccfefcfff8fff8f9ff88f8f88afcfeccf8f88",
  "8f9f999f9fd99fffffff8f8fcfcf88ff9f888f9f8a8fffacbfffff9ffff99g15/afffffacg10/88bfffddd",
  "fff88ffff999ffff99ffff8ffff8fdfff889fff98bfff889fbf9f9fffffffefedcf9f99fffffccfcfcfff8",
  "fac8fffffff8f8aafcfcfcf8f8a8f9f999f9ff99f8ff88f8f8fcfffcccfffffff8f888ffffc9f8g20/cdfc",
  "ffffffffc9faff89f8ff8bffffcff8ff89f9ff9bf8ff9bf8ff89f8fffdffff89f9ffb9f8fff9g11/bfffab",
  "ag10/eefffaffffffeaffffaafffafafffeeefffaaafffbbbffffbbffffeefffafefffaaafffaaafffaaff",
  "bfac8f8fff8fafa98f9f99fffffcffcfcfffffaeaf8f8f8fefeeefcfcccf8f98ffff999f8fc98f8ff88f8f",
  "8fcfcfcccfffffffaf988faf8ebf8fff9fafabff9f9bfffffedf8f8fff8fae9fffffffaf8abfcfcedf8f8a",
  "9f9f9b9fffffff8ffa9fafafffef8f9f9f9aff9f8a9g109/af8f8f8fff8fffefcf9f99fffffccf8f8fff8f",
  "af8f8f888f8f88afcfcccf8f888f9f999fffffffcffccf8f8fefcfcccfffffff8f888fafffafdfffdfafbb",
  "8fdfddfffffccf8f8g11/988f8f8fafefffefdfdddfff999f8fcf8fcffccf8f8fefff898fbf888f8f888ff",
  "f8c9f8fff9fafa99fdfddfffffcdfff8fffcfecff8ff89f8f88bfcfccdf9f9f9fbffbbfffffffaffabf9fa",
  "fdfcf889fffffff8f899g111/ccdfffff9fffaf9fff99ffffffdfff8fffffac9fff88ffff88bfffcedfff8",
  "f9fffbbbfffc99ffff89fff9fdfff889fff8f9fff889fbf9d9fbfffbfbfb9bfbffbfffffddf9f9ffffffdd",
  "fbffbbf9f99bfffdddf9f999f9f999f9fd9ff9fff9fff9fdfdf999f9f999f9f999faf8e9f9fff9fafafbf9",
  "f9ffffffeff8g11/9f8cff9f9dbfcfccdf8f8c9f9ffd9fafcdff8ffc9f8f8fdfcf8f9f9facdf9f8c9fefff",
  "8fcg14/9ffffffefffffffcffdffcff98ffff9afcffddfffffffdffb9fcff9ffcff99fcfffefefff8fdff9",
  "ffeffbafbfaf8f9fff8fffaf8f9fffffffffdfdfffff9fbf9fdfffdf9fafafffffcf9faf8f9fbf9f9fef8f",
  "9fff9f9fafcfdfafcfbfbfaf9fff8fffffffdfffdfefedcfdfdffffffccfcfcfffcfeccfcfccffffffffcf",
  "dcffcfccffdfdddfcfcfffeffeefcfdfcfcfcccfffcccfcfcccfffffff8fff9fffad9f9f9dfffffcdfff8f",
  "ff8fac9fffffff8f8cbfcfccdf9f8c9f9f9d9f8fcd9f9ffc9f8f8fdfcf8c9fff8c9faf8c9fafaeff9fffff",
  "fffdff9f99fffffcffafbfffffadff8f88ffcfccffcfccff8f88ff9f99ff8fc9ffaffaff8fffffcfccffbf",
  "88ffaf99ffaffc8f8fff8faff98f9ff9fffffccfbg11/8fffff8ff8afcffccfffffff9ffb9f8ff9ff9ff99",
  "fffffcfcff88fbff88ffff8ffffbfffffffbfffbbbfffbbg10/bfffffbfbfffbbbg15/bbffffbbbg10/bbf",
  "ffbfffffbbbfffbbbfffffffaf8caf9fff9fafafaf9f9ffffffdcf8f8fff8fac8f8f89af8faaafeffccf8f",
  "888f9f999fffffffcffccf8f8fcfcf888f9f888f8f888faf8ccf8fffcfbfa9cf9f99fffffdcf8f8fff8fac",
  "cf8f88cf8f88efcffeff8f8fcf9f99df8fc9cg13/cf88cf9f88cf8f88cfff8c8f8fffffaff98g10/eef8f8",
  "fff8fbc8f8f8a8f8f8aafcfccdf9f999fbf99bf8fcb8ffff9bf8f8fcfff898f9f88ff9f889fffffff9fff8",
  "fffad8f9f9ffffffdcfff8fffffffff9f8d8f9f8dafffcdcf9f8f8f9f9dff9fcd8ffffdcf9f8fcfdf8d8ff",
  "fffffdfcdcfeffcef8fff8faff98ffff9fffffccf8fffff9ffc8fffffff8ff8afcffccfcffccffff99f9ff",
  "99f8ff98f9fffdfcfff8f9ff88f8ff8ffaf8f8f8fffafafbf8f9f9fffffffcfffafff8faf8fffffffdfcfe",
  "fdfcfcf8f8fffbfffbfffffffcfffcf8fffefcf8f8f9f8faf8f8f8fafeeaf8fff8fafef8g10/ccf8fcg12/",
  "8bfffffffcfcdcf9fc88f9fd99f8febaf8ff88fffffffcfc88f9fd88f8fc88f"]

/-- Packed bitset 2 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask2 : Nat := sunMask% [
  "4f2064g12/683131553131ffffff602020c4302448a020ffffff40afa840f2246f6667c020f0422f306cfc",
  "f448f1226666660fffff0f0f6f11dffff81f2f044f2fffffff000f2f001f2f208fffffffff000faf465f6f",
  "ffffff804f2fffafbfffffff08ff2fcecfef2f32627632222fbb2f6e766f26b2fag12/623f22ee766effff",
  "ff223fa2623222eefeefe6f666aabfba667ef62af2226676668ff074821220ffffffea1021a610a0ffffff",
  "a33222f232fa8218f0ffffffc65ff4ca98a8c65467a232228abfb8ef5ef6ffffffc654ef4f64644f7f640f",
  "8923ff98a90f0020ffffff0f80604ff464af88a8ffffff0f0fe04f10a04fd46f8f81600f2f3fff6ef60ff0",
  "20cfccecbf33f79f1335dfdd7fff11359f513dffffffff31f59f51359f1975ffffff9f1ff5df5df5df557d",
  "df11359fbf35ff5df59ff135ff55751f207132222392892g19/1021ef105229310021ffffff988fa950103",
  "1dc44659fc8a91a2fb1ffffff18f021565465ff2464f806f0f08d21ff9caffc9ea9fffffff88caaf11531f",
  "004f0fffffff04faff494bfff4c65f00420f22f30fc4cf4f8f660f644642f327722227332ab73fa327b262",
  "273ffffffabaffb6272732222f3ffffff322ff3667677ffffffa32273aaaffb666ef72af273ffffff1fff7",
  "11bfb3319f93179fd311df931ffffff59ff3919f931f9fd31ffffff19ffb1fbff335dfd7599f9313bffb37",
  "ffdf519fbf1fffd75ff28654002698189e1681469440071fffffff888f90014f1880061ffffff400fe1409",
  "06144446f9988e9822fff644cf508f16f4644650f2660000661008f616c54e76e66f2fffffff00cf0801c6",
  "8140460ffffff1f0fe24014624454658804608aaff8644cff28ff604644641f6862100220f889217810211",
  "40020ffffff100060121220144020fffffff88faf741022544c659511313f2f30f55df59fff30f6e6664ff",
  "06062f2626ffb23eff223dcf8a8ffffff40f02242f02050f020ffffff42ffa055f53144f465c0f030f2ff3",
  "064fcf4f8f0244ef4f42f22626a33622fab636a72e32ef262ffffff62626226326f222f62ffffff3a2fe26",
  "2fa62666667a22262ffffff6e6ef62ef26266e666ffffff000f2080af21ffffff26f22effffff100820201",
  "020111131ffffff01ffa0ffffffcccced810020022f34f66ef64cf4644645642f236f0802ff0faf2f68102",
  "f0c002fffffff8888bf4c546f0880ag13/c8302f4c446f8f002fffffff6c4cffffffff4ff46f1f28609022",
  "2f119931781121g12/100020ff10201f0820ffffff140fa0d8ffac544465900020g12/18f02f76f7668fa4",
  "6f00066000fdf16814e1042660ffffff020c60ffffff0006e0ffffff020fe0c89fe86e666791157142ff70",
  "644cfc0cf470464c6cff6fe44446ecc4cd65fc546544446g13/445465444464ffffff444fe4667666cccce",
  "dcf4464f66f74644cf54cf6644f4465g108/4f6565454764f4ed65ecddfd544564g12/445564eeeffeffff",
  "ff644ff45455e464456fcc4564ffffff755ff56ef766ffffffff2a62c80f20aebfa3f8fa618c0860ffffff",
  "88182fc85824890828ffffffcc4fefc89caafc5c658c08208a2f31ec4cfcf8f820ce4f7f5f207040023044",
  "8d31681f314454fcfffffff00030ffffff604030ffffff488fb0623232444ff5f000305f2f30f66efe4ff1",
  "304664745fff75ff5f664fdde76f54655f5575ffffff4f54644f54644fd464ffffffcfdfecff5465ffdeed",
  "cf54644fff746f5ef46ff6666f76664f20742fa2240fe9256f302d0f20f4ffffffcfa8accfbaac0f2424ff",
  "ffff1f3fb55f30244f646f8f20642f6f366f6cff0ff0244f64661f717173333bf0c921681021fc00a1g12/",
  "001068040020ffffff800faff01021ffffff8f00ff02af306c4cf408f0624654644f65740af2224acb216a",
  "d0210e4060ffffff0a40a0g18/4ecfef4a50204f44658a50a0fe6f38eeccff8af020fe6564g108/8f286f0",
  "42a240489256c1f2f0c89f4ffffff040824441834g12/042fe4cc9cac454c6fec4c6406ffb464ccf42efa6",
  "646fc64"]

/-- Packed bitset 3 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask3 : Nat := sunMask% [
  "4f2060g12/683131553131ffffff402020403020402020ffffff402fa040f0206f6667c020f0422f3064fc",
  "f448f1206666660fffff0f0f2f119ffff81f2f040f2fffffff000f2f001f2f000fffffffff000faf445f6f",
  "ffffff800f2fff2f3fffffff08ff2fcecfef2f32622232222fbb2f6e766f2632f2g12/223f22667666ffff",
  "ff223fa2623222eefeefe6f666aabfba667ef62af2226676668ff070821220ffffffea1021861020ffffff",
  "a23222f232f28210f0ffffffc65ff4ca98a8c65465a232228abfb8ef5cf4ffffffc6546f4f64644f5f640f",
  "8921ff98a90f0020ffffff0f00204ff4648f88a8ffffff0f0fa04f10204f546f8f01200f2f3fff6ef60ff0",
  "20cfccecbf33779f1335dfdd7fff11359f1135ffffffff11359f11359f1135ffffff9f1fb5df5575df5575",
  "9f11359f3f35ff5df59ff135df55751f207132222310892g19/10012f101021100021ffffff988fa950103",
  "15444659f88a9122f31ffffff18f021565465ff2460f006f0f08d21ff9caffc9ca9fffffff88ca8f11531f",
  "004f0fffffff00faff0143fff4465f00420f22f30f44cf4f8f420f644642f227322227322ab73fa3273262",
  "273ffffffaaaffb2232732222f3ffffff222ff3667677ffffffa22273aaaffb666ef72af273ffffff1fff7",
  "119fb3119f93179f9311df931ffffff19ff3119f931f9f931ffffff19ffb1fbff335dfd7599f9313bff337",
  "ffdf519f9f1fffd75ff2061000261008961681061040071fffffff888f90010f1000061ffffff000fe1401",
  "06144446f8888e9022fff644cf508f16f4644650f2460000661008f616c54652626f2fffffff004f000146",
  "0000460ffffff0f0fe04014604454658004608aaff8644cff08ff604644641f2060100220f089217810211",
  "40020ffffff100020101020100020fffffff88faf5010205444659111311f2f30755df51fff307666664ff",
  "06062f2226ffb236ff223ccf8a8ffffff40f02040f02040f020ffffff40ffa051f13144f465c0f030f2ff3",
  "064fcf4f8f02046f4f42f22622233622fab636a326326f262ffffff22226222326f222f62ffffff222fe26",
  "23262666667a22262ffffff666ef62af262666666ffffff000f20008f21ffffff26f222ffffff000020001",
  "020111131ffffff00ffa0ffffffcccced800020022f30f66ef64cf4644645642f236f0802ff0f8f2f68102",
  "f0c002fffffff8888bf4c546f08002g13/48102f4c446f8f002fffffff6c4cffffffff4ff46f1f20601002",
  "2f119931781121g12/100020ff10201f0020ffffff100fa0d8ffa8544465900020g12/18f02f76f7660f24",
  "6f00066000fdf1681461040460ffffff000460ffffff000460ffffff000fe0c89fe866666791157102ff70",
  "644cf408f470464464ff6f6444466444cd65fc546544446g13/445465444464ffffff444fe4667666cccce",
  "dcf4464f66f74644cf54cf4644f4465g108/4f6565444764f4cd65ecddfd444564g12/445564eeeffeffff",
  "ff444ff444556444456fc44564ffffff755df56ef766ffffffff2a62880f20aabf23f8f8218c0820ffffff",
  "88182f881820880820ffffffcc4fefc898a8fc5c658808208a2f31ec4cf4f8f820ce4d7f4f207040023040",
  "8931681f314454f4fffffff00030ffffff400030ffffff400fb0623232444ff5c000304f2f30f66ef64ff1",
  "304644745f7f75ff5f644fdd656f54655f5575ffffff4f54644f54644f5464ffffffcfdfecff5465ffdced",
  "cf54644fff746f5cf46ff6666f76660f20740f22240fa9256f30250f20f4ffffff8fa8ac8fb8ac0f2024ff",
  "ffff1f3fb54f30244f646f8f20242f2f366f6cff0ff0244f64641f3171333333f08921681021f40021g12/",
  "001020000020ffffff000faff01021ffffff8f00ff022f30644cf408f0204654644f65740af2200ac9216a",
  "50210e4020ffffff0a4020g18/4e4fef4a50204f44658a5020fa6f30eeccff0af020fe4564g108/0f286f0",
  "40a240489256c1f2f0409f4ffffff040824041834g12/040fa4cc98ac444c6fc44c6406ff34644cf42efa2",
  "646fc64"]

/-- Packed bitset 4 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask4 : Nat := sunMask% [
  "g18/7ff5fdf53fffffffff6425fde437fef8b7fcffffff4faffcc0ffffef67ffc0affdeaaffc6ffdfcf8fd",
  "fe66fffeg13/7dffffb1g16/b1ffffb1ffff3bg11/bffff7g11/3dfffffbg10/bffffffdfff2ffffefffff",
  "fbfffff7f77fffebffeg13/a7ffeff77feffffff7f7fff6af3fefeg10/aabffeeffffeffffff6e77fe9ff1",
  "feg15/1fdfeg23/2fbfcg12/caf9fcc6f5ffa2ffff8afffeg18/ef65feffffffbfffffffb9fdff6ffeffff",
  "ff8fbdfdeff7feffbbfcffffffcf3fffcff1fcfffdff8faffd8f2g12/3fecfeffcg108/3f33g32/3337ff3",
  "153fff1b3ffffffffdf9ffff1f1ffdf55ff9fdfff9bg11/df5ff5755ffff2ffeffffffffdg10/c9g10/89f",
  "fff1fffff03ffeffffffff4ffff4ffffff4ffdff8ffdf26ffcff4ffcfcfffcf64ffcg218/6dffffffffb9d",
  "ffffb37fff54g10/9ddff2f95fffd33ffffffff4f4fff51f1ff474fff9fcfff832fffff4dfff9f1ff4745f",
  "fffbg16/dd5fffeeg16/8ddfff4bffdffffffff8ffff1f5fff6d5fff8fffdfbaffdffcdfffffffff6e7ffb",
  "ffbfffffffff9fffdf9b9fdffbg15/bbbbfffdfffdg13/df9ffdfffffbfbfffbfbffdfffdfffffffdfffff",
  "ffff5ffffffff7ffffffff7fffcfffeffffffc4f5ff66f1fef4f3fcg11/cffffff67fdfdfffffff6fffe6f",
  "fdfcfefffe4ef5fcg12/7fffff7b7ffffeg10/727g10/23g11/2ffffeffff776g15/7f6fffffffff76eg11",
  "1/6f67g15/d5dfffc4fffffffffddddff6c77fffdf7g14/ddf5ffceddffcfcfffffffff6f6g15/1fbffeff",
  "ffff31dffdf919g14/11fdfdffffffffbbfcffffffff0ffcd8fffc57fdfd919ffdg13/8ffff76fffeg19/d",
  "57fdf42g10/60dfdfffffff4b7fcffffffdf3ffdccfffcffffff959ffdc6fffcef6dfdfff5fce64dfcffef",
  "fefffffff5dffdfffffff55g15/6455fffdfffdffffff5f5ffd6ef7fececdfdcfcffdf66ffc6feffffff7f",
  "c6f6g111/cf6g10/dfffdfdfffdfccffeg19/efffeffffffeffffffeffffeecfffcccffdffffffff7ffdfe",
  "fffeg25/bfbfdfefffeffffff8ffdffeafffffbfbfeffffffcfffffcafdfefeffff8efffd8bfffdeffdfcf",
  "ff9fcceffff5f7dffffffff77dffd7f7ffdg13/7fffdfffffff77ffdffffff5fdffd7fffff7f7ffff7dffd",
  "5f7ffdff7ffffffdfd577dfd5g13/dg11/5fffffffff4ffffd6f55fffffffcg11/cfffdfdffdffdefffff4",
  "fffff6ffffcfffffeff77fffff1feffffff7ffffdfff9fdfffffeffffffcffdfdfffbfefff7fcffffff5ff",
  "ffdfff1fdfff7ff9ffffd2ffffeeffdg122/4f6dffffffff7bdg10/e4fffffffff0a4dg26/caf9ffefefff",
  "8adfffffffffefcdfffaffffff7g111/cf6fffffffffbfdffd7f5fffffaffeg12/6f3ffeg12/6f2fffcffd",
  "fc6f6fffefcffdfffffeefcdfefffbfe5ffdfe"]

/-- Packed bitset 5 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask5 : Nat := sunMask% [
  "g26/7g16/df7fffbg17/1fffffff7ffffbfffffbffdfffffffffdg116/3g11/bfffff7ff7ffffbg20/efff",
  "7feg30/eg23/9ff9g17/3g44/dffdfddff5ffffffffdg23/ef65ffffffffbg13/6g15/eff7fefffbfeg26/",
  "afffefag14/eg116/33g38/bdfbfff3f3g15/1f1ffdf75ffffffffdg14/dg51/dfffff7fffeg13/5ffffff",
  "fffdg11/dg11/cg225/dg15/bf7g20/2ff5g21/3f1ff47g23/bf5g34/eg18/dg23/dfffff7g10/ag21/bff",
  "bfffffffff9g12/bg15/bffbg21/df9ffdg13/bffdg11/dfffffffff5g17/7g20/6ff1g26/67fdg51/bg29",
  "/3g22/777g141/6fe7g22/cg15/6ffffffff7g20/efffffffeg27/1g50/bfeg12/d9fffc77g23/bg76/cff",
  "ffdg12/cffffdfffffffff5fdg19/ddffdffffffff5g15/7dfdg23/7g15/77ffdg255/bg20/effffffffbf",
  "eg15/dg29/9fcg20/dffdg31/7g22/7f7g14/dfffffffffdfdffffff5g25/5g15/7ff5fffffffeg17/dffd",
  "ffdffffff5g16/eg222/5ffdg22/7g39/cffdg146/df6g11/dffd7fffffffag15/7ffffeg18/dffffcffef",
  "ffffeg18/bfeffffff"]

/-- Packed bitset 6 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask6 : Nat := sunMask% [
  "g36/77f7fff7b7fffbbg15/d3g18/bg12/dg22/dg29/9ffff3bg16/7g11/bdg16/bg31/7g29/7g33/eg25/",
  "1g17/3g44/cffdffcff5ffffffff8g26/5g32/dffffffff7fffffbg14/dff1ffffffffdg139/b3g38/bff3",
  "fffff7g15/bf1ffdff5ffbg20/5g335/dg15/bf7g20/3ff5fffdfbg14/51f1ffc7ffffdg18/bf3g29/7g21",
  "/dddfff7g17/7f7fff7f7fffdg31/bfffffffff9g28/bfbbg21/df9g14/bfbg24/5g17/7g14/d5f7ff7ff1",
  "fff4f7g20/67fdg21/eg28/7bg16/77g11/2bg16/effff77eg143/e7g32/ddffff7dfffffdf7g14/ddfdff",
  "cfffffcfcg46/bg16/ddg12/bg15/d8g29/ag31/7g27/eg16/eg11/dfdfffc6g13/5g21/ddg27/7fd7g20/",
  "7ff7fffffdg269/bg14/dg29/cffdffffffff8effffag14/9g11/dg10/dg34/7g16/7fffff7fffffffdfff",
  "5g14/dg52/ddg28/dg252/dg10/dg51/cff9ffffffff8fdg137/eg41/bg24/dffffefffffcg18/bfffffff",
  "f"]

/-- Packed bitset 7 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask7 : Nat := sunMask% [
  "g27/dg22/bffbffffffffbg23/bff9fffffffbfdfbg125/7affbff6fffffafbbg32/7ffff6ffffffeg11/e",
  "g14/7f66ffffe8ffffcf79335ffffffeffbafefd5g38/cffdfcd7d567ffffffcg23/dffffdffffffffddg1",
  "1/7g32/7ffff5dffdfddfddg23/dfdfffdfdg112/7ff7ff77g36/3ffb33ffffffff9fbdfffb31fddf75fff",
  "fff7ffff5g15/dfdg328/e5fddfffffffff7fffffdfdg33/7fafe3ffffffcfcfffffffffefag10/bffff47",
  "cfe5ffff64fff777g11/7fff7g25/7ffffffffdfeffffdffffdfe5g23/4ffffe6fffffff9bb7df9f9g10/b",
  "3eg40/1625dffefffffff7fbff0g11/0ffffe6ffffefffffffeffffffffbbffff9bg43/45fdeg22/9ff4ff",
  "dff6fff6ffbbff7afefebfbffe7afffeg19/abafebffffffffbff3efff6eg29/6ffefe7g108/2fff6fff9f",
  "ffefefbffffb2fffcfeg19/3fa3g14/effbff6g33/ef5fff68f1f33g11/2g27/bf2bffffff5fcfefffffac",
  "77ff6g20/bf1ff77ffefcffffff7f77dffffff6fffffcff7g20/67f7ffffffff4fffeccfffec6ff7g23/5f",
  "c67ffeeg13/dddfdfffffffff7g20/7g13/dfffffffffddddfdfffffff7fffdg12/dfddfdg228/afffffff",
  "fbffeff9g20/bffbffffffffcg14/dg23/9ffcg17/efcdb9g31/3e3f3ffffffcf8fb9eff3334fcff5g11/0",
  "g11/0c7edf55fff75ffdf7fffffff7fff77dfd5g20/7ff7f7ffffffdffffdfffff5ffdfffffffff5ffff4g",
  "11/67g221/5fff7ffffb3ffffbfffffb2fffebeg37/cffd6f4fcdeg139/9fff6ff5ffffbdcfad7fff6fdf8",
  "9g34/efe5dffdbcddcfeg22/bfed7fdf4"]

/-- Packed bitset 8 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask8 : Nat := sunMask% [
  "g62/bg23/bffdfffffffbfdg128/affbff6fffffffbg33/7ffff7g18/eg17/6ffffe9g20/bg44/dffdg14/",
  "dg23/dg14/dg44/7ffff5g33/dfdfffdfdg156/7ffb3g11/bffffbg35/dg330/eg92/bffff47efefffff6g",
  "48/7ffffffffdg43/eg14/9fbg10/bg42/1g14/7fbff5g11/5ffffe6ffffefffffffeffffffffbffffffbg",
  "70/9ff4ffdff7fff7fffffffffefeffbfff7ffffeg20/bg12/bff7g35/7ffefe7g108/6fff6fffffffefef",
  "bfffffffffcg81/5fff6g47/afffffff5fcffffffffcg25/bffff77ffefcg17/6g29/67f7ffffffff5ffff",
  "dcffffdg27/5fd67g17/dddfdg30/7g13/dg22/7fffdg12/dfddfdg228/eg47/cg38/dffcg17/efddfdg35",
  "/7g35/5g11/5c7edf5g23/7ffdg24/7f7g17/5g17/5g11/6g222/5fff7g10/bg50/cffdg150/6fffffffff",
  "efaf7fffffffag35/eg40/7ffff"]

/-- Packed bitset 9 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask9 : Nat := sunMask% [
  "g62/bg23/bffdfffffffbg130/afffffeg46/eg41/ebg65/dffdg14/dg287/bg13/dg373/edg91/bffffdf",
  "efedffffeeg56/dg43/eg14/9g75/dg11/dffffeeffffefffffffeg92/dg50/ebg12/bfffeg37/eg111/ef",
  "ffefffffffefefbfffffeg43/eg39/efffffecg16/eg29/efffffffdfcffffffffdg157/dddfdg44/dg26/",
  "dg12/dfddfdg228/ag89/dg17/efddfdg71/dg11/ddfedfdfffffdg65/dg17/dg256/eg43/cffdg146/bff",
  "fefffffffbfefafffffeg85/"]

/-- Packed bitset 10 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask10 : Nat := sunMask% [
  "g50/bg35/bffbfffffffbg130/affbff6g65/eg17/efffffbg17/effbbg43/cffdfedff56fffffffcg97/d",
  "dg29/dg114/7g43/7ffb3g18/7ffff7g12/5g15/dfdg328/eg67/cfeg27/cfffedffffeg69/dfeg29/eg14",
  "/9fbg53/1f2fdffeg12/0g11/0ffffeeffffefffffffeffffffffbbg49/65g25/bffeffdg19/bg30/ebag1",
  "5/effffeg32/eg111/6fff6fffffffefefbffffb2g27/a3g14/effbff6g33/ef7fff6g17/2g27/bf2g18/d",
  "g25/bffffffffeg72/cfff7g23/7fcffffeeg13/dddfdg30/7g23/ddddfdg24/dfddfdg291/dg26/cg17/e",
  "fcdfdg32/e7g14/eff7g19/4g11/4cfedfdffff7g17/77g27/7g19/5ffdg14/5g11/7g222/7fff7g10/bff",
  "ffff6g43/dffdg150/7fffffffffefaf7fff6g51/efeg31/"]

/-- Packed bitset 11 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask11 : Nat := sunMask% [
  "g62/bg23/bffdfffffffbfdg128/ag13/bg38/eg18/eg22/edffffdg60/dffdfdg12/dg287/bg13/dg373/",
  "eg21/dg35/ag21/efag10/bg15/cg56/dffffffdg31/dg19/dfdg12/eg60/dg11/dffffeeffffefffffffe",
  "g15/bg70/dffdg17/efeg33/eg13/bfffeg37/eg111/efffefffffffefefbfffffffffcg39/eg41/dfffec",
  "g65/cg36/cg47/eg11/dffffdcffffdg27/dfdg19/dddfdg44/dg26/dg12/dfddfdg228/ag47/cg38/dffd",
  "g17/efddfdg71/dg11/ddfedfdg26/dg44/dg252/dg65/cffdg146/bfffefffffffbfefafffffffffag35/",
  "eg45/"]

/-- Packed bitset 12 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask12 : Nat := sunMask% [
  "g22/bfff3fbffffffff5777fffff3fffbg16/1f737fff777fdfffff7bff7fffffffff5f7g20/dg13/affff",
  "fffff7fffffffaff2bg19/effffffffedfefffbg10/ag10/2f7bffffffffbffbff7fffffffbg26/eg24/ee",
  "fffeaeg22/9ff9g17/b37ffffbg37/cffdfecff567efffee8ffffeg18/4f757fffffffbfffbfffffffff0f",
  "efffffff5ff77f6ff56eefaffeg12/dffdec6ff76fcfcffc2f2fffffffffdffdfcg114/1f717g37/9ffbbd",
  "733337g12/517137df757fffffff9g11/dbf9fdg114/affbffffffffbffbfffbfbg20/efffffeefbg14/eg",
  "11/efffffaeg11/bfbg119/defffffffbffdfffbg21/d0ff5fdebfbeg13/45f5efc7ffffdfffedg12/5bf1",
  "g12/eg21/eg10/ddffdfffdfcfeefeeg17/efffffffcdfecffeg21/3f7b6ffffffff9fbfdffffffff3g10/",
  "dfffd3ffb2efe7f26g12/7d31265ffd6fffffff3fbff5ffffffdffff5fffffffff5eg16/bbfffffaffffff",
  "f55f7ff4ff1g26/67fdg21/af1ffffffff2f7f6g14/bfff7ffffefffffff777ff7ffffff6a2ff6g12/67ff",
  "6e67efe7eeffeg133/7f737g13/7ffb3fffcg15/6fff6fffa3g16/b9bf6ff7ffefcg27/5f7f6g14/bff37g",
  "12/55fff5ffff25ffafaeg12/dfffbdg24/5ag10/cff57g13/7g29/eeffeeg12/efffee6ff7ffddfffd46f",
  "ffcffffff5ef5fcg19/dddfdfffff7ff5g15/5ffdff7f77f7g12/7f77f7dfddfdg18/5g263/dfffffefffe",
  "effffeeg12/cdfdeffffdedccfffcg13/efdfcffffff5f717fffffffffddfdffffffff5g10/77775ffffff",
  "726f36g12/63333f6f6ff7fecffc5f3ff5ffffff7ff1f5g10/7g17/77ff5g13/75fff56cfff766g14/7765",
  "ffdfedffdfecfffff4g11/6g222/5f7d7fffffffffdbbfffffffff4fefffffff5g29/cf7d66ffffffcffff",
  "effeffeg126/df796ffffffffdd9fd7fff3fffafffffffff777f777fff37g18/ddbdfcd74feffdcfecffff",
  "fdffffff7ffbf6ffffff"]

/-- Packed bitset 13 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask13 : Nat := sunMask% [
  "g26/7g12/7g29/7fffff7g23/7g57/3g47/bg25/bg37/eg25/efffffeg25/bg17/bg44/efffffeff7fffff",
  "fffaffffeg20/77ffffffffbg13/6g18/7fffffffeg26/efffbf6g14/eg117/3g38/bffbfffff7g15/bf3f",
  "ffff7g21/bfbg351/bg22/3ff7fffffbg14/77ffffe7g22/7bf3g119/bfffffffffbg28/bffbg23/bg14/b",
  "g26/7g17/bg15/7f7ff7ff3g26/67g23/af3g10/7g16/bg16/777fffffffff7a7g21/77eg143/77g14/7ff",
  "fffffeg24/7g20/6fffffefeg46/bg33/eg43/ag13/7g45/efffeg21/7fffffffff6fffefffffffff7feg3",
  "2/7g15/7fffff7g17/7f7g27/7g337/73g22/7g10/7f7fffffffff27g15/eb7bg10/efffff7g12/3g61/eg",
  "35/eg11/eg224/7g23/6g41/7fffffffffeg139/7g23/eg53/eg18/bffffffff"]

/-- Packed bitset 14 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask14 : Nat := sunMask% [
  "g216/2g11/bffbff7g65/ag23/bg20/bf7g42/effffffff767ffffffeffffeg34/bg28/7efffeg25/effff",
  "fffffeg129/bg47/73fb3g14/3ff3fffff7fffffffbg389/3g24/7ffffeg87/eg55/7g12/bfbg26/3ffbeg",
  "23/ef7fff6fffffff3ffff7g11/7g27/bg20/7ff3g51/bf3ffffffffeg47/ebeg15/efffffefeg141/7g20",
  "/bg24/efffe3g20/6g35/7g45/afffffag17/bg26/bg62/eg17/effff7fffffffff7fffefffffffff7g489",
  "/3ef3g13/e3ff3g18/7g11/7g29/7g21/7fefff7g37/6g11/7g222/7g69/6g163/7g23/7fffbg27/efeg22",
  "/bffffffff"]

/-- Packed bitset 15 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask15 : Nat := sunMask% [
  "g157/7g61/bg11/bg95/bg17/bg44/efffffeff7ffffffffeffffeg21/7g35/7g10/eg24/7g10/eg132/3g",
  "38/bffbfffff7g15/bfffffff7g23/bg116/eg11/bffbfffffbg29/bg14/eg17/eg14/bg128/bg29/3ff7g",
  "21/7ffffeg23/7ff3g116/7ffbfffffffffbg28/bffbffff7g21/7g11/3g26/7g17/bg14/77f7ff7ff3g53",
  "/3ffffffffeg48/b6g21/efeg141/7ff7g14/7g32/7g20/7ff7g51/bg91/7g71/7fffffffff7fffeffffff",
  "fff7g443/bg35/7fffffffff36g15/e3g18/7g345/7g67/7g20/eg141/bg83/bffffffff"]

/-- Packed bitset 16 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask16 : Nat := sunMask% [
  "g26/7g23/bg16/1fffffff7g10/bg12/5g116/2g11/bffbff7fffffffbg57/eg23/9g20/bg44/cffdfedff",
  "5ffffffffcffffeg18/eg25/6g15/eff7ffefag33/efag12/dg158/bffbff733bg15/1fbffff7g399/2ff5",
  "g21/5ffffc7g23/bf7g34/eg18/dffffeg35/eg21/bg12/9fbg10/bg15/bffbg21/df9feg14/bffdg11/dg",
  "27/bg20/6ff1g26/67fdg23/bffffffff7g18/bg28/7b2g16/7ffff77g142/7g25/cg15/6fffffffa7g17/",
  "dff6g35/5g49/bg15/dffffdg25/bg10/cg47/eg17/effffeeff7ffffffffc7fffcfffffffff5fcg19/ddf",
  "fdffffffff7g15/7ffdff7g20/7ffdfddfdg288/eg32/dfdg21/dfcg20/ddfdg31/7eg15/efffff7f6g14/",
  "dg11/dg32/5g18/5fffff7g19/dffdg14/cg11/eg222/5g14/bg10/6g39/cffdg146/dg13/dffd7fffffff",
  "ag15/7g23/dffdfcffeg14/dfffffffffbffffffff"]

/-- Packed bitset 17 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask17 : Nat := sunMask% [
  "ffbdfdg13/bf73ff77f7g14/73737fdff35ffffffffbffff9g18/bfbdfffffffbfdbff77ff7g114/77f3b7",
  "bfbbbf7ff7fff7bg15/773ff7g12/7f3fbffbf3f7g16/bffffffffbf3b7777ff7dff9fddff3g35/3fffffb",
  "fdg13/bfbfffffffffbffffdfffbg19/dff575ffffff9f99g10/7f37g15/777bffbfdg26/bg18/1f5dfddf",
  "dffffffff7f3fdfdf7fffffffff5f3g15/7f3fdfff7fffffffdffffdfffffdg12/dfff3g11/bfffdfffffb",
  "fff337f3fdbdfbg25/777f7g13/df9fbff9g16/5f3fbg14/7fffffff57ffbfff5f5fd37fffffffdg17/7f7",
  "37f1f7fdg10/bffdfdfffffffffbfffffffffdg11/5f7fff5g112/7f9fff3fffff3fffff3fffff7g13/bg1",
  "7/dg27/bg22/d7ffbdbff9b99ff7bf7fff71f7g13/37b7ff9ff37fffffff5f1ffffbf1fffffffffbffffd7",
  "3g10/bf5ff575dffbff77577d775ffffff7ff7f7ff7g17/bffff7fff7ffffffff9ffffffdg16/bg14/577f",
  "ff7dffd77fd5f7ffdfdff7ff7f7ff7f7g15/7777g19/df5g14/7f7ff5g11/5fffff7fffdfdffffff7ffbf7",
  "fff7b7fdffbg13/7ff3b7g17/dfff5g19/5fffffffff9bd5ffff5ffffff7f73f77fbf7ffffff7ffff77g14",
  "/377f77ff77ffffffff3g36/7f777fff7ffffff555f7ff7ff77fffffff7ff7g14/7777f55f775ffffffdff",
  "ffdg19/7ff75fffffffff5f5ffffffffbf7fff5fff7fbf3fffff3fff9f3g13/7fff7g33/bg27/dff9fdf37",
  "33f51993dffff3g28/bbdg13/dfffdg30/77ffff9ff5ffb3f775f3fdf5fffff7f7fff7g18/93f7f5ffffff",
  "dffffddbfffdfffffffbffffdfff75fffffffff5f5f7fffdfffff7fffffff5ddf5fffffff57g15/777fff5",
  "dfff5ffffff5fdffdg19/77ffdfffffffff7ffdfddfdg108/dfff755f5f75fffff5ffffffff5f77g12/7f7",
  "f77g23/7g42/dfffbdbfbfbffffbffff9g18/bbffffbffffffffdg19/bfffdfbffdfffffffff9bddfdg15/",
  "57dd7dg31/7fffdg34/7dfffffffffdfd577dfdfffff7ff5ff7dfddg10/5ff7g14/77ff5ffff5g15/df5g1",
  "2/5g14/7f77f7g219/dff57ffff73f7g13/7f7g37/dff5g29/7bfff7dg110/9ffb7fffffff9d9fbd7fffbf",
  "fd9g15/773f37g14/7fffddfffdg27/bf7d7fdf5"]

/-- Packed bitset 18 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask18 : Nat := sunMask% [
  "g62/bg23/bffdfffffffbg130/bffbff7fffffffbg72/7f77ffff7dffffdg78/dg23/dffffdffffffffdg1",
  "1/7f7g72/ddffffdg110/bg10/bdfbg45/9fbg19/7g36/dffbg32/3g14/bg24/dg11/5f7fff5g168/dg65/",
  "7fffffff1g33/7f3g23/bg10/bg36/7g35/dg38/d7g18/dg12/7f7g55/7f7ffdg11/dg34/bg70/bff7g67/",
  "3g38/7fffff7g110/bf7g11/bfffff7fffdf7g79/dffffdfffffff9dfbdg53/dg30/77ffff9g12/bffffff",
  "fff7g24/b3f7f7ffffffdffffddffffdg27/7f5f7fffdg13/ddffdffffffff7g21/7g13/dg22/77ffdg126",
  "/dffffdg11/dffffffffdg93/bfffbfffffffffbg33/dg38/bffdfdg17/dffdg71/dg11/d577ffdfffff7f",
  "fffffffdg11/5g21/7ffff7g17/dg12/7g16/7ff7g247/7g75/7g111/bfff7fffffffbfffbf7fffffffbg3",
  "5/7g45/"]

/-- Packed bitset 19 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask19 : Nat := sunMask% [
  "g12/b311df9bd9df7755ffffffff66d6df2a02cffb99ff1f51dfca89cf82f2ff4644ffc6c4cf0288cf0642",
  "fff645eg19/35119f19119ff444ef6446cf64d6df0004cff00fff1951df8ad99f00888f555dff98888f040",
  "28f0443cf0000afffffffff22fffffffff911dffd51dffe66fff802dffc56fffffffff901fffffffffa89f",
  "ffe44dfff44fff880dff88fdffcccfffcf4ffffffff91f99ffffffff1339f9d319fc664efe0f28fe476ff8",
  "020cff02fafffffffccedff88a88fc474cfffffff80288ff560cf8020bfffffff5f00bfffffff3f119ffff",
  "fff5f55fffff29f7fdedfffffffff03ffffd1ff9f9f9f1f409fff66ffdf889f1f009f1ff4df5f00bg115/9",
  "9119fffffffb91f9f99f19fdd55fff9539fffffff9911fffd55ff9951df9f99bf99519fdd75df9fd19ff9d",
  "99f9d53df9911bg115/88facfffffff3ff9df39f9ff44feeff0faef64ffdf4cfecff4f9ef19f9dffcfdcf4",
  "ffccf44fcdf80fccf00f8cf04f8cf00f8eg115/00f08g13/3bf3bf55fdff64f6cf64f6df00f4eff0f3af19",
  "f1dfccfdcf80f08fc4f4cfdcfccfffffff0cf0ef00f2afffffff809f8fffffff3191df5dd5df5ccfef60ff",
  "8g14/591bf19d1df98898f22a2ffffffffa0808f0080af04c4df00f0afffffff1131g14/5d75ff5575ff71",
  "37ffffffff3333fff531ff1971ff99bdff3131ff55f5ffffb9ff11b1ffd575ff913fffffffff00f0cfffff",
  "ff31f19f99f19f44f4ef62f2af64f6df00f0dff4f5af99f9dfecfdef84f08f44f4ff91f1fff2f2af04f8ff",
  "22f3afffffff4444cffffffff1959f39199f44f4eff446cf6456dff222eff201aff9d1dff88d8fcccccf44",
  "4fff80808f20028f06f9cf0200afffffff1311dfffffff3311ff5f55df4646ff6606ff6656dffffffffa99",
  "ff9bdddf8a89df0210ff4644dfffffff3222ff0644dg13/6677eg13/5d5dff4445ef6647cf65dfdf444fff",
  "f545ff7f55dfcccfcf4445cf4455ffcccfffc44fcg19/9aff8fffffffb99f9f9dff9fdcdffffccfcffcdff",
  "f999fdff88fbf99dfdff88f8f98ff8fffffff989f8f999f9f9ecfef988fffffffff4444cg13/5d55df4f44",
  "efecceefffffffccecfffccdefddf5dfdddddfccdecf4444cfc4c4cf4454cf4464cf6666efffffff88c9af",
  "fffffff5519ffd55dfd44defe062cfe456dfc040cff1c1afd951df88c98fe262afcc44cf80c28fffffffa4",
  "4fef8160afffffff3222afffffff7555df99999f4444eff002aff457df0000cff881af1951df88c98f00f4",
  "9f44c4cf80808f48408f1551df0000afffffff820f8fffffffff3f9f99bf9fcf4feff10fafff5fff917fdf",
  "f08fffffffff888f8f900f8fe4dfff808fffffffffb77fffa20fbfffffff1119dfffffff3111df1919dfff",
  "ffff7113df7557df555fdff11fff195fdfd999df1111df5555df91b1df1f11df155fdf5151ffffffff4100",
  "8fffffff71119f5d55dff445ef600f8ff4f6dffffffff00faf7951dfef898f40028f4f44cfc0808f55139f",
  "4c40cf5111bfffffff531fbfffffff3333bf9b119f5755ff6656cfffffff0200cff201af5ff5dfca8f8f82",
  "808fceccdf83808f22f08f06f0cf024fbfffffff6a22bfffffff39fb9f9d319f6e66efe9228f6c76df6a22",
  "eff8f3af1f79df99a98f0a208f4ce4ef98b08f092aaf2c60cf0c20afffffff11119fffffff7555df1911ff",
  "d555g14/9111dff151bf1951df9d999ff1119ff55dffffffff11119f1559df1ff1bfffffffc455cfffffff",
  "31119fffffff4445ef60039ffddfff0001cff889af1951df888f8f80218fffffff82818f88898f8cc9cff4",
  "ffefffffff0ff08fffffff31919f1d919f44c4ef6f828f75d7df00c0fff081af1dd1ff89898f26a2af4fc4",
  "cff1d48f0082afffffff20cfafffffffff048fffffffff11ffff55dfff66ffff139fff56dfff0fcfff0faf",
  "ff5fdfff898fff00cffff6efff808fff108fffc8cfff01afffffff"]

/-- Packed bitset 20 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask20 : Nat := sunMask% [
  "g12/3311df9b99df5755ffffffff6656df0200cffb99ff1b51df8a89cf02f0ff4644ffc6c4cf0200cf0640",
  "fff645eg19/31119f19119ff444ef6446cf6456df0000cff00fff1951df88999f00008f5555ff98888f000",
  "08f0441cf0000afffffffff22fffffffff911dff911dffe66fff802dffc56fffffffff901fffffffff889f",
  "ffc44dfff44fff880dff88fdffcc8fffcf4ffffffff91f19fffffffb1319f99319fc464efe0f28fe476ff8",
  "020cff02fafffffffccedff88a88fc474cfffffff80208ff560cf8020bfffffff1f009fffffff3f119ffff",
  "fff5f55fffff29f7f56dfffffffff01ffff51ff9f9f9f1f009fff66ff9f889f1f009f1ff0df1f00bg115/9",
  "9119fffffffb91f9f99f19fdd55fff9139fffffff9911fffd55ff9951df9f99bf99119fdd55df9f919ff99",
  "99f9d51df9911bg115/88f8cfffffff3ff9df19f9df44fceff0faef64ffdf44fccff0f9ef19f9dffcfdcf4",
  "ffccf44fcdf80f8cf00f8cf04f8cf00f8eg115/00f08g13/3bf3bf55f5ff64f6cf64f6df00f0eff0f1af19",
  "f1dfccfdcf00f08f44f4cfdcfccfffffff04f0ef00f0afffffff009f8fffffff31919f5dd5df54cfef60ff",
  "8g14/191bf19d1df98898f22a2ffffffff80808f0080af04c0df00f0afffffff1131g14/5d75ff5575ff71",
  "33ffffffff3333fff131ff1971ff99b9ff1131ff5575ffffb1ff1131ff5575ff113fffffffff00f08fffff",
  "ff31f19f19f19f44f4ef60f2af64f6df00f0dff0f1af99f9dfccfdef00f08f44f4ff91f1fff2f2af04f0ff",
  "22f3afffffff4444cffffffff1119f19119f44f4eff446cf6456dff222eff001aff951dff8898fcccccf44",
  "4fff80808f00008f04f1cf0000afffffff1311dfffffff3311df5f55df4644ff6202ff6656dffffffffa99",
  "ff9bd9df8a89df0210ff4644dfffffff3222ff0640dg13/6677eg13/5d55df4445ef6447cf655fdf444fff",
  "f545ff5f55dfcccfcf4445cf4455ffc4cfff4445cg19/98ff8fffffffb99f9f99ff9fdcdffffccfcffcdff",
  "f999fdff88fbf99dfdff88f8f98ff8fffffff989f8f999f9f9ccfef988fffffffff4444cg13/5d55df4f44",
  "efecceefffffffccccfffccdef5df5dfdddddfccdccf4444cfc4c4cf4454cf4444cf6666efffffff88c98f",
  "ffffffb1519ffd55dfd445efe0428fe456df8040cff141af9951df88c98fa262afc444cf80c08fffffff84",
  "4fef8140afffffff3222afffffff7555df99999f4444eff002aff457df0000cff001af1951df88898f00f0",
  "9f4444cf80808f00008f1551df0000afffffff800f8fffffffff1f9f999f9fcf4feff10fafff5fff911fdf",
  "f00fffffffff888f8f900f8fc45fff808fffffffffb77fff800fbfffffff1111dfffffff3111df1911dfff",
  "ffff7113df7557df555fdff11fff195fdf9999df1111df5555df9191df1f11df155fdf1111ffffffff4100",
  "8fffffff71119f5d55dff445ef600f8ff456dffffffff00faf5951dfcf898f40008f4f44cfc0808f51119f",
  "4440cf5111bfffffff131f9fffffff3333bf1b119f5755ff6656cfffffff0200cff201af5ff5df8a8f8f02",
  "008fceccdf83808f02f08f06f0cf020fbfffffff2a22bfffffff39f19f19319f6e66ef69228f6c76df2a22",
  "eff8f1af1f71df99a98f08208f4c64ef98b08f0920af0c60cf0820afffffff11119fffffff7555df1911ff",
  "5555g14/1111dff111bf1951df99999ff1119ff555ffffffff11119f1551df1ff1bfffffff4455cfffffff",
  "31119fffffff4445ef60039ffddfff0001cff889af1951df888f8f00018fffffff80818f88898f8cc9cff4",
  "ffefffffff0ff08fffffff31919f19919f44c4ef6f828f75d7df0080fff081af19d1ff89898f22a2af4fc4",
  "cff1908f0080afffffff008fafffffffff008fffffffff11ffff55dfff66ffff139fff56dfff0fcfff0faf",
  "ff5fdfff898fff008ffff6efff808fff108fffc8cfff01afffffff"]

/-- Packed bitset 21 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask21 : Nat := sunMask% [
  "g24/7f77ffffffff7ff7ff7f7fffffffff7f7g15/7f77ffffffff7fffff7fffffff77g33/6ffffefefff77",
  "g11/2efffbb7fffffffffeffffff77fffbaefff6f6g23/6g10/bffffff7ffffeefffffefffff7g10/beg17",
  "/7fffffeffffafffffaeg24/bg11/bfffff3ffeff6ffeffffffff7g26/efffffeff6ffffffffag14/bg10/",
  "66ffffffffbg13/77ffffffff7g13/effffff7ffffffffbfffffffe6ffffefff7f6fffffffff7f77g119/3",
  "g23/7g14/bff3fffff7ffbbf3ffffffffbbfffffff7fffffffffbg10/bff3g119/affffffffbffbfffffbf",
  "feefeg21/efbffbbfbffffffffefffffeffeffeaffffeeffffeffbfffffbg119/6g15/bf7fff7ffffeg11/",
  "3ff7fffbffff3bf3fffffffff3ffffe7g16/3ffaff3ff3g118/7bg16/77ff7777g14/377bfff773ffbbfbf",
  "fffffff337fff77f7ffffffff33g10/bf7g12/2g15/bf3ffeefeffffffff77f7ff7ff3fff6f7fffbfbg27/",
  "2fffffffafffff3g10/6g10/bffff7b7fff66ffffffefff777g10/26ffffbg16/67effffbffff266fffbg1",
  "27/77g14/7f7fff6f67ffefeg17/67g20/6f77ffefefffeeeg53/eg17/eg59/e6g14/7fffffffeeffffeg1",
  "6/eeg21/7f66ffffffff767fff7ffeff7f77g33/7g13/7fffff7fffff7g14/efffffefffffeg11/eg343/7",
  "3g16/7ffff667g11/7fffffffff26ffffbf3ffffffffe3g10/efeffff77fffeffeffff73g119/2ffffffff",
  "bffbfffffbffeffeffeg14/3g26/6ffeffbfffff2fffff3ffbff3ff3g11/bg14/7b73ffff7g15/b773ffff",
  "77ffbffbg15/77fffffffffbfffff3ffbff7ff3g10/7g21/666fffeg11/37fbfffaebff3b7fffffffffb37",
  "fffffffffaaefffaaeg131/77g11/bg10/6g11/77ffff7g23/7ffffff7g17/bg14/"]

/-- Packed bitset 22 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask22 : Nat := sunMask% [
  "g42/7f7fffffffff7f7g15/7f77ffffffff7g13/77g64/7fffffffffeg11/bfeg47/7g17/7g29/7fffffeg",
  "36/bg17/3g44/eg17/ag14/bg11/7g53/7g17/6g23/7g119/bg50/bg173/bg41/bg11/efffffefffffefff",
  "ffeg203/eg20/bfffffbg118/7bg16/77g20/3f7fffffffffbffbffffffff7f7g15/3g11/bf7g12/3g17/3",
  "g20/7ff7g11/bg52/7g17/7g17/7g45/bf7fffbg344/7g70/76g22/77g443/bg53/bg20/efeg18/bg119/3",
  "ffffffffbffffffffbg23/7g26/6ffeffffffff2fffffbffbg32/7f77g20/bg11/bffbg16/7fffffffffbg",
  "11/7ff3g10/7g51/3f7g11/7fffffffffbfefffag199/7g24/bg14/"]

/-- Packed bitset 23 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask23 : Nat := sunMask% [
  "g145/7g18/7fffffffffeg13/eg29/7g10/bffffff7g64/eg25/bg17/bg44/efffffeff6ffffffffag25/7",
  "7g53/7g17/6ffffefffff7g132/3g38/bff3ffffffffbbf3fffffffffbg31/bg119/bffffffffbffbfffff",
  "bg32/bbfbffffffffeg11/efffffeg173/3ff7g21/7ffffe7g22/7ff3g118/7bg38/bffbfffffffffbfbg1",
  "4/7g11/3g26/3g17/bg15/7f7g15/bfbg41/3g10/7g33/777g16/bg16/efefffffffff2f6g348/7g71/6ff",
  "fffffff6g456/73g35/7g17/7g20/efefffff7g12/3g119/3ffffffffbffffffffbg50/6ffeffffffff6g1",
  "1/7ff7g118/7g51/bf7g11/7fffffffffeg140/7g11/bg22/77g35/7g32/"]

/-- Packed bitset 24 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask24 : Nat := sunMask% [
  "g145/7g18/7fffffffffefffffff7fffffeg40/bffffff7g17/7g29/7g16/eg37/bg50/eg17/eg80/7g17/",
  "6g23/7g171/bfbg173/bg50/eg11/efffffefffffeffbg215/afffffbg118/7g17/7g34/bfbffffffff737",
  "fff7ff7ffffffff77g77/bfbg52/7g15/7f7g15/777g47/7g419/76fffffffffefffffffeg503/7g20/efe",
  "g18/3g188/6ffeffffffff6ffffffffbff7ff7g53/7g28/7g21/7ff3g10/7g39/7g12/b7g10/37ffffffff",
  "fefffffeg146/bg22/7g54/bg14/"]

/-- Packed bitset 25 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask25 : Nat := sunMask% [
  "g39/7g16/7g18/7g23/7g45/7g11/6fffffb7g22/eg41/bffffff7g47/7g10/efffffeg25/bg17/3g44/eg",
  "17/ag26/6g53/7g17/6g143/bg38/bffbffffffffbbfbfffffffffbg28/bffbg335/eg15/bf7g20/3ff7ff",
  "ffffff3bf3fffffffff7ffffe7g22/3ff3g118/7bg16/77g20/3ffbfff777ffbbfbffffffff777g15/3g11",
  "/bg14/6g15/bf3g17/7ff7ff3fff6f7fffbfbg52/7g15/7b7g15/777g11/7ffffbg16/77g10/bf7g348/6g",
  "45/eg24/e6fffffffff6g13/7g442/73g16/7g18/7fffffffff67ffffbf3ffffffffe3g12/efffff7g12/3",
  "g119/2ffffffffbffffffffbg50/6ffeffffffff6g11/3ff3g118/7g46/effff3b7g10/b7fffffffffeeff",
  "fffeg238/"]

/-- Packed bitset 26 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask26 : Nat := sunMask% [
  "g15/bg129/7f7g26/eeefeff77ffffbeaaf6f73g11/3g10/eg10/bffffff7g17/7g28/eefffff6ffffbfff",
  "ffeg37/bbfff7g17/7g27/efffeg13/ef7bg11/3g65/3g17/6fffffabffffbfffff7fffff3g129/bffbg40",
  "/bg23/bbffffbg143/bg21/7g28/efffefeeffffebffefeafbfffffbg123/bg53/bfbfffffffffbffeg10/",
  "eg11/bfffffbg117/b7g17/7g21/7777fffffffffbfbffffffff737g15/73f3fffff7ffff7g10/2g13/bbg",
  "25/7g12/bfbfffffffff7g17/2g10/7g12/77g10/bffffff7g16/7fffff7g29/7g11/77g307/eg39/7g67/",
  "effe76effffffffefffffff7ffff77fffffffffbg13/bbg20/7f7g15/bg14/effffffffbfbag134/3eg13/",
  "bg50/67fefe6fffffbeg136/bg55/3g20/ebefaff7f3g11/7g117/beg10/bfbg28/77ffffffff7f7bfffff",
  "fff6fefef6feefffbfeef6b7bff7ff3g32/7f7g53/7g21/7ff7fffffffff77g39/777fffffffff7f7g10/2",
  "6g10/bfbffeafbg38/7g18/7ffff77g10/7g11/77ffff7g11/77g24/eg12/bg22/7g29/6fffffffeffffbb",
  "fff7ffffffbg14/"]

/-- Packed bitset 27 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask27 : Nat := sunMask% [
  "g145/7f7g26/efffefffffffffeg29/eg35/7g46/eg37/bffff7g17/7g47/7g12/bg65/7g17/6g23/7g173",
  "/bg23/bg149/bg50/efffffefffffefffffeffffffffbg192/eg10/eg11/bfffffbg118/7g17/7g21/777g",
  "12/bffffffff777g15/77fffffff7g15/7g40/7g14/bg27/6g23/7g18/7g16/7fffff7g350/eg112/6efff",
  "fffffefffffff7g503/7g20/efeffff7g13/7g161/7ffffffff7g17/6ffefffffeff6ffffffffbg110/7ff",
  "7fffffffff77g39/77g10/7f7g10/77g12/bffeeg40/7g23/7g80/bg22/7g37/eg16/bg14/"]

/-- Packed bitset 28 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask28 : Nat := sunMask% [
  "g174/eg13/efff6f7g23/eg35/7g35/eg71/7g45/ef7g12/bg65/7g17/6g17/7fffff7g197/bg200/effff",
  "fefffffefffffeg349/7g41/7g12/bg10/7g15/7ffffffff7ffff7g51/7g14/bg52/7g503/76g17/7g53/7",
  "g449/bg20/efeg150/bg29/7ffffffff7g17/6g11/6ffffffff3g88/7g35/7g51/7f7g11/7g12/bffeg169",
  "/7g29/7g17/7ffffffbg14/"]

/-- Packed bitset 29 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask29 : Nat := sunMask% [
  "g18/bff9g14/7fd7ff3f93ffff99ff3fd9ffffdffffffbffffdfffffd5ff3f9fff3fdfffffd5g20/3g23/6",
  "fdfff3f9fffffbfff3fdfffefdfff6fcfffffffffbfcfff2f9fffffffff2f8g11/a2g16/d1g16/d6g10/d1",
  "g10/cfffffc4ffffc4ffff80ffff9g24/9g14/bff1g14/eff6g20/efffffeff8g14/ag26/0g35/eg11/3ff",
  "fff1g11/0fffff6fffff8g11/dfffff1g118/b9g14/bff9g20/bf99ffffffffbfdfffffdffffff9fffffdf",
  "fbfd9ffffdfffffdg342/cg14/3ff3g20/3ff5fffff3ff3ff5ffffffffeff0ffeff4fffffcg11/9ff2ff2g",
  "10/dg17/dg29/dfffffdfffffdg17/dfffffdfffffdg126/4ffffffff7ffffffff5g14/eff6fffff1fffff",
  "5fffff9ffefffffeff2ff6ff4fffff9ffffffff7ff9ff6g13/dg15/3f9g15/7fdg11/9fffffdfffffdffff",
  "fdfff7fdg11/9fff3fffff3f9g11/bfffffffffbg23/effeg10/bfffbfffffefffffffbg42/7g16/dg15/7",
  "fdfff7fdfffffd5ff7ff5ffffffff7fd7ff6fddffefcfffeg61/dg11/9fffffdfffffcg15/bf9fffffffff",
  "bfdfffbf8g30/7g23/dffffddfffff7ffffffffefdeffefcffffff7ffeffffffffdffefe6g10/cg17/d5g1",
  "4/efdfffffdfffffddffffd5ffffdfffefe7ffefc5ffafc7ffffffffbfdfffaff5g10/a2g14/bf99g16/d7",
  "ff3f99ffff95ff3ff1ffefcfff6ff4ffefc4ffafe6ff6fdfff3fd9ff2f80g10/cg47/dfffffffffefcffff",
  "fefffefdfffefcg15/efcg30/bg17/7g41/3g17/3g10/80ffffffff7fffff7fdg18/6g10/9fff7fd1ffefc",
  "fff6f82ffffffffef85ff7f9fffffddff7f91g10/9fffffffff3fffffbfb3g20/3fb3ffff91ffffffffefd",
  "fffef90ffefdeffefd4ff3fffff3ff9ff2fdg12/2ffffffff3fffffbff9g14/6ff6fffff3fffff7ffbffbf",
  "fffffff6ff0ff6ff6fffff0ff2fffff3ff9ff2ff0g26/7fd5g20/bf91fffff1ff3fd1ffffdffffff1ffffd",
  "dffffffff3fffffbfd9ff3ff3g10/ddffffffff3g25/dg11/99ff3fd9g10/a9ffffffffaf89ffffffffbfd",
  "9g124/ceg52/dfffffefffff88fffffeffff88g10/d9ffff99ffffffff"]

/-- Packed bitset 30 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask30 : Nat := sunMask% [
  "g18/bffbg22/9bffff9bffffdfffffdffffffbg14/bf9g11/dg45/efffffbfffffffbfffffdfffefdg21/a",
  "g13/9g11/eg17/dbg17/eg10/dbg10/cffffffeg11/bffffdg39/bg17/effeg20/eg23/ag26/eg35/eg29/",
  "ag11/bg17/bg158/bg26/bffffffffbffbg677/eg32/effefffffbg14/eg11/effffffffbg44/bg31/bg35",
  "/bg33/bg47/eg217/eg114/effffcg23/eeg28/dg15/eg13/dg11/dfffffefffefefffbg32/eg17/bg23/b",
  "g23/eg29/eg80/eg56/bg77/bg10/8eg16/dg18/eg10/bg11/cfffffaaffffffffefffffff9g11/9bg10/d",
  "g47/dg11/dffffffeffffdg23/dg12/effffffffbg23/effefffffbg23/affeffffffffbffaffffffffbff",
  "bffag50/bf9g17/dg57/bg38/bg17/bffffffffbffbg136/ceg52/dg11/eag23/bffffdfffffffff"]

/-- Packed bitset 31 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask31 : Nat := sunMask% [
  "g36/7fd7ff7f9fffff9dg28/dfffffbfff7fdffffffdg46/dfffff9fffffbg29/dfffffbg11/9g11/bag17",
  "/7g28/d5g16/d4fffff5g10/bg24/9g17/3g17/7g29/cg14/ag26/4g47/bg17/1fffff6g23/bg119/9g38/",
  "bffbg23/9fffffdffbg356/cg17/7g20/3ff5fffffbg17/0ffeg20/dff2ff2g227/4g17/7g17/7fffff1ff",
  "fff5g20/6ffcg14/7ffdg32/7g17/7g13/bg21/7g13/bg132/7g34/dg11/d5g20/6fddffefcg77/9g45/bg",
  "32/7g23/dffffdg42/dffffe6g10/cg18/7g22/dfffffddg17/7ffefedffefcg15/eg248/bg77/bg118/dg",
  "47/ddg16/deffffdeffffdg30/2ffffffffbffffffffbg29/7g17/0ff6ffeffffffff2fffff7ffdff3ff0g",
  "26/7ff7g20/bf91fffff5g17/9g14/bfffffffddff7ff3g10/ddg46/dbg17/9ffffffffafcg11/ddg124/c",
  "eg64/9cfffffeffffdg11/dfffffbbffffffff"]

/-- Packed bitset 32 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask32 : Nat := sunMask% [
  "g21/bg20/3g11/3g29/3fffff3ffffffff7g44/eg17/7g29/2g25/eg59/eg11/eg54/3g14/eg47/ag26/6g",
  "35/eg11/7fffff3g17/7fffffbg17/3g170/bg26/bg677/6ffffffff7g23/eff6fffff3fffff7fffffbffe",
  "g137/bg128/7g50/7ff7g14/7fffffffeg89/eg119/eg24/7g44/eg35/efe7ffafefffffffffbfffffbg24",
  "8/bg59/bg17/bg10/eeg35/eg17/bffffeg17/eg18/bg119/6ffffffff3ffffffffbg14/effefffff3ffff",
  "ffffbffbg14/6g11/2fffff3ffbffbff3g26/7ff7g20/bffffffff7fffff7g62/3g41/7g23/bfebfffffff",
  "fbffbg124/eeg77/bg11/bg14/"]

/-- Packed bitset 33 in the quad geo3r00pos x certificate. -/
noncomputable def certificateQuadGeo3R00PosXMask33 : Nat := sunMask% [
  "g44/9fffff9g11/dg23/bg63/bf9fffffbg33/bg11/bf9g12/eg16/dg29/dg11/cffffffeg16/bg57/effe",
  "g20/effffffffeg14/ag26/eg35/eg11/bg17/ag29/bg118/bbg38/bf9g17/dffffffbffffffffbg680/eg",
  "32/effefffffbg14/eg11/eg85/bg35/bfffffffffbg13/bfffffffffbg37/bfffffffffeg119/efffffeg",
  "79/9g11/cg15/bg17/bfbg59/dg33/eg13/eeg28/dg23/dfffffdg11/dfffffffffefefffbg32/ag17/bg2",
  "3/bg23/eg29/ag68/eg11/eg56/bg77/bg10/dg17/dg41/dg35/dg11/dg47/dg18/effefdfffeg19/dg21/",
  "bg23/effefffffbg23/affeg11/ag11/bffag50/bf9bfffffbg17/bg14/bg35/bg56/bffffffffag139/ce",
  "g58/effffffag28/9bffffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R00PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R00PosXMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := (sunMask% ["g3240/"])
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := certificateQuadGeo3R00PosXMask2
private noncomputable def m6c0 : Nat := certificateQuadGeo3R00PosXMask3
private noncomputable def m7 : Nat := certificateQuadGeo3R00PosXMask4
private noncomputable def m8 : Nat := (sunMask% ["g3240/"])
private noncomputable def m9 : Nat := certificateQuadGeo3R00PosXMask5
private noncomputable def m10 : Nat := certificateQuadGeo3R00PosXMask6
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R00PosXMask7
private noncomputable def m13 : Nat := certificateQuadGeo3R00PosXMask8
private noncomputable def m14 : Nat := certificateQuadGeo3R00PosXMask9
private noncomputable def m15 : Nat := certificateQuadGeo3R00PosXMask10
private noncomputable def m16 : Nat := certificateQuadGeo3R00PosXMask11
private noncomputable def m17 : Nat := certificateQuadGeo3R00PosXMask12
private noncomputable def m18 : Nat := certificateQuadGeo3R00PosXMask13
private noncomputable def m19 : Nat := certificateQuadGeo3R00PosXMask14
private noncomputable def m20 : Nat := certificateQuadGeo3R00PosXMask15
private noncomputable def m21 : Nat := certificateQuadGeo3R00PosXMask16
private noncomputable def m22 : Nat := certificateQuadGeo3R00PosXMask17
private noncomputable def m23 : Nat := (sunMask% ["g3240/"])
private noncomputable def m24 : Nat := certificateQuadGeo3R00PosXMask18
private noncomputable def m25 : Nat := (sunMask% ["g3240/"])
private noncomputable def m26 : Nat := (sunMask% ["g3240/"])
private noncomputable def m27 : Nat := certificateQuadGeo3R00PosXMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo3R00PosXMask20
private noncomputable def m28 : Nat := (sunMask% ["g3240/"])
private noncomputable def m29 : Nat := certificateQuadGeo3R00PosXMask21
private noncomputable def m30 : Nat := certificateQuadGeo3R00PosXMask22
private noncomputable def m31 : Nat := certificateQuadGeo3R00PosXMask23
private noncomputable def m32 : Nat := certificateQuadGeo3R00PosXMask24
private noncomputable def m33 : Nat := certificateQuadGeo3R00PosXMask25
private noncomputable def m34 : Nat := certificateQuadGeo3R00PosXMask26
private noncomputable def m35 : Nat := (sunMask% ["g3240/"])
private noncomputable def m36 : Nat := certificateQuadGeo3R00PosXMask27
private noncomputable def m37 : Nat := (sunMask% ["g3240/"])
private noncomputable def m38 : Nat := certificateQuadGeo3R00PosXMask28
private noncomputable def m39 : Nat := certificateQuadGeo3R00PosXMask29
private noncomputable def m40 : Nat := certificateQuadGeo3R00PosXMask30
private noncomputable def m41 : Nat := certificateQuadGeo3R00PosXMask31
private noncomputable def m42 : Nat := certificateQuadGeo3R00PosXMask32
private noncomputable def m43 : Nat := certificateQuadGeo3R00PosXMask33
private noncomputable def m44 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [9, 28, 45, 57, 77, 90, 100, 118, 132, 155, 167, 176, 200, 220, 228, 246, 267, 280, 295, 319,
    333, 341, 353, 377, 395, 401, 420, 434, 461, 466, 494, 501, 517, 528, 556, 564, 591, 603, 615,
    632, 653, 670, 687, 689, 710, 730, 742, 752, 783, 787, 801, 819, 842, 848, 873, 889, 901, 920,
    938, 958, 968, 980, 1005, 1008, 1027, 1042, 1061, 1076, 1102, 1115, 1135, 1136, 1166, 1173,
    1195, 1205, 1224, 1240, 1248, 1279, 1281, 1306, 1321, 1328, 1352, 1360, 1384, 1403, 1420,
    1431, 1444, 1471, 1476, 1501, 1518, 1534, 1547, 1555, 1570, 1590, 1612, 1616, 1639, 1662,
    1668, 1691, 1698, 1717, 1742, 1755, 1773, 1779, 1794, 1813, 1825, 1846, 1863, 1884, 1888,
    1908, 1930, 1938, 1967, 1983, 1987, 2008, 2029, 2040, 2061, 2075, 2091, 2107, 2126, 2129,
    2157, 2171, 2178, 2194, 2220, 2225, 2247, 2265, 2282, 2288, 2317, 2334, 2344, 2354, 2371,
    2395, 2408, 2421, 2432, 2450, 2477, 2486, 2506, 2519, 2533, 2559, 2573, 2591, 2601, 2622,
    2628, 2641, 2657, 2681, 2692, 2707, 2731, 2748, 2765, 2779, 2799, 2814, 2820, 2842, 2863,
    2874, 2887, 2907, 2918, 2929, 2956, 2975, 2983, 2993, 3018, 3026, 3046, 3067, 3085, 3102,
    3106, 3130, 3139, 3162, 3174, 3186, 3214, 3222, 3246, 3258, 3269, 3294, 3307, 3314, 3341,
    3348, 3373, 3390, 3399, 3421, 3432, 3451, 3466, 3487, 3498, 3506, 3530, 3543, 3564, 3569,
    3590, 3604, 3630, 3644, 3660, 3671, 3681, 3700, 3720, 3736, 3758, 3763, 3780, 3806, 3823,
    3838, 3848, 3870, 3887, 3895, 3911, 3935, 3948, 3955, 3982, 3989, 4003, 4026, 4041, 4063,
    4076, 4090, 4105, 4114, 4130, 4151, 4172, 4187, 4205, 4223, 4231, 4250, 4271, 4272, 4290,
    4314, 4333, 4341, 4352, 4383, 4398, 4400, 4421, 4440, 4456, 4475, 4493, 4509, 4522, 4540,
    4545, 4573, 4590, 4594, 4608, 4637, 4645, 4667, 4677, 4691, 4717, 4735, 4745, 4765, 4768,
    4791, 4810, 4823, 4838, 4859, 4875, 4895, 4897, 4922, 4932, 4955, 4968, 4980, 4998, 5014,
    5031, 5047, 5064, 5077, 5088, 5113, 5134, 5150, 5164, 5179, 5191, 5201, 5221, 5234, 5256,
    5273, 5289, 5311, 5326, 5334, 5357, 5363, 5379, 5404, 5421, 5431, 5443, 5468, 5472, 5494,
    5517, 5521, 5545, 5557, 5572, 5597, 5612, 5623, 5635, 5659, 5673, 5688, 5700, 5721, 5743,
    5758, 5762, 5787, 5793, 5812, 5839, 5852, 5868, 5875, 5889, 5912, 5923, 5946, 5963, 5983,
    5992, 6004, 6022, 6045, 6060, 6067, 6086, 6099, 6116, 6141, 6156, 6173, 6181, 6197, 6208,
    6225, 6240, 6262, 6286, 6303, 6318, 6335, 6336, 6357, 6377, 6386, 6409, 6419, 6434, 6451,
    6476, 6482, 6508, 6522, 6530, 6549, 6560, 6591, 6597, 6613, 6637, 6643, 6665, 6684, 6692,
    6705, 6730, 6740, 6757, 6769, 6788, 6805, 6822, 6844, 6857, 6877, 6894, 6900, 6925, 6930,
    6959, 6960, 6980, 6999, 7020, 7038, 7044, 7062, 7084, 7091, 7116, 7133, 7150, 7154, 7176,
    7197]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [7214, 7216, 7244, 7262, 7269, 7286, 7299, 7318, 7331, 7346, 7373, 7384, 7396, 7420, 7434, 7452,
    7466, 7475, 7499, 7519, 7521, 7549, 7552, 7568, 7597, 7612, 7625, 7635, 7661, 7676, 7685,
    7704, 7720, 7737, 7746, 7770, 7787, 7795, 7818, 7835, 7845, 7866, 7885, 7901, 7919, 7923,
    7951, 7955, 7982, 7991, 8013, 8024, 8045, 8061, 8079]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8086]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8086]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [8086]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [8086]
private theorem eq5 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [8109, 8113, 8137, 8148, 8170, 8187, 8207, 8218, 167, 8239, 8247, 8256, 8280, 8296, 8314, 8334,
    8342, 8364, 8368, 8384, 8414, 8417, 8439, 8461, 8468, 8483, 8506, 8513, 8540, 8557, 8561,
    8584, 8605, 8612, 8637, 8650, 8669, 623, 8680, 8692, 8706, 8727, 8741, 8757, 8783, 8784, 8812,
    8822, 8847, 8862, 8866, 8889, 8901, 8916, 1166, 8940, 1471, 8946, 8963, 1323, 8983, 8992,
    9018, 9027, 9042, 9058, 9084, 9093, 9116, 1042, 9130, 9148, 9152, 1472, 9168, 9199, 9212,
    9225, 9244, 9249, 9267, 9286, 9309, 9315, 1534, 9341, 924, 9344, 9375, 9381, 9396, 9414, 9438,
    9454, 9457, 9483, 9494, 9515, 9535, 9551, 9556, 9571, 9589, 9606, 9622, 9638, 9658, 9671,
    9680, 9701, 9726, 9730, 9756, 9763, 9783, 9796, 9813, 9827, 9840, 9860, 9876, 9898, 9909,
    9927, 9945, 9967, 9977, 9994, 10011, 10023, 10033, 10063, 10074, 2008, 10092, 10099, 10116,
    10131, 10155, 10173, 10185, 10196, 10221, 10235, 10242, 10269, 10278, 10301, 10304, 10326,
    10351, 10357, 10371, 3350, 10385, 10407, 10425, 10433, 10462, 10465, 10493, 10511, 10527,
    10537, 10555, 10564, 10580, 10593, 10608, 10632, 10653, 10665, 10679, 10694, 10717, 10722,
    10741, 10752, 10772, 10790, 10809, 10821, 1708, 10843, 10857, 10870, 10895, 10898, 10925,
    10940, 10958, 10964, 10979, 10997, 11012, 11028, 11052, 11061, 11072, 11088, 11106, 11122,
    11143, 11153, 2317, 11177, 11194, 11205, 11228, 11240, 11248, 11279, 11281, 11308, 11327,
    11338, 11350, 11361, 11385, 11402, 11408, 11429, 11452, 11465, 4076, 11485, 11489, 11507,
    11532, 11545, 11555, 11575, 11588, 11613, 11625, 5150, 11632, 11656, 11666, 11681, 11702,
    11718, 11741, 11758, 11771, 11785, 11796, 2423, 3560, 11822, 11825, 11840, 11860, 11873,
    11888, 11910, 11922, 11943, 11965, 11977, 11997, 12009, 12028, 12036, 12057, 12071, 12093,
    12097, 12119, 12135, 12150, 12160, 12177, 12198, 12215, 2681, 12233, 12253, 12268, 12276,
    12300, 12310, 12333, 12346, 12353, 12380, 12393, 12408, 12426, 12440, 12461, 12464, 12489,
    12499, 12517, 12536, 12552, 12568, 12584, 12603, 12611, 12633, 12652, 12664, 12676, 12700,
    12714, 12734, 12744, 12767, 12782, 12785, 12809, 12824, 12840, 12853, 12875, 12880, 12901,
    12912, 12942, 12959, 12967, 12978, 12999, 13017, 13038, 13054, 13071, 13082, 13096, 13119,
    13133, 13139, 13157, 13174, 13189, 13208, 13220, 13232, 4901, 13248, 13269, 13291, 13301,
    13313, 4026, 13340, 13349, 13372, 13382, 13395, 13411, 13439, 4164, 4205, 13443, 13465, 13477,
    13503, 13509, 13524, 13549, 13553, 13571, 13587, 13603, 13628, 4479, 13641, 13654, 13672,
    13694, 13708, 13716, 13737, 13744, 13775, 13782, 13802, 13813, 13831, 13851, 13861, 13877,
    13897, 13914, 13929, 13945, 13952, 13969, 13997, 14004, 14016, 14033, 14054, 14068, 14080,
    14111, 14123, 14137, 14144, 14171, 14187, 14204, 14209, 14227, 14252, 14267, 14278, 14288,
    14313, 14326, 5234, 14342, 14367, 14372, 14393, 14400, 14425, 14440, 14457, 14471, 14492,
    14496, 14515, 14530, 14547, 14560, 14591, 14601, 14609, 14627, 14642, 14668, 14672, 14688,
    14716, 14729, 5486, 14741, 14761, 14778, 14784, 14808, 14819, 14838, 14862, 14876, 14885]
private theorem eq6c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) c6c0
  = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [14896, 14921, 14942, 14948, 14971, 14982, 15000, 15016, 15029, 15041, 15057, 15073, 15102,
    15107, 15126, 15145, 15152, 15183, 15198, 15212, 15220, 15242, 15263, 15266, 15285, 15304,
    15312, 15336, 15358, 15360, 15381, 15402, 15421, 15439, 15451, 15456, 15475, 15495, 15517,
    15529, 15550, 15559, 15582, 15587, 15601, 15617, 15633, 15654, 15666, 15694, 15701, 15716,
    15734, 15756, 6476, 15760, 6597, 15784, 15801, 15822, 15835, 15842, 15871, 15877, 15890,
    15918, 15923, 15938, 15967, 15978, 15995, 16014, 16017, 16043, 16053, 16075, 16091, 16102,
    16126, 16137, 16155, 16173, 16183, 16194, 16216, 16233, 16247, 16264, 16281, 16302, 16316,
    16324, 16339, 16356, 16376, 16388, 16415, 16419, 16432, 16449, 16471, 16495, 16506, 16516,
    16539, 16554, 16575, 16584, 16602, 16613, 16629, 16647, 16662, 16687, 16696, 16714, 16726,
    16739, 16761, 16781, 16788, 7346, 16807, 16831, 16845, 16858, 16877, 16883, 16911, 16921,
    16939, 16958, 16971, 7499, 16983, 7549, 7554, 17004, 17021, 17037, 17042, 17064, 17073, 17089,
    17107, 17126, 17142, 17163, 17176, 17192, 17210, 17230, 17233, 17259, 17274, 17290, 17309,
    17314, 17336, 17346, 17373, 17389, 17398, 17417, 17427, 17443, 17462, 17487, 17488, 17504,
    17520, 17538, 17563, 17578, 17594, 17607, 17618, 17644, 17662, 17674, 17680, 17699, 17720,
    17729, 17752, 17761, 17788, 8003, 17805, 17822, 17834, 17849, 17868, 17884, 17889, 8045,
    17905, 17922, 17948, 17961, 17976, 17994, 18002, 18022, 18034, 18059, 18075, 18082, 18104,
    18124, 18137, 18150, 18163, 18183, 18197, 18211, 18230, 18244, 18263, 18279, 18301, 18316,
    18322, 18337, 18361, 18370, 18394, 18415, 18417, 18440, 18459, 18478, 18491, 18497, 18521,
    18543, 18554, 18567, 18587, 18597, 18612, 18630, 18644, 18668, 18680, 18689, 18715, 18735,
    18739, 18756, 18770, 18798, 18807, 18818, 18834, 18848, 18876, 18894, 18900, 18923, 18935,
    18955, 18967, 18987, 19007, 19010, 19032, 19051, 19065, 19086, 19090, 19105, 19127, 19140,
    19156, 19173, 19192, 19212, 19220, 19236, 19254, 19274, 19286, 19306, 19327, 19343, 19349,
    19374, 19379, 19393, 19417, 19430, 19445, 19457, 19478, 19493, 19514, 19520, 19550, 19558,
    19572, 19588, 19611, 19621, 19635, 19651, 19669, 19686, 19702, 19717, 19742, 19759, 19770,
    19781, 19793, 19822, 19828, 19841, 19860, 19877, 19891, 19918, 19931, 19943, 19955, 19975,
    19989, 20006, 20017, 20037, 20050, 20078]
private theorem eq6c450 : m6c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [20080, 20103, 20115, 20133, 20157, 20166, 20191, 77, 20199, 20215, 353, 20234, 20255, 20256,
    20283, 20289, 20305, 20329, 20342, 20352, 20382, 20394, 20406, 100, 20425, 20432, 20449,
    20475, 20493, 20506, 20515, 20542, 20547, 20564, 20584, 20594, 20616, 20634, 20647, 20665,
    20684, 20689, 20718, 20733, 20744, 20756, 630, 564, 20774, 20799, 20801, 20821, 1328, 20846,
    20852, 20879, 20885, 20897, 20924, 20931, 20946, 20960, 20978, 20993, 21009, 21025, 21040,
    21061, 21075, 21103, 21106, 21127, 21142, 21159, 1555, 21169, 21187, 21215, 21216, 21238,
    21258, 980, 21268, 21283, 21309, 21317, 21343, 21354, 21363, 21376, 21395, 21419, 21436,
    21440, 21462, 21475, 21495, 21515, 1115, 21522, 21539, 21555, 21576, 21593, 21608, 21616,
    21640, 21649, 21669, 21686, 21711, 21715, 21733, 21758, 21763, 21784, 21804, 21815, 21834,
    21852, 21868, 21885, 2137, 21899, 21909, 21930, 21946, 21957, 21972, 21991, 22010, 22019,
    22045, 22054, 22073, 22086, 22108, 22124, 4735, 22142, 22145, 22175, 22177, 22195, 4768,
    22219, 22224, 22250, 22257, 22275, 22296, 22305, 22335, 22343, 22355, 22371, 22393, 22408,
    22425, 22436, 22461, 22476, 22491, 22496, 22518, 22529, 22558, 22574, 22584, 22603, 2707,
    3959, 22619, 22634, 22647, 22661, 22687, 22703, 22710, 22726, 4383, 22745, 22757, 22769,
    22796, 22801, 22816, 22839, 22851, 4456, 22867, 22881, 4573, 22898, 22915, 22934, 22951, 1590,
    1930, 22973, 22988, 22996, 23016, 23030, 23040, 1825, 23065, 23087, 23096, 23116, 23129,
    23138, 23164, 23172, 23188, 23208, 23230, 23233, 23262, 23274, 23291, 23301, 23318, 23342,
    23352, 23373, 23382, 23398, 23415, 23429, 23450, 2692, 23459, 23473, 23498, 23516, 23523,
    23545, 23560, 23570, 23595, 23610, 23616, 23639, 23659, 23669, 23691, 23696, 5134, 23724,
    23734, 23757, 23764, 23784, 23794, 23816, 23835, 23846, 23870, 23883, 23888, 23914, 23923,
    23948, 23965, 23968, 23998, 24015, 24024, 24034, 24056, 24076, 24082, 24106, 24112, 24139,
    24155, 24163, 24182, 24192, 24215, 24227, 24247, 24260, 24279, 6419, 24300, 24305, 24328,
    6643, 24342, 24356, 24376, 24390, 24414, 24418, 24446, 24455, 24472, 24492, 24500, 24518,
    24528, 24546, 24574, 7597, 24578, 24605, 24610, 24639, 24648, 24668, 24680, 24693, 24715,
    24722, 24745, 24758, 24777, 24797, 24802, 24818, 24843, 24850, 24877, 24894, 24898, 24914,
    24931, 24955, 24971, 24976, 24997, 25013, 25030, 25047, 25057, 25080, 25098, 25111, 25121,
    25145, 25152, 25175, 25193, 25212, 25224]
private theorem eq7 : m6 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [8086]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [25239, 25262, 25278, 25289, 25308, 25327, 25339, 25351, 25367, 25389, 25396, 25410, 25429,
    25443, 25467, 25477, 25499, 25506, 25524, 25547, 25555, 25575, 25584, 25613, 25623, 25645,
    25653, 25664, 25690, 25701, 25717, 25742, 25745, 25762, 25788, 25804, 25819, 25838, 25852,
    25871, 25872, 25888, 25916, 25931, 25949, 25954, 25968, 25997, 26003, 26018, 26034, 26051,
    26076, 26092, 26105, 26122, 26134, 26159, 26164, 26178, 26200, 26219, 26239, 26251, 26271,
    26277, 26289, 26306, 26328, 26336, 26356, 1664, 26376, 26396, 26400, 26430, 26438, 26450,
    26467, 26483, 26496, 26517, 26529, 26544, 26570, 26589, 26594, 26615, 26635, 26648, 26671,
    26684, 26693, 26706, 26734, 26751, 26767, 26774, 26799, 26806, 26822, 26843, 26858, 26871,
    26888, 26897, 26918, 26930, 26953, 26966, 26990, 4545, 26999, 27022, 27031, 27052, 27068,
    27084, 27090, 27117, 27131, 27148, 27154, 27173, 27189, 27209, 27224]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [28, 27236, 25262, 25278, 27259, 25308, 27273, 27294, 25351, 25339, 25504, 27301, 25429, 27327,
    25410, 25613, 27330, 25499, 25575, 27359, 27368, 27386, 466, 25838, 27400, 395, 27411, 25664,
    25717, 25762, 27431, 27442, 27469, 25949, 25690, 25745, 27481, 27496, 25547, 319, 501, 27504,
    25970, 27527, 26376, 26396, 27546, 1846, 25701, 26328, 27565, 26051, 27571, 27587, 26092,
    26105, 27611, 26178, 1779, 2288, 26239, 26706, 26966, 27622, 27633, 27651, 27668, 27685,
    27696, 1195, 26356, 1664, 27722, 27741, 27752, 26164, 26483, 27767, 27787, 26529, 26544,
    26570, 27804, 2265, 26594, 27811, 26648, 27831, 26684, 27845, 26693, 27858, 26799, 27887,
    27903, 26806, 26888, 26897, 26918, 26938, 27906, 27921, 27951, 27952, 27975, 27984, 27084,
    28003, 28019, 28037, 28053, 28077, 28080, 28107, 28126, 28133, 28150, 28164, 28177, 28202,
    28219, 28239, 28248, 28265]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -1, -3) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8086]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -3, -1) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [28287, 28299, 25239, 25289, 27247, 20133, 20164, 25308, 25351, 20191, 27265, 20217, 25429, 77,
    20199, 25467, 25367, 28318, 25339, 25788, 25575, 20234, 28329, 28339, 28360, 28380, 28393,
    28400, 25653, 25499, 28430, 20394, 25506, 20257, 319, 20542, 28445, 28450, 20309, 28470,
    28485, 28510, 25477, 27386, 20352, 28527, 28531, 28544, 28573, 27685, 28581, 630, 20634,
    20718, 28602, 25931, 25745, 25968, 25701, 26076, 26336, 26092, 25872, 25819, 25954, 26356,
    28618, 28633, 28642, 25916, 25555, 28665, 20821, 25623, 1028, 28686, 25871, 28691, 25547,
    28713, 25664, 21216, 1518, 25690, 28729, 21522, 21555, 28742, 28765, 28771, 26105, 28788,
    28801, 28826, 28837, 26018, 26034, 28860, 21127, 21686, 28869, 28886, 20924, 28903, 28917,
    21440, 28941, 21187, 26003, 25838, 26122, 26134, 28945, 28968, 28977, 28996, 29011, 29033,
    29048, 29064, 29074, 29090, 21419, 29116, 29128, 29140, 26438, 29166, 29172, 21758, 29191,
    26496, 29215, 29229, 29244, 26594, 29262, 29272, 29290, 26219, 23164, 29309, 29315, 29341,
    29351, 29361, 29391, 29400, 22108, 22128, 29410, 29424, 22951, 21309, 29447, 22195, 22973,
    29470, 29483, 29492, 29516, 29532, 26529, 29550, 29561, 26589, 29570, 3543, 29588, 26648,
    29603, 29619, 29647, 29658, 26734, 23318, 26767, 29664, 29680, 29706, 29715, 29739, 29754,
    29765, 3646, 2573, 29779, 29796, 29813, 29834, 29842, 29856, 29872, 4090, 29893, 26871, 26897,
    29917, 29929, 29938, 26271, 29961, 23669, 29976, 29992, 4677, 5134, 26997, 26289, 21665,
    30009, 20852, 26396, 21462, 30019, 26159, 26164, 30046, 26517, 30062, 30067, 23040, 30092,
    30111, 30126, 23087, 26615, 30132, 30145, 30172, 30188, 30202, 26684, 30212, 30236, 30248,
    30258, 26751, 22529, 30274, 30293, 30318, 30329, 30341, 30356, 30368, 30389, 30401, 30420,
    30435, 30456, 23473, 26799, 30474, 30482, 30498, 23516, 26843, 30519, 26888, 23570, 30539,
    30555, 30567, 26964, 23639, 30584, 27921, 26990, 22839, 26277, 30604, 4545, 30616, 30630,
    23696, 30642, 30660, 30683, 30693, 30709, 30728, 30749, 30758, 30781, 30786, 30813, 30818,
    30837, 30858, 30875, 30880, 30902, 30922, 30942, 30957, 30970, 27022, 30987, 31005, 24112,
    31011, 31024, 31055, 31067, 31079, 31088, 6409, 24300, 31104, 27084, 31120, 31148, 31154,
    31179, 31195, 31201, 31222, 31245, 31250, 31274, 24610, 31287, 31304, 31315, 31332, 31354,
    31369, 31385, 31399, 31415, 31439, 31455, 31465, 31486, 31493, 31509, 31529, 31543, 24850,
    24877, 27148, 31564, 31575, 31592, 31609, 31629, 31647]
private theorem eq12 : m6 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, -3, -3) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [31655, 20103, 20157, 20289, 333, 31677, 31693, 25804, 353, 31703, 25530, 20946, 31718, 25584,
    31735, 31747, 31767, 20547, 31785, 31805, 25997, 21009, 25852, 31820, 1115, 21354, 25949,
    25645, 22603, 20875, 20993, 31828, 26430, 21317, 26450, 31840, 31864, 31881, 31903, 20493,
    21343, 31905, 21395, 31924, 31946, 26376, 21025, 889, 31956, 31980, 22219, 21715, 31989,
    32006, 1779, 22425, 23188, 32023, 32037, 32056, 32070, 32081, 32103, 4594, 32116, 32128,
    32157, 32174, 32183, 32202, 25212]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [2, 31655, 27258, 20103, 20157, 32216, 32230, 32248, 31693, 31677, 32260, 25530, 32281, 31718,
    32294, 25584, 32314, 32327, 32341, 32367, 650, 32379, 20547, 31757, 31703, 32384, 31805,
    32401, 31950, 889, 31956, 32426, 32443, 25949, 31905, 31828, 32451, 32475, 32482, 32508,
    32006, 1779, 32515, 31840, 32535, 32550, 32103, 32575, 32589, 32596, 32157, 32621, 32627,
    32174, 32654]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25278, 20103, 27258, 32661, 31677, 25804, 31693, 32686, 32698, 20547, 32717, 26051, 1135,
    32327, 31703, 32367, 31735, 650, 27668, 31757, 32722, 32751, 31820, 21354, 25949, 32754,
    32782, 27651, 32797, 32813, 31836, 26430, 32828, 32837, 26231, 32863, 22603, 32589, 32865,
    31903, 20493, 25613, 25645, 32893, 31950, 32898, 26376, 32451, 32927, 32482, 32928, 32006,
    1773, 1779, 32023, 32946, 32975, 32980, 32995, 33013, 4594, 23724, 33028, 33049, 32621, 24106,
    33058, 33072, 33103, 32174, 32654, 24546, 33118, 33129, 33140, 33154, 25212, 33177]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [2, 31655, 32216, 20103, 20157, 31693, 32248, 353, 102, 31677, 32281, 32314, 25530, 32294,
    32341, 31718, 20289, 25584, 33184, 33208, 20944, 33225, 25852, 33245, 25997, 33260, 20547,
    31747, 33272, 32384, 33293, 889, 31956, 26450, 20875, 32443, 20493, 33297, 21343, 31905,
    31924, 33313, 33337, 32475, 32508, 21715, 32006, 33357, 32515, 31840, 32103, 32575, 32596,
    33374, 32157, 33387, 33394, 32627]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [20103, 25278, 25262, 20133, 25308, 20157, 20166, 25351, 20191, 27273, 25429, 20199, 20217,
    25762, 27330, 27301, 25367, 33417, 353, 25575, 20329, 25339, 100, 33428, 28329, 25804, 20289,
    25788, 25389, 25477, 32865, 25499, 25504, 25547, 33440, 31735, 20432, 25410, 28485, 20394,
    25653, 28837, 501, 31703, 33468, 20283, 25819, 26034, 27359, 27504, 25690, 20718, 26051,
    20634, 20493, 20799, 20821, 33477, 28602, 28544, 20352, 25613, 25701, 630, 33498, 31820,
    29410, 27668, 33515, 25964, 686, 33520, 25664, 27404, 21127, 33545, 21354, 1444, 319, 27386,
    26018, 27571, 27587, 21395, 26092, 25745, 21555, 25872, 21440, 33553, 25949, 21258, 26356,
    33570, 32898, 20924, 26134, 33596, 28801, 29128, 28941, 29074, 25838, 32782, 27651, 21106,
    26336, 20852, 848, 28765, 33605, 33630, 33641, 23188, 1115, 26328, 980, 27722, 21539, 21419,
    33653, 21309, 21061, 26430, 33666, 33686, 21187, 29140, 27611, 21868, 26178, 26483, 27767,
    22333, 33706, 26635, 33722, 22425, 26684, 29619, 33743, 26239, 26693, 26251, 33758, 26897,
    22142, 1590, 20897, 31946, 26376, 33769, 32482, 22219, 33789, 26164, 1779, 33799, 26529,
    32828, 22343, 26589, 30082, 26594, 28996, 29570, 26648, 30212, 26706, 26734, 26751, 26767,
    29664, 32863, 32023, 33815, 3646, 2573, 29813, 32056, 33829, 3823, 33847, 3959, 33868, 33878,
    33897, 33914, 22726, 21608, 33932, 26966, 33947, 33956, 4594, 33972, 1664, 33995, 29447,
    31980, 26159, 34001, 1773, 26570, 23040, 34018, 34045, 22393, 34053, 27845, 34064, 23301,
    34085, 34105, 26774, 34126, 34142, 34144, 34174, 34180, 34205, 32946, 34208, 29779, 34237,
    34253, 34265, 34272, 30368, 32070, 34295, 34312, 23473, 26799, 22628, 26888, 34328, 34342,
    34352, 22801, 23639, 27921, 22816, 34373, 22839, 34388, 34408, 23696, 26999, 32589, 32116,
    34416, 34433, 30717, 34455, 34477, 34491, 30786, 30813, 30818, 30875, 34505, 34525, 34536,
    34558, 23948, 24034, 27022, 24106, 34574, 34588, 31011, 31055, 34598, 31079, 33072, 34620,
    34629, 34652, 6409, 27984, 27084, 24305, 32174, 34667, 24446, 28053, 28077, 24455, 34673,
    34695, 28107, 24546, 7116, 34715, 34720, 34746, 34761, 34782, 24578, 24610, 34796, 34805,
    34826, 31304, 34845, 24797, 33140, 31439, 34858, 34869, 34893, 34910, 34925, 24850, 27154,
    34937, 34949, 34972, 34979, 35001, 35022, 35036, 27189, 27209, 25080, 35049, 25121, 35057,
    28265, 25152, 35072, 25212]
private theorem eq17 : m6 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, -1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [35090, 20080, 20115, 35108, 27294, 77, 27327, 35131, 20406, 35145, 35156, 35175, 27442, 395,
    20774, 35193, 20515, 27469, 35214, 35228, 27368, 35236, 21009, 27527, 21075, 21103, 20584,
    1135, 20506, 21665, 35256, 27685, 27496, 27752, 1846, 35267, 21238, 27565, 1328, 25970, 20993,
    35289, 22973, 35310, 21909, 23164, 35327, 27858, 35332, 30482, 4090, 35356, 22661, 22796,
    27633, 35373, 33058, 35380, 24758, 31543, 35393, 35408, 35437, 24914, 35446, 25030, 35456,
    35481, 35488, 25057, 25193]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [35090, 27247, 28287, 35509, 35108, 35522, 77, 32698, 27258, 35145, 25289, 28360, 333, 35549,
    32754, 28339, 32686, 35156, 35557, 25467, 35577, 35193, 35585, 28470, 25931, 28691, 20234,
    32327, 35602, 1135, 35625, 27685, 26076, 35636, 29048, 35663, 1028, 32787, 28771, 28903,
    35665, 28826, 28968, 22973, 23164, 29391, 20542, 32722, 35228, 25968, 35684, 30067, 30132,
    26219, 29603, 35699, 29064, 35327, 35714, 29361, 30341, 29842, 32980, 35739, 26990, 5134,
    35745, 35768, 35781, 30957, 30987, 33058, 35796, 35380, 31315, 35812, 31543, 33177, 35838]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [35090, 20080, 20115, 28287, 35108, 25289, 27258, 32754, 35549, 27327, 32698, 28445, 32686,
    35145, 35557, 28339, 395, 35852, 20255, 35860, 35883, 35193, 35585, 27469, 27368, 20515,
    35214, 1135, 35625, 35256, 35903, 35175, 35904, 20506, 27496, 27752, 35928, 1846, 29048,
    35699, 29391, 35267, 4547, 35156, 35228, 35948, 32787, 35956, 30067, 35327, 35970, 35992,
    35356, 36010, 36018, 30584, 36035, 27633, 35781, 30957, 33058, 35380, 36049, 31315, 36076,
    36094, 36098, 27173, 25030, 35456, 36114, 33177]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [20080, 28287, 25239, 20115, 28360, 77, 25289, 20234, 20305, 28445, 28665, 20406, 25467, 20547,
    32722, 25623, 25931, 28788, 1028, 21009, 21103, 20506, 20744, 26076, 36133, 28968, 21075,
    29516, 20542, 25645, 21686, 25968, 25871, 21317, 21834, 23398, 36148, 36174, 4090, 26271,
    4545, 26289, 20879, 20946, 21665, 20993, 21025, 36185, 21462, 36196, 35289, 26438, 21763,
    36213, 23030, 26496, 29215, 26517, 26615, 30132, 30188, 21930, 26219, 23164, 29680, 29754,
    29391, 36229, 30482, 26871, 26990, 22867, 26277, 29976, 5134, 36247, 35745, 30957, 36266,
    30987, 31067, 27975, 24300, 31104, 31120, 36275, 24574, 27090, 24715, 31315, 31543, 24877,
    27173, 36295, 35442, 25057]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [36307, 25239, 20157, 31655, 20166, 25351, 25308, 25762, 25327, 77, 25467, 36334, 25339, 20289,
    353, 25524, 20234, 20305, 33225, 20256, 36339, 31677, 25547, 20547, 28837, 32443, 36367,
    36369, 28527, 36385, 25443, 20875, 31785, 36415, 20542, 20564, 28531, 36426, 20944, 20493,
    36436, 36451, 20665, 25931, 25396, 25819, 25916, 36470, 36491, 25954, 21419, 20283, 26034,
    25701, 36507, 25623, 20960, 28583, 36525, 25664, 36531, 20801, 36557, 26018, 36573, 27685,
    28869, 36588, 31881, 25717, 33245, 36594, 21142, 28886, 36623, 21075, 29074, 36639, 25830,
    1518, 29424, 25645, 36649, 29116, 21436, 21440, 33686, 36670, 33293, 21395, 25871, 26396,
    26400, 26134, 33313, 28826, 29128, 30248, 31718, 1281, 21686, 36683, 36698, 36718, 29447, 889,
    36725, 32927, 29140, 21930, 23262, 21216, 21665, 28729, 31905, 21268, 36739, 31956, 33337,
    21317, 21103, 21758, 36763, 3373, 36776, 36784, 30145, 26671, 23208, 36813, 30539, 36829,
    1028, 30009, 21522, 26356, 21283, 3107, 1664, 22177, 21309, 21462, 29516, 21885, 22305, 26517,
    36833, 33357, 26200, 2289, 36852, 26615, 30188, 23116, 36872, 23188, 23274, 36886, 36905,
    36920, 36943, 26751, 22518, 36957, 22529, 36963, 36981, 36997, 37012, 37024, 29842, 37051,
    26843, 37061, 4090, 30519, 37085, 37094, 37118, 26271, 37127, 22108, 32575, 37150, 30660,
    37152, 37183, 26289, 21343, 21238, 22951, 22171, 37191, 27787, 26496, 29229, 30062, 37201,
    37221, 23040, 30111, 37240, 29011, 37255, 37270, 37283, 37298, 37318, 30212, 37333, 23233,
    23289, 23318, 26767, 29315, 31864, 22574, 29739, 37347, 23398, 33815, 37365, 37387, 37402,
    37414, 37434, 29796, 29819, 29834, 33829, 37454, 30368, 37457, 37475, 37498, 30435, 29856,
    32081, 37515, 37529, 37538, 37563, 36229, 23498, 30482, 23516, 37580, 23523, 26822, 37596,
    22661, 26871, 37611, 26888, 37628, 37636, 37660, 26930, 2896, 37675, 26953, 26966, 37686,
    37711, 27951, 37721, 37731, 26990, 30604, 37748, 4545, 4575, 29400, 23669, 29976, 37768,
    37776, 37792, 37818, 37827, 23696, 5134, 26997, 4689, 37842, 37869, 22142, 37874, 37890,
    37917, 37930, 27052, 37940, 37952, 31088, 33394, 27068, 24342, 37978, 37991, 38008, 38018,
    38043, 24500, 38056, 38072, 24518, 38084, 31179, 38111, 38116, 38135, 38144, 38175, 38177,
    38192, 38217, 38237, 38252, 7384, 27090, 38269, 7597, 24578, 38278, 24639, 24715, 38298,
    38318, 27117, 31304, 38334, 38344, 38358, 38374, 31439, 38386, 38415, 38421, 38437, 38453,
    38467, 38481, 38500, 38514, 38536, 38559, 24877, 27150, 38566, 27154, 31575, 38587, 38600,
    38623, 38637, 25013, 27209, 38651, 25098, 38670, 31613, 38680, 25224]
private theorem eq22 : m6 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, -3, -1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [8086]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20103, 28299, 38692, 25575, 25367, 20191, 20199, 28393, 31693, 28339, 32294, 38704, 28360,
    28430, 25653, 28485, 25477, 20821, 28287, 28478, 630, 25788, 28329, 33184, 38721, 38736,
    28544, 29064, 27386, 38752, 38783, 28686, 25968, 28941, 38784, 21595, 31747, 28510, 25555,
    29090, 32384, 38813, 28618, 20852, 28788, 28642, 29191, 28996, 26648, 30202, 38828, 38832,
    29309, 29961, 38851, 33272, 31903, 20718, 20647, 29410, 25690, 26076, 38869, 38893, 32797,
    26092, 38910, 33260, 38917, 38939, 30046, 38952, 29244, 38962, 29561, 26594, 29262, 29570,
    38987, 29290, 39004, 30274, 23473, 26799, 39008, 39034, 30567, 29938, 31148, 39040, 39067,
    24610, 39075, 39099, 39110, 39133, 39151]
private theorem eq24 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [8086]
private theorem eq25 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [8086]
private theorem eq26 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [28, 25262, 20103, 39167, 20215, 27265, 20199, 39176, 100, 20329, 8210, 27301, 132, 39195,
    20255, 39203, 280, 20475, 20634, 319, 20515, 27469, 20801, 8461, 25410, 33543, 20506, 8483,
    27368, 395, 501, 39219, 39241, 556, 39250, 27359, 39267, 39282, 39308, 630, 39324, 39340,
    39353, 39360, 8889, 8637, 39377, 39397, 39409, 20689, 39438, 39445, 39456, 39477, 39497,
    27651, 39514, 20852, 39533, 8983, 39544, 39561, 39569, 27565, 39586, 39602, 9416, 20924,
    39619, 9671, 25949, 39633, 39663, 39677, 26051, 1265, 39688, 1444, 27411, 9309, 21395, 39699,
    39718, 39736, 27496, 27752, 9494, 39746, 920, 20931, 21495, 21515, 39775, 39786, 1668, 842,
    848, 27527, 27571, 39806, 25970, 39809, 28949, 9622, 33995, 39830, 10023, 39843, 27696, 20846,
    783, 1076, 39871, 33972, 21539, 1590, 39879, 28916, 27668, 39898, 1471, 21159, 27587, 31980,
    39910, 33769, 1983, 10857, 10094, 10895, 1773, 2091, 10357, 1779, 1813, 3399, 13034, 39921,
    23040, 10462, 2421, 39948, 2450, 3560, 30133, 10809, 39965, 21715, 39972, 29470, 39986, 40001,
    40027, 40036, 22996, 26483, 40050, 21899, 40070, 40091, 26570, 2265, 2288, 30126, 1825, 1846,
    40103, 40121, 40129, 3530, 40145, 40168, 40177, 40201, 11808, 34053, 10632, 10192, 22461,
    40221, 27858, 40229, 40240, 23473, 40259, 40280, 23523, 23560, 40300, 13945, 40312, 13477,
    40329, 40341, 40358, 40375, 40397, 40404, 40417, 3186, 40433, 40458, 21763, 21834, 33799,
    3341, 40475, 26529, 40493, 40500, 40513, 34018, 3487, 40529, 23096, 10665, 40554, 40567,
    26239, 40582, 26693, 40607, 26706, 23301, 40622, 11465, 40628, 40652, 40662, 40686, 40696,
    33868, 27887, 27899, 40708, 40723, 40747, 40762, 40773, 13435, 40796, 40811, 40831, 22703,
    40834, 40860, 13465, 40877, 40890, 40907, 12461, 40922, 40934, 26938, 40951, 34352, 40967,
    40983, 23639, 41000, 41022, 41029, 41052, 41060, 41077, 41092, 41107, 4493, 12824, 41126,
    12840, 23669, 5088, 4590, 37792, 41136, 41154, 41177, 41185, 41208, 29561, 41224, 11153,
    23129, 22412, 22425, 10593, 41244, 41263, 41271, 41287, 41309, 41319, 34180, 41329, 2551,
    2573, 3671, 32946, 2591, 29779, 3700, 41347, 13843, 12150, 41360, 3780, 41390, 34295, 22584,
    41392, 41409, 2748, 41436, 22619, 26806, 35267, 4271, 41443, 5047, 4398, 13505, 12652, 41464,
    41485, 41496, 41518, 27633, 41531, 41551, 22915, 41556, 12901, 2997, 41571, 41588, 41610,
    32589, 41617, 10580, 41633, 10772, 41651, 41677, 3736, 41680, 33829, 41698, 41727, 41734,
    3838, 12177, 41757, 41769, 13340, 41787, 22867, 41803, 41810, 41831, 13716, 12928, 41855,
    41868, 41879, 41903, 41907, 41926, 41940, 41964, 41977, 41998, 42014, 42029, 42042, 42060,
    14442, 42074, 42080, 14591, 42101, 42114, 5421, 5443, 42136, 42155, 42169, 5557, 42181, 42197,
    42211, 42234, 23816, 42251, 42263, 42272, 42297, 42313, 42326, 42340, 42363, 42375, 23914,
    42386, 42403, 42426, 42445, 42458, 42474, 42495, 42504, 24026, 24034, 42515, 42530, 42552,
    42569, 42576, 42603, 15126, 42612, 15166, 42627, 15198, 42652, 42669, 42676, 42690, 42706,
    42731, 42750, 6060, 42753, 42780, 42784, 42801, 42822, 42840, 42848, 42873, 42889, 42911,
    42912, 42934, 42949, 42968, 42982, 42996, 43015, 43031]
private theorem eq27c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [43043, 43062, 43072, 43088, 43118, 43132, 27975, 43142, 43158, 43173, 43196, 43213, 43218,
    43238, 43260, 43265, 43295, 43308, 43320, 6476, 6549, 43336, 43348, 43372, 24328, 43385,
    43393, 43410, 43437, 43446, 43463, 24376, 43474, 43500, 43507, 43534, 43548, 24446, 43566,
    43579, 16014, 43598, 43607, 43618, 43636, 43660, 43679, 43687, 43709, 43719, 43734, 43746,
    43769, 43776, 43806, 43822, 43833, 6930, 43844, 43867, 28080, 43872, 43889, 16312, 16326,
    43914, 43929, 7074, 43938, 43952, 43969, 7154, 43998, 34715, 44000, 44023, 44037, 44056,
    44075, 44080, 44101, 44114, 44130, 44153, 44167, 44187, 44197, 28202, 17004, 44211, 44236,
    44243, 44262, 36049, 44275, 44303, 44304, 44325, 24610, 44338, 17073, 34796, 34805, 44364,
    44376, 44384, 44410, 44426, 44443, 44457, 44464, 44490, 44498, 44513, 44528, 17487, 44554,
    44562, 44581, 44598, 17567, 17578, 34826, 44613, 44631, 44646, 44659, 31332, 44684, 44689,
    24797, 44705, 7901, 44730, 28239, 44737, 44763, 44779, 44787, 44810, 17729, 44820, 44832,
    44863, 17948, 44870, 44883, 44910, 44926, 44940, 44956, 44968, 44976, 44997, 45016, 45031,
    45048, 45065, 45078, 24914, 45093, 45105, 45127, 24939, 45138, 45157, 45172, 38601, 34979,
    35001, 45193, 24971, 45214, 35036, 45216, 45236, 45250, 45278, 45284, 45310, 35446, 25030,
    45319, 19286, 35456, 35481, 45334, 45345, 45366, 45389, 45401, 45412, 45438, 45452, 45468,
    19702, 19793, 19822, 45476, 28257, 25152, 45500, 45509, 45525, 25183, 45549, 45566, 45572,
    45596, 45612, 45622, 19955, 45632, 45648, 45670]
private theorem eq27c450 : m27c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, 1, -1) (0, 1, 1) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat := [8086]
private theorem eq28 : m27 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, 3, -1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35090, 20080, 35108, 8170, 35860, 8148, 20191, 35175, 35156, 25278, 25429, 27327, 45682, 35549,
    35585, 25575, 20283, 27330, 167, 8256, 27294, 35852, 20342, 45707, 176, 45713, 33440, 25613,
    35228, 20718, 45740, 20429, 45758, 8384, 8513, 20493, 33468, 8862, 25504, 8468, 25717, 8605,
    35214, 45769, 8680, 27504, 35236, 9876, 9927, 35193, 25762, 21440, 10033, 1135, 35625, 33596,
    45789, 21187, 45806, 32782, 45820, 10063, 986, 9152, 27720, 45833, 45840, 45867, 45887, 45902,
    34064, 10242, 45913, 10743, 22895, 45921, 27404, 21127, 1166, 45945, 21258, 45954, 1639,
    45969, 21555, 45997, 20897, 46010, 46031, 2216, 11796, 46037, 46054, 29570, 46078, 46080,
    26684, 29619, 33743, 27845, 10679, 10717, 46106, 46113, 46134, 3959, 46144, 33932, 12603,
    11532, 46161, 4479, 4547, 9225, 21106, 35256, 46188, 46204, 25745, 46211, 46225, 46246, 46260,
    46274, 22219, 4814, 32928, 27804, 26594, 46302, 22393, 33722, 46313, 10155, 30212, 11281,
    30236, 22491, 26799, 46321, 46348, 2779, 33897, 46360, 46381, 4076, 36018, 4273, 46398, 46412,
    46418, 12633, 46443, 33945, 46455, 27921, 22045, 36035, 46473, 12785, 34388, 46495, 23691,
    46500, 46524, 30642, 46537, 46559, 35373, 46571, 46589, 33058, 46604, 46612, 46632, 17021,
    35380, 46642, 46665, 46684, 46689, 36076, 46712, 46725, 46745, 46764, 46781, 46793, 36094,
    28219, 7923, 46812, 46816, 46843, 46857, 34949, 46875, 46888, 18967, 35022, 19105, 46897,
    19254, 46915, 19379, 25080, 46937, 46947, 46975, 46990, 46993, 47009, 47032, 47041, 47070,
    25212]
private theorem eq29 : m27 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, 1, -3) (0, 1, 1) c29 =
  m29 := by decide +kernel
private noncomputable def c30 : List Nat :=
  [45, 27259, 47074, 47094, 8113, 47110, 47122, 47142, 47165, 466, 47169, 35557, 295, 32686,
    47196, 28975, 8847, 47207, 47222, 47243, 47257, 20449, 47279, 47285, 9898, 21103, 47307,
    33515, 1027, 47327, 47332, 1321, 47345, 47363, 47379, 2707, 47407, 9680, 47414, 47424, 35635,
    1328, 1612, 1501, 47448, 47462, 47484, 47501, 47518, 12426, 4522, 47530, 47541, 47564, 35488,
    47572]
private theorem eq30 : m29 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 3, -5) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [27258, 47074, 25308, 20164, 47094, 28337, 8113, 47584, 25838, 47196, 35557, 32754, 47424, 8247,
    32686, 33515, 25664, 33477, 28544, 47222, 29140, 33417, 47612, 8847, 47414, 1323, 25389, 9967,
    9680, 47625, 32787, 9756, 47640, 47653, 29048, 35699, 47675, 47687, 26966, 11575, 47696,
    47712, 25690, 9130, 26356, 26092, 9093, 47738, 35956, 47754, 30082, 47771, 26648, 10653,
    33758, 47791, 47803, 12568, 12714, 47821, 35781, 47827, 47530, 14784, 47854, 47871, 47884,
    17488, 47894, 47914, 47935, 18770, 18987, 47564, 36114, 25193, 47572]
private theorem eq31 : m29 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 1, -7) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [27259, 47074, 47945, 28355, 47094, 28337, 8113, 47957, 47584, 47110, 466, 35557, 295, 47169,
    32686, 25664, 47612, 47981, 47222, 28975, 47997, 33428, 48002, 47287, 47414, 47345, 9756,
    21103, 47279, 9967, 47424, 9898, 47653, 47771, 47675, 48019, 2707, 26966, 48040, 47307, 33515,
    47696, 47327, 48062, 47625, 48077, 48084, 47738, 35956, 48110, 47754, 48125, 30082, 29048,
    33758, 47791, 48139, 48145, 23538, 48160, 12426, 47803, 12568, 47687, 48183, 13603, 47530,
    47846, 48193, 48209, 47884, 48236, 48253, 48263, 47564, 35488, 48279, 36114, 47572]
private theorem eq32 : m29 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 3, -7) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [27259, 20166, 77, 47094, 25308, 8113, 48289, 295, 466, 33417, 35557, 20774, 28975, 20432,
    26034, 25664, 8247, 8847, 1321, 21075, 20449, 25389, 47307, 47332, 47285, 9898, 21103, 33515,
    9680, 47625, 47640, 2707, 26966, 11575, 33428, 1042, 1328, 9130, 1612, 9756, 33605, 9909,
    30082, 26648, 10653, 33758, 47803, 12568, 47687, 12584, 48314, 12714, 15107, 24578, 17488,
    47894, 18987, 19086, 27189, 47564, 35488, 35049, 48279, 25193]
private theorem eq33 : m29 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 1, -5) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35090, 8113, 47945, 47074, 27259, 35108, 25278, 8170, 35860, 47165, 35585, 27327, 35175, 20191,
    35156, 35549, 25575, 47094, 28355, 27330, 35852, 47957, 35522, 28337, 27294, 25762, 295,
    47110, 25504, 48335, 25717, 48343, 48361, 25613, 529, 48382, 45758, 20718, 48389, 466, 48414,
    47169, 20342, 47612, 32686, 48426, 45713, 490, 8650, 48447, 47414, 45740, 1135, 35625, 47257,
    47307, 47287, 48461, 48466, 47997, 35193, 21103, 47207, 9898, 45840, 34064, 35228, 48486,
    10062, 45921, 27400, 47332, 48506, 47345, 48524, 45969, 1501, 48543, 45997, 20897, 1224,
    48110, 46274, 10301, 45902, 47363, 10717, 48040, 45806, 48551, 47407, 21238, 21106, 20978,
    986, 27720, 48573, 25745, 1612, 46211, 46225, 48577, 48607, 21187, 48611, 3432, 48633, 33743,
    34160, 26799, 2707, 46134, 48651, 48660, 48685, 12603, 33945, 48689, 48716, 48733, 32782,
    45820, 47327, 9225, 26328, 46188, 46204, 1476, 1639, 45789, 9731, 9831, 26159, 46031, 48742,
    2216, 48754, 48782, 48797, 11796, 46298, 48811, 10564, 48824, 10155, 48844, 47484, 22483,
    48860, 48865, 48892, 48899, 48922, 47791, 48139, 48931, 48947, 3959, 46350, 48963, 48985,
    23538, 47518, 49007, 49008, 12426, 13952, 46412, 46418, 49038, 49050, 27906, 48183, 49062,
    49080, 27622, 36035, 12734, 49097, 49115, 46495, 23691, 49129, 49138, 30786, 14740, 47530,
    49153, 49177, 47541, 33058, 49192, 49205, 48209, 49219, 46642, 49245, 49250, 49279, 49293,
    46843, 49303, 35022, 49322, 49334, 49358, 49372, 47564, 49391, 35488, 25080, 46975, 49406,
    49408, 47572, 47070]
private theorem eq34 : m27 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, 3, -3) (0, 1, 1) c34 =
  m34 := by decide +kernel
private noncomputable def c35 : List Nat := [8086]
private theorem eq35 : m34 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 7, -5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49429, 167, 25429, 49452, 35557, 49464, 20429, 49487, 8680, 49500, 33468, 49511, 47222, 33596,
    47981, 49525, 47771, 23138, 48019, 22895, 49548, 27504, 49554, 21127, 47424, 9341, 49582,
    21440, 49589, 32928, 46037, 47653, 29570, 46078, 33722, 49607, 49616, 48160, 49632, 47687,
    12785, 49651, 49668, 14601, 49686, 49709, 49725, 47884, 46816, 49729, 34949, 49750, 48265,
    46915, 19379, 49767, 49788]
private theorem eq36 : m34 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 5, -7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [8086]
private theorem eq37 : m34 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 7, -7) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [45, 20080, 167, 8148, 20425, 8513, 49807, 25429, 49817, 8680, 33596, 47122, 47142, 1005, 1321,
    49834, 1238, 47771, 22895, 47279, 9680, 49525, 27741, 9116, 32928, 46037, 29570, 49616, 47501,
    12785, 49855, 37818, 14601, 49859, 46816, 34949, 49750, 46897, 19379, 49885]
private theorem eq38 : m34 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 5, -5) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [45, 20080, 49896, 27236, 8113, 27259, 8148, 167, 77, 20449, 57, 47165, 27294, 27327, 8239,
    20718, 466, 8513, 49913, 20352, 20394, 49929, 742, 25504, 8368, 295, 20425, 49949, 20774, 730,
    20821, 8847, 49967, 20493, 8605, 20960, 28975, 47307, 1135, 1321, 1238, 9876, 9898, 246, 1042,
    21103, 27386, 1027, 1501, 1555, 46225, 9556, 21075, 21665, 47285, 980, 1195, 27722, 21187,
    27431, 21354, 10063, 9225, 21238, 49972, 21142, 1102, 10074, 49986, 50005, 47462, 4932, 50017,
    9680, 1166, 1328, 1639, 22219, 21711, 50038, 3307, 2061, 2126, 50061, 50071, 2216, 27831,
    2707, 47501, 48963, 4076, 12408, 50091, 50101, 22710, 50121, 4290, 4456, 4509, 3102, 21258,
    50130, 21555, 1612, 9116, 50153, 50167, 1717, 21733, 50182, 50197, 21875, 2107, 22305, 2225,
    11796, 21909, 22393, 50223, 11825, 22491, 48931, 50234, 12353, 50240, 12426, 50265, 50282,
    11485, 50293, 46402, 4383, 13603, 13628, 4475, 4522, 50305, 22086, 50333, 23691, 50343, 5134,
    5136, 50355, 50378, 5494, 33058, 6419, 15756, 50396, 6451, 50401, 50425, 6643, 50438, 24342,
    24390, 50456, 50473, 50481, 50505, 6857, 46632, 50525, 50531, 7499, 50546, 7549, 50568, 7597,
    50588, 24578, 50593, 17089, 50613, 28219, 50633, 50643, 50657, 50683, 31543, 24894, 50698,
    24898, 50708, 18987, 50730, 47009, 25193]
private theorem eq39 : m27 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (4, 1, -1) (0, 1, 1) c39 =
  m39 := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9, 38694, 220, 50736, 49817, 118, 8365, 50756, 8314, 45713, 434, 50768, 420, 603, 687, 33520,
    591, 670, 35175, 35214, 50798, 710, 1224, 461, 33293, 50809, 26105, 50823, 938, 32686, 21127,
    49525, 1352, 1570, 1360, 33605, 968, 50841, 50854, 50873, 4223, 2874, 1005, 50883, 47399,
    50897, 1248, 9244, 1281, 1547, 50913, 1061, 46211, 1938, 50942, 50957, 50965, 50976, 11145,
    2731, 2814, 50996, 4231, 51013, 4272, 51034, 4352, 4421, 51044, 51063, 51077, 4608, 51101,
    47541, 5839, 28019, 51118, 6805, 51120, 7568, 51142, 46781]
private theorem eq40 : m39 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 3, -1) (0, 1, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [8170, 8109, 20283, 25278, 8364, 25339, 20432, 8207, 25429, 27330, 51162, 20547, 27442, 47122,
    50768, 8314, 20382, 35214, 8862, 35175, 8680, 20191, 21440, 25575, 8901, 27400, 21363, 21127,
    9756, 26105, 9994, 3959, 51183, 8384, 28837, 9244, 47625, 45945, 9130, 33605, 35236, 10033,
    10958, 30054, 26684, 10717, 26799, 13952, 12785, 25547, 21649, 9551, 35948, 9168, 9152, 46274,
    11681, 22257, 21784, 51197, 11028, 27767, 11143, 26594, 46054, 10131, 10511, 11205, 51208,
    26648, 23116, 45840, 21930, 10155, 46080, 27845, 10679, 11281, 13313, 33897, 51224, 4223,
    21608, 22895, 30642, 51242, 51250, 51277, 51288, 15701, 27084, 51305, 15760, 15801, 28019,
    15923, 51323, 16971, 17021, 46725, 46843, 24850, 34972, 46993, 25212]
private theorem eq41 : m39 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 1, -3) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [35090, 8170, 35108, 35549, 35860, 49817, 45740, 35585, 47122, 25429, 50768, 8680, 20191, 25762,
    591, 8862, 1224, 47257, 603, 48289, 45769, 1005, 35625, 50823, 28837, 32686, 47399, 1248,
    35635, 46211, 46274, 48633, 10717, 47379, 33897, 47518, 46500, 45806, 47327, 21106, 21525,
    46204, 45945, 9152, 1360, 1930, 50942, 51343, 50976, 51353, 47448, 46078, 45840, 26684, 33743,
    47363, 11281, 26799, 46348, 46144, 51373, 51384, 51044, 12785, 34388, 22895, 51077, 14601,
    46559, 47541, 15107, 49205, 46781, 46843, 46856, 46875, 46888, 51403, 51411, 47572]
private theorem eq42 : m39 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 3, -3) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [9, 38694, 8109, 220, 20305, 50736, 8207, 49817, 20283, 8364, 50756, 51424, 20382, 8314, 434,
    20547, 603, 687, 50768, 710, 8901, 8862, 20584, 51445, 461, 21440, 420, 21363, 51464, 1005,
    21127, 1352, 1360, 10033, 4223, 22745, 9551, 1248, 9244, 8940, 9168, 9130, 1570, 9152, 1938,
    3294, 11028, 10131, 10511, 51486, 11205, 13313, 2814, 50996, 51224, 50873, 23570, 4352, 4421,
    22898, 4717, 51496, 5517, 5839, 28019, 51513, 24414, 6805, 51120, 51523]
private theorem eq43 : m39 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (8, 1, -1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [8086]
private theorem eq44 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (2, -1, 1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,3,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,1,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,3,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,1,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done1 : Certified 17 29 dirs17 dirs29 (0,1,3) (2,1,1) (0,1,1) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-1,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-3,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-1,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-3,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,-1,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-5,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-7,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-5,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-7,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,-3,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-1,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-3,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-1,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-3,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,-1,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-5,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-7,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-5,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,-7,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,-3,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,1,3) (2,-1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,3,-1) (0,1,1) R00.union m27 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done30 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,3,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,1,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,3,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,1,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq33
    sp33
private theorem done29 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,1,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,7,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,5,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,7,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,5,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done34 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,3,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done40 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,3,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,1,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,3,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 29 dirs17 dirs29 (0,1,3) (8,1,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done39 : Certified 17 29 dirs17 dirs29 (0,1,3) (4,1,-1) (0,1,1) R00.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq39 done40 done41
    done42 done43
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,1,3) (2,1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done34 done39
private theorem done44 : Certified 17 29 dirs17 dirs29 (0,1,3) (2,-1,1) (0,1,1) R00.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done44

theorem complete : Certified 17 29 dirs17 dirs29 (0,1,3) (1,0,0) (0,1,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo3.R00.PosX
